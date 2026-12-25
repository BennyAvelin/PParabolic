/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Nonnegative smooth density from the original approximation-defined carrier. -/

public section
noncomputable section
open MeasureTheory Set Filter Wiener.SobolevTruncation
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

/-- The one-sided scalar regularization is nonnegative and vanishes on the negative half-line. -/
private theorem centeredApprox_zero_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ t := by
  simp only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox, PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox, intervalIntegral.integral_same, sub_zero]
  by_cases ht : 0 ≤ t
  · exact intervalIntegral.integral_nonneg ht (fun s _ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ s)
  · have ht' : t ≤ 0 := (lt_of_not_ge ht).le
    have he : (∫ s in (0 : ℝ)..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s) = 0 := by
      calc
        (∫ s in (0 : ℝ)..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s) = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_ge ht'] at hs
          exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ (hs.2.trans (by simpa only [zero_add] using hδ.le))
        _ = 0 := intervalIntegral.integral_zero
    rw [he]

/-- Nonnegative W10 elements have nonnegative compact smooth approximants in the source norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x) :
    ∃ ψ : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) ∧ HasCompactSupport (ψ k) ∧
        tsupport (ψ k) ⊆ D ∧ ∀ x, 0 ≤ ψ k x) ∧
      Tendsto (fun k => eLpNorm (fun x => ψ k x - u.toFun x)
        p.q (volume.restrict D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)
        p.q (volume.restrict D)) atTop (𝓝 0) := by
  let w := PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hD) (subset_univ D) u
  let f : PParabolic.Space n → ℝ := w.toFun
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (w.grad x)
  have hf : MemLp f p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using! w.memLp
  have hG : MemLp G p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using! w.gradMemLp i
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn univ f (fun x => (G x).toVec) := w.hasWeakGradient
  have hfnonneg : ∀ᵐ x ∂volume, 0 ≤ f x := by
    have h := (ae_restrict_iff' hD.measurableSet).1 hu
    filter_upwards [h] with x hx
    change 0 ≤ D.indicator u.toFun x
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD]; exact hx hxD
    · rw [indicator_of_notMem hxD]
  have hzero := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level p hf hG hweak 0
  have ha (k : ℕ) : MemLp (u.approx k) p.q volume :=
    (u.approx_smooth k).continuous.memLp_of_hasCompactSupport (u.approx_hasCompactSupport k)
  have hval0 : Tendsto (fun k => eLpNorm (fun x => u.approx k x - f x)
      p.q volume) atTop (𝓝 0) := by
    simpa only [Measure.restrict_univ] using! w.tendsto_approx
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' hval0).exists_seq_tendsto_ae
  let δ : ℕ → ℝ := fun k => 1 / (k + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a : ℕ → PParabolic.Space n → ℝ := fun k => u.approx (σ k)
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (a k x)
  have hψ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) :=
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 (δ k)).comp (u.approx_smooth (σ k))
  have hs (k : ℕ) : tsupport (ψ k) ⊆ tsupport (a k) :=
    tsupport_comp_subset (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero 0 (δ k)) _
  have hc (k : ℕ) : HasCompactSupport (ψ k) :=
    (u.approx_hasCompactSupport (σ k)).mono' (fun x hx => hs k (subset_tsupport _ hx))
  have hdf (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hd := (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 (δ k)).differentiable
      (by norm_num)) (a k x)).hasDerivAt.comp_hasFDerivAt x
        (((u.approx_smooth (σ k)).differentiable (by norm_num)).differentiableAt.hasFDerivAt)
    change fderiv ℝ (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) ∘ a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [hd.fderiv]
    change deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k)) (a k x) * fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox]
  have hscalar : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x) - f x) p.q volume) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hf
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 (δ k)) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero 0 (δ k))
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le 0 (δ k))).aestronglyMeasurable) hf hf
    · intro k
      exact Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le 0 (δ k) (f x)
    · filter_upwards [hfnonneg] with x hx
      have ht : Tendsto (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x)) atTop
          (𝓝 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart 0 (f x))) := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox 0 (f x)
      simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, sub_zero, neg_zero, max_self,
        max_eq_left hx] using ht
  have hdiff : Tendsto (fun k => eLpNorm
      (fun x => ψ k x - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x)) p.q volume) atTop (𝓝 0) := by
    have ht := hval0.comp hσ.tendsto_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le)
    intro k
    apply eLpNorm_mono
      ((hψ k).continuous.aestronglyMeasurable.sub
        ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 (δ k)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    intro x
    have h := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 (δ k)) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le 0 (δ k))).dist_le_mul
        (a k x) (f x)
    simpa only [ψ, Pi.sub_apply, Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ zero_le_one,
      one_mul] using h
  have hval : Tendsto (fun k => eLpNorm (fun x => ψ k x - f x) p.q volume)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hdiff.add hscalar) (fun _ => zero_le)
    intro k
    have he : (fun x => ψ k x - f x) =
        (fun x => ψ k x - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x)) +
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x) - f x) := by
      funext x; exact (sub_add_sub_cancel _ _ _).symm
    change eLpNorm (fun x => ψ k x - f x) p.q volume ≤ _
    rw [he]
    exact eLpNorm_add_le Fact.out
  have hstep (i : Fin n) : ∀ᵐ x ∂volume,
      Tendsto (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * G x i) atTop (𝓝 (G x i)) := by
    filter_upwards [hae, hfnonneg, hzero] with x hx hnonneg hz
    by_cases hpos : 0 < f x
    · have h₁ : ∀ᶠ k in atTop, f x / 2 < a k x :=
        (tendsto_order.1 hx).1 _ (by linarith only [hpos])
      have h₂ : ∀ᶠ k in atTop, δ k < f x / 4 :=
        hδlim.eventually_lt_const (by linarith only [hpos])
      have he : ∀ᶠ k in atTop, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * G x i = G x i := by
        filter_upwards [h₁, h₂] with k hk₁ hk₂
        rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_one (hδ k) (by linarith only [hk₁, hk₂]), one_mul]
      exact Tendsto.congr' (he.mono fun k hk => hk.symm) tendsto_const_nhds
    · have hfzero : f x = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
      have hgzero : G x i = 0 := by
        have hz' := hz hfzero
        exact congrArg (fun v : PParabolic.HilbertVec n => v i) hz'
      simp only [hgzero, mul_zero]
      exact tendsto_const_nhds
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) p.q volume) atTop (𝓝 0) := by
    have hGi := hG.eval_piLp i
    have hB : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * G x i - G x i) p.q volume)
        atTop (𝓝 0) := by
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
        (fun k => (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous 0 (δ k)).comp_aestronglyMeasurable
          (ha (σ k)).aestronglyMeasurable).mul hGi.aestronglyMeasurable)) hGi hGi
      · intro k
        filter_upwards with x
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 (δ k) (a k x))]
        exact (mul_le_mul_of_nonneg_right (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 (δ k) (a k x))
          (norm_nonneg _)).trans_eq (one_mul _)
      · exact hstep i
    have hd0 : Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) p.q volume) atTop (𝓝 0) := by
      have ht := (w.tendsto_approx_grad i).comp hσ.tendsto_atTop
      simpa only [Measure.restrict_univ] using! ht
    have hA : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) *
          (fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)) p.q volume) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd0
        (fun _ => zero_le)
      intro k
      apply eLpNorm_mono
        (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous 0 (δ k)).comp_aestronglyMeasurable
          (ha (σ k)).aestronglyMeasurable).mul
          ((((u.approx_smooth (σ k)).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable.sub
            hGi.aestronglyMeasurable))
      intro x
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 (δ k) (a k x))]
      exact (mul_le_mul_of_nonneg_right (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 (δ k) (a k x))
        (norm_nonneg _)).trans_eq (one_mul _)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hA.add hB) (fun _ => zero_le)
    intro k
    have he : (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) =
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * (fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)) +
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * G x i - G x i) := by
      funext x
      rw [hdf]
      simp only [Pi.add_apply]
      ring
    change eLpNorm (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) p.q volume ≤ _
    rw [he]
    exact eLpNorm_add_le Fact.out
  refine ⟨ψ, fun k => ⟨hψ k, hc k, (hs k).trans (u.approx_support_subset (σ k)),
    fun x => Wiener.BoundaryTrace.centeredApprox_zero_nonneg (hδ k) _⟩, ?_, ?_⟩
  · have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => zero_le) (fun k => eLpNorm_restrict_le (fun x => ψ k x - f x) p.q volume D)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    change ψ k x - D.indicator u.toFun x = _
    rw [indicator_of_mem hx]
  · intro i
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgrad i)
      (fun _ => zero_le) (fun k => eLpNorm_restrict_le
        (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) p.q volume D)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    change fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator (fun y => u.grad y i) x = _
    rw [indicator_of_mem hx]

/-- Nonnegative compact smooth classes approximate a nonnegative zero-boundary
AE class in the full value/Euclidean-gradient Sobolev norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_smoothClasses_tendsto {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hz : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.val.fst x) :
    ∃ zs : ℕ → PParabolic.Sobolev p hD,
      (∀ k, ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ), tsupport φ ⊆ D ∧ (∀ x, 0 ≤ φ x) ∧
          (zs k).val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc) ∧
      Tendsto zs atTop (𝓝 (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD z)) := by
  obtain ⟨u, huv, hug⟩ := z.property
  have hunonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x := by
    filter_upwards [hz, huv] with x hx heq
    rw [← heq]
    exact hx
  obtain ⟨ψ, hψ, hv, hg⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_approximation p hD u hunonneg
  let pairs : ℕ → PParabolic.FunctionSpaces.SobolevLpPair p D := fun k =>
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ k) (hψ k).1 (hψ k).2.1
  have hmem (k : ℕ) : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D (pairs k) :=
    PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD
      (PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ k)
        (hψ k).1 (hψ k).2.1 (hψ k).2.2.1)
  let zs : ℕ → PParabolic.Sobolev p hD := fun k => ⟨pairs k, hmem k⟩
  refine ⟨zs, fun k => ⟨ψ k, (hψ k).1, (hψ k).2.1,
    (hψ k).2.2.1, (hψ k).2.2.2, rfl⟩, ?_⟩
  have hF (k : ℕ) : MemLp (ψ k) p.q (volume.restrict D) :=
    (((hψ k).1).continuous.memLp_of_hasCompactSupport (hψ k).2.1).restrict D
  have hG (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hψ k).1 (hψ k).2.1
  have hvraw : Tendsto (fun k => eLpNorm (fun x => ψ k x - z.val.fst x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply hv.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub huv.symm)
  have hcoord (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k) x i - z.val.snd x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply (hg i).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hug] with x hx
    rw [hx]
    rfl
  have hgraw : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k) x - z.val.snd x)
      p.q (volume.restrict D)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((hG k).sub (Lp.memLp z.val.snd)).aestronglyMeasurable) hcoord
  have hvclass : Tendsto (fun k => (pairs k).fst) atTop (𝓝 z.val.fst) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => ψ k) hF
      (z.val.fst : PParabolic.Space n → ℝ) (Lp.memLp z.val.fst)).2 hvraw
    simpa only [pairs, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_fst, Lp.toLp_coeFn] using! ht
  have hgclass : Tendsto (fun k => (pairs k).snd) atTop (𝓝 z.val.snd) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k)) hG
      (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) (Lp.memLp z.val.snd)).2 hgraw
    simpa only [pairs, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_snd, Lp.toLp_coeFn] using! ht
  apply tendsto_subtype_rng.mpr
  have ht := (WithLp.prod_continuous_toLp p.q _ _).tendsto
    (z.val.fst, z.val.snd) |>.comp (hvclass.prodMk_nhds hgclass)
  simpa only [Function.comp_def] using! ht

/-- The same nonnegative supported smooth sequence converges in scalar Lp and
in the full physical Euclidean-gradient Lp norm. No coordinate bound is assumed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_physical_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x) :
    ∃ ψ : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) ∧ HasCompactSupport (ψ k) ∧
        tsupport (ψ k) ⊆ D ∧ ∀ x, 0 ≤ ψ k x) ∧
      Tendsto (fun k => eLpNorm (fun x => ψ k x - u.toFun x)
        p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k) x - PParabolic.HilbertVec.ofVec (u.grad x))
        p.q (volume.restrict D)) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hv, hg⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_approximation p hD u hu
  have hG : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    exact u.gradMemLp i
  refine ⟨ψ, hψ, hv, ?_⟩
  apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
    (fun k => ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hψ k).1 (hψ k).2.1).sub hG).aestronglyMeasurable)
  intro i
  exact hg i

end Wiener.BoundaryTrace
end
