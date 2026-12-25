/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Convergence
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalTruncation
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Nonnegative global compact smooth approximation of arbitrary full Sobolev classes. -/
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

/-- Every nonnegative full Sobolev class has globally nonnegative compact smooth
approximants, converging in value Lp, physical-gradient Lp and the original full norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_globalSmooth_approximation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (z : PParabolic.Sobolev p hD)
    (hz : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.val.fst x) :
    ∃ (ψ : ℕ → PParabolic.Space n → ℝ) (hψ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k))
      (hc : ∀ k, HasCompactSupport (ψ k)),
      (∀ k x, 0 ≤ ψ k x) ∧
      Tendsto (fun k => eLpNorm (fun x => ψ k x - z.val.fst x)
        p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k) x - z.val.snd x)
        p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (ψ k) (hψ k) (hc k)) atTop (𝓝 z) := by
  classical
  let f : PParabolic.Space n → ℝ := z.val.fst
  let G : PParabolic.Space n → PParabolic.HilbertVec n := z.val.snd
  have hf : MemLp f p.q (volume.restrict D) := Lp.memLp z.val.fst
  have hG : MemLp G p.q (volume.restrict D) := Lp.memLp z.val.snd
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D f (fun x => (G x).toVec) := z.property
  have hfnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ f x := hz
  have hzero := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_gradient_zero_on_zero p hD hf hG hweak
  have heps (k : ℕ) : 0 < (1 : ℝ) / (k + 1) := by positivity
  choose φ hφ hφc hclose hvAE hgAE using
    fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_globalSmoothClass_approx hn p hD hb hl z (heps k)
  let zs : ℕ → PParabolic.Sobolev p hD := fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hφc k)
  have hseq : Tendsto zs atTop (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hclose k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hvclass : Tendsto (fun k => (zs k).val.fst) atTop (𝓝 z.val.fst) :=
    (((WithLp.continuous_fst p.q _ _).comp continuous_subtype_val).tendsto z).comp hseq
  have hgclass : Tendsto (fun k => (zs k).val.snd) atTop (𝓝 z.val.snd) :=
    (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).tendsto z).comp hseq
  have ha (k : ℕ) : MemLp (φ k) p.q (volume.restrict D) :=
    ((hφ k).continuous.memLp_of_hasCompactSupport (hφc k)).restrict D
  have hval0 : Tendsto (fun k => eLpNorm (fun x => φ k x - f x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hvclass).congr
    intro k
    exact eLpNorm_congr_ae ((hvAE k).sub EventuallyEq.rfl)
  have hgrad0 (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply (PParabolic.FunctionSpaces.Internal.tendsto_coordinate_eLpNorm p hgclass i).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hgAE k] with x hx
    rw [hx]
    rfl
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' hval0).exists_seq_tendsto_ae
  let δ : ℕ → ℝ := fun k => 1 / (k + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a : ℕ → PParabolic.Space n → ℝ := fun k => φ (σ k)
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (a k x)
  have hψ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) :=
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 (δ k)).comp (hφ (σ k))
  have hs (k : ℕ) : tsupport (ψ k) ⊆ tsupport (a k) :=
    tsupport_comp_subset (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero 0 (δ k)) _
  have hc (k : ℕ) : HasCompactSupport (ψ k) :=
    (hφc (σ k)).mono' (fun x hx => hs k (subset_tsupport _ hx))
  have hdf (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hd := (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 (δ k)).differentiable
      (by norm_num)) (a k x)).hasDerivAt.comp_hasFDerivAt x
        (((hφ (σ k)).differentiable (by norm_num)).differentiableAt.hasFDerivAt)
    change fderiv ℝ (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) ∘ a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [hd.fderiv]
    change deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k)) (a k x) * fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox]
  have hscalar : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x) - f x) p.q (volume.restrict D)) atTop (𝓝 0) := by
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
      (fun x => ψ k x - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x)) p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht := hval0.comp hσ.tendsto_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le)
    intro k
    apply eLpNorm_mono ((hψ k).continuous.aestronglyMeasurable.sub
      ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 (δ k)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    intro x
    have h := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 (δ k)) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le 0 (δ k))).dist_le_mul
        (a k x) (f x)
    simpa only [Pi.sub_apply, Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ zero_le_one,
      one_mul] using h
  have hval : Tendsto (fun k => eLpNorm (fun x => ψ k x - f x) p.q (volume.restrict D))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hdiff.add hscalar) (fun _ => zero_le)
    intro k
    have he : (fun x => ψ k x - f x) =
        (fun x => ψ k x - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x)) +
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (f x) - f x) := by
      funext x; exact (sub_add_sub_cancel _ _ _).symm
    change eLpNorm (fun x => ψ k x - f x) p.q (volume.restrict D) ≤ _
    rw [he]
    exact eLpNorm_add_le Fact.out
  have hstep (i : Fin n) : ∀ᵐ x ∂(volume.restrict D),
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
      (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) p.q (volume.restrict D)) atTop (𝓝 0) := by
    have hGi := hG.eval_piLp i
    have hB : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) * G x i - G x i) p.q (volume.restrict D))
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
        (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) p.q (volume.restrict D)) atTop (𝓝 0) := by
      exact (hgrad0 i).comp hσ.tendsto_atTop
    have hA : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (a k x) *
          (fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)) p.q (volume.restrict D)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd0
        (fun _ => zero_le)
      intro k
      have hm := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous 0 (δ k)).comp_aestronglyMeasurable
        (ha (σ k)).aestronglyMeasurable
      have hdm : AEStronglyMeasurable
          (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) (volume.restrict D) :=
        (((hφ (σ k)).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
      apply eLpNorm_mono (hm.mul (hdm.sub hGi.aestronglyMeasurable))
      intro x
      rw [Pi.mul_apply, Pi.sub_apply, norm_mul, Real.norm_eq_abs,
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
    change eLpNorm (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) p.q (volume.restrict D) ≤ _
    rw [he]
    exact eLpNorm_add_le Fact.out
  refine ⟨ψ, hψ, hc, (fun k x => Wiener.BoundaryTrace.centeredApprox_zero_nonneg (hδ k) _), hval, ?_, ?_⟩
  · exact PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hψ k) (hc k)).sub hG).aestronglyMeasurable) hgrad
  · exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_globalSmoothClass_of_raw p hD z ψ hψ hc hval hgrad

end Wiener.BoundaryTrace
end
