/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
/-
Coordinate estimates adapted from PParabolic.FunctionSpaces.Sobolev.SobolevHigher.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.W10pFunction
end Wiener.W10pFunction


/-! # Quantitative zero-trace Sobolev estimates with physical gradients -/

public section

open scoped ENNReal NNReal Topology BigOperators

namespace Wiener

open MeasureTheory Filter

private theorem clm_norm_le_sum_basisVec {n : ℕ} (T : PParabolic.Space n →L[ℝ] ℝ) :
    ‖T‖ ≤ ∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ i, x i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, PParabolic.FunctionSpaces.Internal.basisVec_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => x i)]
    simp
  calc
    ‖T x‖ = ‖T (∑ i, x i • PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [← hx]
    _ = ‖∑ i, x i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i, ‖x i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by simp only [norm_smul]
    _ ≤ ∑ i, ‖x‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg _)
    _ = (∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖) * ‖x‖ := by rw [← Finset.mul_sum]; ring

private theorem tendsto_eLpNorm_of_tendsto_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} (hr : 1 ≤ r) {F : ℕ → α → ℝ} {f : α → ℝ}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ) (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f r μ ≠ ⊤)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - f x) r μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) r μ) atTop (𝓝 (eLpNorm f r μ)) := by
  have hupper : ∀ k, eLpNorm (F k) r μ ≤
      eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    refine (le_of_eq ?_).trans (eLpNorm_add_le hf ((hF k).sub hf) hr)
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hneg : ∀ k, eLpNorm (fun x => f x - F k x) r μ =
      eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    rw [show (fun x => f x - F k x) = -(fun x => F k x - f x) by
      funext x; simp only [Pi.neg_apply]; ring, eLpNorm_neg]
  have hlower : ∀ k, eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ ≤
      eLpNorm (F k) r μ := by
    intro k
    rw [tsub_le_iff_right]
    calc
      eLpNorm f r μ = eLpNorm (fun x => F k x + (f x - F k x)) r μ := by
        congr 1; funext x; ring
      _ ≤ eLpNorm (F k) r μ + eLpNorm (fun x => f x - F k x) r μ :=
        eLpNorm_add_le (hF k) (hf.sub (hF k)) hr
      _ = _ := by rw [hneg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun k => eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ)
    (h := fun k => eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ) ?_ ?_ hlower hupper
  · simpa using ENNReal.Tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => eLpNorm f r μ) atTop
        (𝓝 (eLpNorm f r μ))) h (Or.inl hfin)
  · simpa using Tendsto.const_add (eLpNorm f r μ) h

private theorem fderiv_coord_support_subset {n : ℕ} {D : Set (PParabolic.Space n)}
    {φ : PParabolic.Space n → ℝ} (hφ : tsupport φ ⊆ D) (i : Fin n) :
    Function.support (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D := by
  intro x hx
  by_contra hxD
  have hxSupp : x ∉ tsupport φ := fun h => hxD (hφ h)
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxSupp] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  apply hx
  change (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [hzero.fderiv_eq]
  simp

private theorem approx_fderiv_eLpNorm_le_sum {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (k : ℕ)
    (r : ℝ≥0∞) (hr : 1 ≤ r) :
    eLpNorm (fderiv ℝ (u.approx k)) r volume ≤
      ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) r
        (volume.restrict D) := by
  have hcont : Continuous (fderiv ℝ (u.approx k)) :=
    (u.approx_smooth k).continuous_fderiv (by simp)
  have hsum_eq : (fun x => ∑ i, ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) =
      ∑ i, (fun x => ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) := by
    funext x
    rw [Finset.sum_apply]
  calc
    eLpNorm (fderiv ℝ (u.approx k)) r volume ≤
        eLpNorm (fun x => ∑ i, ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) r volume :=
      eLpNorm_mono fun x => (clm_norm_le_sum_basisVec _).trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).symm
    _ ≤ ∑ i, eLpNorm (fun x => ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) r volume := by
      rw [hsum_eq]
      exact eLpNorm_sum_le
        (fun i _ => ((hcont.clm_apply continuous_const).norm).aestronglyMeasurable)
        hr
    _ = ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) r
        (volume.restrict D) := by
      apply Finset.sum_congr rfl
      intro i hi
      have heq := eLpNorm_restrict_eq_of_support_subset (p := r) (μ := volume)
        (fderiv_coord_support_subset (u.approx_support_subset k) i)
      simpa only [eLpNorm_norm] using heq.symm


/-- The quantitative critical inequality survives compact-smooth approximation.
The only domain dependence is the explicit measure factor needed to lower the
gradient exponent from `p` to `r`. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDbounded : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (r q : ℝ≥0) (hr : 1 ≤ r)
    (hrp : (r : ℝ) ≤ p.val) (hrn : (r : ℝ) < (n : ℝ))
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    eLpNorm u.toW1pFunction.toFun q (volume.restrict D) ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) *
      ((volume D) ^ (1 / (r : ℝ) - 1 / p.val) *
        ∑ i, eLpNorm (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict D)) := by
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hrpos : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)
  have hrpE : (r : ℝ≥0∞) ≤ p.q := by
    rw [ENNReal.coe_nnreal_eq, PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hrp
  let C : ℝ≥0∞ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ)
  let K : ℝ≥0∞ := (volume D) ^ (1 / (r : ℝ) - 1 / p.val)
  have hKfin : K ≠ ⊤ := by
    apply (ENNReal.rpow_lt_top_of_nonneg _ hDbounded.measure_lt_top.ne).ne
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hrpos hrp)
  let G : ℕ → ℝ≥0∞ := fun k => ∑ i,
    eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q (volume.restrict D)
  let L : ℝ≥0∞ := ∑ i,
    eLpNorm (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict D)
  have hcoord (i : Fin n) : Tendsto
      (fun k => eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
        (volume.restrict D)) atTop
      (𝓝 (eLpNorm (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict D))) := by
    apply Wiener.tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
    · intro k
      exact ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply
        continuous_const |>.aestronglyMeasurable
    · exact (u.toW1pFunction.gradMemLp i).aestronglyMeasurable
    · exact (u.toW1pFunction.gradMemLp i).2.ne
    · exact u.tendsto_approx_grad i
  have hG : Tendsto G atTop (𝓝 L) := by
    simpa only [G, L] using tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
  have hbound (k : ℕ) :
      eLpNorm (u.approx k) q (volume.restrict D) ≤ C * (K * G k) := by
    have hsob := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := volume)
      ((u.approx_smooth k).of_le (by simp)) (u.approx_hasCompactSupport k) hr
      (show 0 < Module.finrank ℝ (PParabolic.Space n) by
        have hn0 : 0 < n := by exact_mod_cast (hrpos.trans hrn)
        simpa [PParabolic.Space] using hn0)
      (by simpa [PParabolic.Space] using hq)
    calc
      eLpNorm (u.approx k) q (volume.restrict D) ≤ eLpNorm (u.approx k) q volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ C * eLpNorm (fderiv ℝ (u.approx k)) r volume := hsob
      _ ≤ C * (K * G k) := by
        apply mul_le_mul' le_rfl
        calc
          eLpNorm (fderiv ℝ (u.approx k)) r volume ≤
              ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) r
                (volume.restrict D) :=
            Wiener.approx_fderiv_eLpNorm_le_sum p u k r (by exact_mod_cast hr)
          _ ≤ ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
                (volume.restrict D) * K := by
            apply Finset.sum_le_sum
            intro i _
            simpa only [K, Measure.restrict_apply_univ, ENNReal.coe_toReal, p.q_toReal] using
              eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict D)
                (f := fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) hrpE
                (((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply
                  continuous_const).aestronglyMeasurable
          _ = K * G k := by rw [← Finset.sum_mul, mul_comm]
  have htendMeasure : TendstoInMeasure (volume.restrict D) u.approx atTop
      u.toW1pFunction.toFun := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (show p.q ≠ 0 by
      simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos])
    · intro k
      exact (u.approx_smooth k).continuous.aestronglyMeasurable
    · exact u.toW1pFunction.memLp.aestronglyMeasurable
    · exact u.tendsto_approx
  have hlimit : Tendsto (fun k => C * (K * G k)) atTop (𝓝 (C * (K * L))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hG (Or.inr hKfin))
      (Or.inr ENNReal.coe_ne_top)
  change eLpNorm u.toW1pFunction.toFun q (volume.restrict D) ≤ C * (K * L)
  by_contra h
  obtain ⟨b, hb, hbn⟩ := exists_between (lt_of_not_ge h)
  have hevent : ∀ᶠ k in atTop, eLpNorm (u.approx k) q (volume.restrict D) ≤ b := by
    filter_upwards [(tendsto_order.1 hlimit).2 b hb] with k hk
    exact (hbound k).trans hk.le
  exact (not_lt_of_ge (eLpNorm_le_of_tendstoInMeasure hevent htendMeasure
    (fun k => (u.approx_smooth k).continuous.aestronglyMeasurable))) hbn

/-- Raw AE representatives of an actual zero-trace class obey the quantitative
Sobolev inequality with the physical Euclidean gradient. -/
private theorem quantitative_sobolev_of_zeroTraceClass
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDbounded : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (r q : ℝ≥0) (hr : 1 ≤ r)
    (hrp : (r : ℝ) ≤ p.val) (hrn : (r : ℝ) < (n : ℝ))
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹)
    (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hf : f =ᵐ[volume.restrict D] (z.val.fst : PParabolic.Space n → ℝ))
    (hg : g =ᵐ[volume.restrict D] (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    eLpNorm f q (volume.restrict D) ≤
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n) *
        ((volume D) ^ (1 / (r : ℝ) - 1 / p.val) * eLpNorm g p.q (volume.restrict D)) := by
  obtain ⟨u, huv, hug⟩ := z.property
  have hval := hf.trans huv
  have hgrad := hg.trans hug
  rw [eLpNorm_congr_ae hval]
  calc
    eLpNorm u.toW1pFunction.toFun q (volume.restrict D) ≤ _ :=
      (PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev (u := u) hDbounded p r q hr hrp hrn hq)
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) *
        ((volume D) ^ (1 / (r : ℝ) - 1 / p.val) *
          ∑ _i : Fin n, eLpNorm g p.q (volume.restrict D)) := by
      gcongr with i
      apply eLpNorm_mono_ae
      filter_upwards [hgrad] with x hx
      rw [hx]
      exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring

/-- Quantitative physical-gradient estimate directly on a genuine W10 witness. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev_physical
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDbounded : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (r q : ℝ≥0) (hr : 1 ≤ r)
    (hrp : (r : ℝ) ≤ p.val) (hrn : (r : ℝ) < (n : ℝ))
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    eLpNorm u.toW1pFunction.toFun q (volume.restrict D) ≤
      (((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n) *
        (volume D) ^ (1 / (r : ℝ) - 1 / p.val)) *
        eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q (volume.restrict D) := by
  calc
    eLpNorm u.toW1pFunction.toFun q (volume.restrict D) ≤ _ :=
      (PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev (u := u) hDbounded p r q hr hrp hrn hq)
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) *
        ((volume D) ^ (1 / (r : ℝ) - 1 / p.val) *
          ∑ _i : Fin n, eLpNorm
            (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q (volume.restrict D)) := by
      gcongr with i
      exact eLpNorm_mono fun x =>
        PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring

/-- An easy raw representative consumer of the actual zero-trace class.
Both value and physical gradient are represented by the same genuine W10 witness. -/
private theorem ZeroTraceClass.raw_w10p {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (hD : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (hf : f =ᵐ[volume.restrict D] (z.val.fst : PParabolic.Space n → ℝ))
    (hg : g =ᵐ[volume.restrict D] (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f =ᵐ[volume.restrict D] u.toW1pFunction.toFun ∧
      g =ᵐ[volume.restrict D] (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
  obtain ⟨u, huv, hug⟩ := z.property
  exact ⟨u, hf.trans huv, hg.trans hug⟩

end Wiener
