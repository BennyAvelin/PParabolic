/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.W10pFunction
end Wiener.W10pFunction


/-! # The zero-trace Sobolev inclusion into L2 -/

@[expose] public section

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
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (k : ℕ) :
    eLpNorm (fderiv ℝ (u.approx k)) p.q volume ≤
      ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
        (volume.restrict D) := by
  have hcont : Continuous (fderiv ℝ (u.approx k)) :=
    (u.approx_smooth k).continuous_fderiv (by simp)
  have hsum_eq : (fun x => ∑ i, ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) =
      ∑ i, (fun x => ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) := by
    funext x
    rw [Finset.sum_apply]
  calc
    eLpNorm (fderiv ℝ (u.approx k)) p.q volume ≤
        eLpNorm (fun x => ∑ i, ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) p.q volume :=
      eLpNorm_mono fun x => (clm_norm_le_sum_basisVec _).trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).symm
    _ ≤ ∑ i, eLpNorm (fun x => ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) p.q volume := by
      rw [hsum_eq]
      exact eLpNorm_sum_le
        (fun i _ => ((hcont.clm_apply continuous_const).norm).aestronglyMeasurable)
        (inferInstance : Fact (1 ≤ p.q)).out
    _ = ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
        (volume.restrict D) := by
      apply Finset.sum_congr rfl
      intro i hi
      have heq := eLpNorm_restrict_eq_of_support_subset (p := p.q) (μ := volume)
        (fderiv_coord_support_subset (u.approx_support_subset k) i)
      simpa only [eLpNorm_norm] using heq.symm

/-- Under the strict parabolic Sobolev threshold, a genuine zero-trace
`W^{1,p}` representative belongs to spatial `L²`. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_two {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (_hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    MemLp u.toW1pFunction.toFun 2 (volume.restrict D) := by
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  by_cases hp2 : 2 ≤ p.val
  · exact u.toW1pFunction.memLp.mono_exponent (by
      rw [← ENNReal.ofReal_ofNat, PParabolic.Exponent.q]
      exact ENNReal.ofReal_le_ofReal hp2)
  · have hp_lt_two : p.val < 2 := lt_of_not_ge hp2
    let p0 : ℝ≥0 := ⟨p.val, p.pos.le⟩
    have hp0coe : (p0 : ℝ≥0∞) = p.q := by
      rw [ENNReal.coe_nnreal_eq]
      rfl
    have hfinrank : Module.finrank ℝ (PParabolic.Space n) = n := by
      simp [PParabolic.Space]
    have hp0_one : (1 : ℝ≥0) ≤ p0 := by
      exact_mod_cast p.one_lt.le
    have hp0_dim : p0 < Module.finrank ℝ (PParabolic.Space n) := by
      rw [hfinrank]
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact_mod_cast hp_lt_two.trans_le hnR
    have hpq : (p0 : ℝ)⁻¹ - (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ ≤ ((2 : ℝ≥0) : ℝ)⁻¹ := by
      rw [hfinrank]
      change p.val⁻¹ - (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hn)
      have hp0 : 0 < p.val := p.pos
      have hden : 0 < (n : ℝ) + 2 := by positivity
      have hcrit : 0 < 2 * (n : ℝ) / ((n : ℝ) + 2) := div_pos (mul_pos two_pos hn0) hden
      have hinv : p.val⁻¹ < (2 * (n : ℝ) / ((n : ℝ) + 2))⁻¹ :=
        by simpa only [one_div] using one_div_lt_one_div_of_lt hcrit hp
      have heq : (2 * (n : ℝ) / ((n : ℝ) + 2))⁻¹ =
          ((2 : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
        field_simp
      rw [heq] at hinv
      linarith
    let C : ℝ≥0∞ := eLpNormLESNormFDerivOfLeConst ℝ volume D p0 2
    let G : ℕ → ℝ≥0∞ := fun k => ∑ i,
      eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
        (volume.restrict D)
    let L : ℝ≥0∞ := ∑ i,
      eLpNorm (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict D)
    have hcoord (i : Fin n) : Tendsto
        (fun k => eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
          (volume.restrict D)) atTop
        (𝓝 (eLpNorm (fun x => u.toW1pFunction.grad x i) p.q
          (volume.restrict D))) := by
      apply Wiener.tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
      · intro k
        exact ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply
          continuous_const |>.aestronglyMeasurable
      · exact (u.toW1pFunction.gradMemLp i).aestronglyMeasurable
      · exact (u.toW1pFunction.gradMemLp i).2.ne
      · exact u.tendsto_approx_grad i
    have hG : Tendsto G atTop (𝓝 L) := by
      simpa [G, L] using tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
    have hLtop : L ≠ ⊤ := by
      simp only [L]
      exact ENNReal.sum_ne_top.2 fun i _ => (u.toW1pFunction.gradMemLp i).2.ne
    have hLlt : L < L + 1 := ENNReal.lt_add_right hLtop (by simp)
    have hGevent : ∀ᶠ k in atTop, G k ≤ L + 1 :=
      ((tendsto_order.1 hG).2 _ hLlt).mono fun _ h => h.le
    have happBound : ∀ᶠ k in atTop,
        eLpNorm (u.approx k) 2 (volume.restrict D) ≤ C * (L + 1) := by
      filter_upwards [hGevent] with k hk
      have hsupp : Function.support (u.approx k) ⊆ D :=
        (subset_tsupport _).trans (u.approx_support_subset k)
      have hsob := eLpNorm_le_eLpNorm_fderiv_of_le (μ := volume)
        ((u.approx_smooth k).of_le (by simp)) hsupp hp0_one hp0_dim hpq hDbounded
      calc
        eLpNorm (u.approx k) 2 (volume.restrict D) ≤ eLpNorm (u.approx k) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ C * eLpNorm (fderiv ℝ (u.approx k)) p.q volume := by
          simpa [C, hp0coe] using hsob
        _ ≤ C * G k := by gcongr; exact Wiener.approx_fderiv_eLpNorm_le_sum p u k
        _ ≤ C * (L + 1) := by gcongr
    have htendMeasure : TendstoInMeasure (volume.restrict D) u.approx atTop
        u.toW1pFunction.toFun := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (show p.q ≠ 0 by
        simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos])
      · intro k
        exact (u.approx_smooth k).continuous.aestronglyMeasurable
      · exact u.toW1pFunction.memLp.aestronglyMeasurable
      · exact u.tendsto_approx
    have hnorm : eLpNorm u.toW1pFunction.toFun 2 (volume.restrict D) ≤ C * (L + 1) :=
      eLpNorm_le_of_tendstoInMeasure happBound htendMeasure
        (fun k => (u.approx_smooth k).continuous.aestronglyMeasurable)
    refine ⟨u.toW1pFunction.memLp.aestronglyMeasurable, hnorm.trans_lt ?_⟩
    exact ENNReal.mul_lt_top (by simp [C]) (ENNReal.add_lt_top.2 ⟨by
      simp only [L]
      exact ENNReal.sum_lt_top.2 fun i _ => (u.toW1pFunction.gradMemLp i).2, by simp⟩)

end Wiener
