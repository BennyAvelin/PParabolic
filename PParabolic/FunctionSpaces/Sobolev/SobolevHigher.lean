/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.W10pFunction
end Wiener.W10pFunction


/-! # Higher integrability of zero-trace Sobolev witnesses -/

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


/-- The supported smooth Sobolev inequality passes to the actual zero-trace witness.
The lower gradient exponent is at most the original exponent. -/
private theorem W10pFunction.memLp_of_sobolev_exponents {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent) (r q : ℝ≥0)
    (hr : 1 ≤ r) (hrp : (r : ℝ) ≤ p.val)
    (hrn : r < Module.finrank ℝ (PParabolic.Space n))
    (hpq : (r : ℝ)⁻¹ - (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    MemLp u.toW1pFunction.toFun q (volume.restrict D) := by
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hrpos : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)
  have hrpE : (r : ℝ≥0∞) ≤ p.q := by
    rw [ENNReal.coe_nnreal_eq, PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hrp
  let C : ℝ≥0∞ := eLpNormLESNormFDerivOfLeConst ℝ volume D r q
  let K : ℝ≥0∞ := (volume.restrict D) Set.univ ^
    (1 / (r : ℝ≥0∞).toReal - 1 / p.q.toReal)
  have hKfin : K < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg _ (measure_lt_top _ _).ne
    simp only [ENNReal.coe_toReal, PParabolic.Exponent.q, ENNReal.toReal_ofReal p.pos.le]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hrpos hrp)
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
    apply tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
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
      eLpNorm (u.approx k) q (volume.restrict D) ≤ C * (K * (L + 1)) := by
    filter_upwards [hGevent] with k hk
    have hsupp : Function.support (u.approx k) ⊆ D :=
      (subset_tsupport _).trans (u.approx_support_subset k)
    have hsob := eLpNorm_le_eLpNorm_fderiv_of_le (μ := volume)
      ((u.approx_smooth k).of_le (by simp)) hsupp hr hrn hpq hDbounded
    calc
      eLpNorm (u.approx k) q (volume.restrict D) ≤ eLpNorm (u.approx k) q volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ C * eLpNorm (fderiv ℝ (u.approx k)) r volume := by
        exact hsob
      _ ≤ C * (K * G k) := by
        apply mul_le_mul' le_rfl
        calc
          eLpNorm (fderiv ℝ (u.approx k)) r volume ≤
              ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) r
                (volume.restrict D) := approx_fderiv_eLpNorm_le_sum p u k r (by exact_mod_cast hr)
          _ ≤ ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
                (volume.restrict D) * K := by
            apply Finset.sum_le_sum
            intro i _
            exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrpE
              (((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply
                continuous_const).aestronglyMeasurable
          _ = K * G k := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ C * (K * (L + 1)) := by gcongr
  have htendMeasure : TendstoInMeasure (volume.restrict D) u.approx atTop
      u.toW1pFunction.toFun := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (show p.q ≠ 0 by
      simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos])
    · intro k
      exact (u.approx_smooth k).continuous.aestronglyMeasurable
    · exact u.toW1pFunction.memLp.aestronglyMeasurable
    · exact u.tendsto_approx
  have hnorm : eLpNorm u.toW1pFunction.toFun q (volume.restrict D) ≤ C * (K * (L + 1)) :=
    eLpNorm_le_of_tendstoInMeasure happBound htendMeasure
      (fun k => (u.approx_smooth k).continuous.aestronglyMeasurable)
  refine ⟨u.toW1pFunction.memLp.aestronglyMeasurable, hnorm.trans_lt ?_⟩
  exact ENNReal.mul_lt_top (by simp [C])
    (ENNReal.mul_lt_top hKfin (ENNReal.add_lt_top.2 ⟨by
      simp only [L]
      exact ENNReal.sum_lt_top.2 fun i _ => (u.toW1pFunction.gradMemLp i).2, by simp⟩))

/-- Literal lower gradient exponent, midway between the strict threshold
(together with one) and the smaller of the original exponent and two. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  (max 1 (2 * (n : ℝ) / ((n : ℝ) + 2)) + min p.val 2) / 2

/-- Literal higher value exponent, midway between two and the Sobolev exponent
of `higherSobolevGradientExponent`. It depends only on dimension and p. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.higherSobolevExponent (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  (2 + ((PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p)⁻¹ - (n : ℝ)⁻¹)⁻¹) / 2

/-- The two literal exponents satisfy the supported smooth Sobolev inequality
and give a value exponent strictly above two throughout the strict p range. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.higher_sobolev_exponents_valid {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    1 < PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p ∧
      PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p ≤ p.val ∧
      PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p < (n : ℝ) ∧
      2 < PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p ∧
      (PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p)⁻¹ - (n : ℝ)⁻¹ ≤
        (PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p)⁻¹ := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le two_pos hnR
  let c : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 2)
  let r := PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p
  let q := PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p
  have hcpos : 0 < c := div_pos (mul_pos two_pos hn0) (by positivity)
  have hc2 : c < 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
    linarith only
  have hgap : max 1 c < min p.val 2 :=
    max_lt (lt_min p.one_lt (by norm_num)) (lt_min hp hc2)
  have hrlo : max 1 c < r := by
    change max 1 c < (max 1 c + min p.val 2) / 2
    linarith only [hgap]
  have hrhi : r < min p.val 2 := by
    change (max 1 c + min p.val 2) / 2 < min p.val 2
    linarith only [hgap]
  have hr1 : 1 < r := (le_max_left 1 c).trans_lt hrlo
  have hcr : c < r := (le_max_right 1 c).trans_lt hrlo
  have hrp : r < p.val := hrhi.trans_le (min_le_left _ _)
  have hr2 : r < 2 := hrhi.trans_le (min_le_right _ _)
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hrn : r < n := hr2.trans_le hnR
  have hspos : 0 < r⁻¹ - (n : ℝ)⁻¹ := by
    exact sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt hrpos hrn)
  have hslt : r⁻¹ - (n : ℝ)⁻¹ < (2 : ℝ)⁻¹ := by
    have hinv := one_div_lt_one_div_of_lt hcpos hcr
    have heq : c⁻¹ = (2 : ℝ)⁻¹ + (n : ℝ)⁻¹ := by
      dsimp [c]
      field_simp
    simp only [one_div] at hinv
    rw [heq] at hinv
    linarith only [hinv]
  have htop : 2 < (r⁻¹ - (n : ℝ)⁻¹)⁻¹ := by
    have h := one_div_lt_one_div_of_lt hspos hslt
    norm_num only [one_div, inv_inv] at h
    exact h
  have hq2 : 2 < q := by
    change 2 < (2 + (r⁻¹ - (n : ℝ)⁻¹)⁻¹) / 2
    linarith only [htop]
  have hqtop : q < (r⁻¹ - (n : ℝ)⁻¹)⁻¹ := by
    change (2 + (r⁻¹ - (n : ℝ)⁻¹)⁻¹) / 2 < (r⁻¹ - (n : ℝ)⁻¹)⁻¹
    linarith only [htop]
  have hqpos : 0 < q := two_pos.trans hq2
  have hsq : r⁻¹ - (n : ℝ)⁻¹ ≤ q⁻¹ := by
    have h := one_div_lt_one_div_of_lt hqpos hqtop
    simp only [one_div, inv_inv] at h
    exact h.le
  exact ⟨hr1, hrp.le, hrn, hq2, hsq⟩

/-- The strict parabolic threshold leaves room for a finite exponent above two.
The witnesses are the literal midpoint formulas, independent of the domain. -/
private theorem exists_higher_sobolev_exponents {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ r q : ℝ≥0, 1 ≤ r ∧ (r : ℝ) ≤ p.val ∧
      r < Module.finrank ℝ (PParabolic.Space n) ∧ 2 < (q : ℝ) ∧
      (r : ℝ)⁻¹ - (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
  obtain ⟨hr1, hrp, hrn, hq2, hsq⟩ := PParabolic.FunctionSpaces.Internal.higher_sobolev_exponents_valid hn p hp
  refine ⟨⟨PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p, (zero_lt_one.trans hr1).le⟩,
    ⟨PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p, (two_pos.trans hq2).le⟩, ?_, hrp, ?_, hq2, ?_⟩
  · exact_mod_cast hr1.le
  · have hfinrank : Module.finrank ℝ (PParabolic.Space n) = n := by simp [PParabolic.Space]
    rw [hfinrank]
    exact_mod_cast hrn
  · change (PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p)⁻¹ -
      (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ ≤ (PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p)⁻¹
    simpa [PParabolic.Space] using hsq

/-- Actual zero-trace witnesses have higher integrability at the fixed literal
exponent. No domain or function enters the formula for the exponent. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_higher {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    MemLp u.toW1pFunction.toFun (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p))
      (volume.restrict D) := by
  obtain ⟨hr1, hrp, hrn, hq2, hsq⟩ := PParabolic.FunctionSpaces.Internal.higher_sobolev_exponents_valid hn p hp
  let r : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p, (zero_lt_one.trans hr1).le⟩
  let q : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p, (two_pos.trans hq2).le⟩
  have hr : 1 ≤ r := by exact_mod_cast hr1.le
  have hrdim : r < Module.finrank ℝ (PParabolic.Space n) := by
    have hfinrank : Module.finrank ℝ (PParabolic.Space n) = n := by simp [PParabolic.Space]
    rw [hfinrank]
    exact_mod_cast hrn
  have hpq : (r : ℝ)⁻¹ - (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
    change (PParabolic.FunctionSpaces.Internal.higherSobolevGradientExponent n p)⁻¹ -
      (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ ≤ (PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p)⁻¹
    simpa [PParabolic.Space] using hsq
  have h := (Wiener.W10pFunction.memLp_of_sobolev_exponents (u := u) hDbounded p r q hr hrp hrdim hpq)
  rw [ENNReal.coe_nnreal_eq, show (q : ℝ) = PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p from rfl] at h
  exact h

/-- A single exponent above two works for every bounded domain and every actual
zero-trace witness. No higher-integrability assumption is an input. -/
private theorem W10pFunction.exists_memLp_higher {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ q : ℝ, 2 < q ∧ ∀ (D : Set (PParabolic.Space n)), Bornology.IsBounded D →
      ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        MemLp u.toW1pFunction.toFun (ENNReal.ofReal q) (volume.restrict D) := by
  refine ⟨PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p, (PParabolic.FunctionSpaces.Internal.higher_sobolev_exponents_valid hn p hp).2.2.2.1,
    fun D hb u => ?_⟩
  exact (PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_higher (u := u) hn p hp hb)

end Wiener
