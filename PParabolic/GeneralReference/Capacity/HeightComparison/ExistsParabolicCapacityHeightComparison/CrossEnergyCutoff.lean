/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.TestFunctions.TimeCutoff
public import PParabolic.FunctionSpaces.TimeDependent.ForwardExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Proof-specific cutoff dissipation estimates for the capacity height comparison. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- The lower-ramp
width of the literal terminal cutoff. -/
def cutoffWidth (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)

/-- The terminal
time of the literal cutoff's plateau. -/
def upperRampStart (b : ℝ) (m : ℕ) : ℝ := b + (m : ℝ)

/-- The literal
smooth terminal cutoff supplied by the symmetric cutoff geometry. -/
def timeCutoff (b : ℝ) (m : ℕ) : ℝ → ℝ := fun t =>
  Real.smoothTransition ((t - b) / cutoffWidth m - 1) *
    Real.smoothTransition (upperRampStart b m + 1 - t)

/-- The literal
finite slab on which the terminal cutoff is tested. -/
def crossEnergyCutoffPairingSlab {n : ℕ} (D : Set (Space n)) (b : ℝ) (m : ℕ) :
    Set (Space n × ℝ) :=
  D ×ˢ Ioo (b + cutoffWidth m / 2)
    (upperRampStart b m + 2)

/-- The negative
part of the time derivative of the cutoff. -/
def negativeTimeCutoffDerivative (b : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  max 0 (-deriv (timeCutoff b m) t)

/-- The time
coefficient used with the literal future average. -/
def crossEnergyCutoffDissipationWeight {n : ℕ} (θ : ℝ → ℝ) (τ : ℝ)
    (q v : Space n × ℝ → ℝ) : Space n × ℝ → ℝ := fun z =>
  deriv θ z.2 * v z + θ z.2 * ((v z - q z) / τ)

/-- The time term
on a finite slab. -/
def crossEnergyCutoffDissipationIntegral {n : ℕ} (D : Set (Space n)) (a c : ℝ)
    (θ : ℝ → ℝ) (τ : ℝ) (q v : Space n × ℝ → ℝ) : ℝ :=
  ∫ z in D ×ˢ Ioo a c, q z * crossEnergyCutoffDissipationWeight θ τ q v z

/-- The explicit
cutoff error on a finite slab. -/
def collarErrorIntegral {n : ℕ} (D : Set (Space n)) (a c : ℝ)
    (θ : ℝ → ℝ) (q v : Space n × ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ z in D ×ˢ Ioo a c,
    max 0 (-deriv θ z.2) * (q z - v z) ^ 2

private theorem source_height_continuous_compact_abs_bound
    (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ C := by
  have hbdd : BddAbove (range fun t : ℝ => |f t|) := by
    simpa only [Real.norm_eq_abs] using hf.norm.bddAbove_range_of_hasCompactSupport hfc.norm
  refine ⟨sSup (range fun t : ℝ => |f t|), ?_, ?_⟩
  · exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  · intro t
    exact le_csSup hbdd ⟨t, rfl⟩

private theorem source_height_interval_square_ibp
    {a c : ℝ} (hac : a < c) (θ v g : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθa : θ a = 0) (hθc : θ c = 0)
    (hv : AbsolutelyContinuousOnInterval v a c)
    (hder : ∀ᵐ t ∂volume.restrict (Ioo a c), HasDerivAt v (g t) t) :
    (∫ t in Ioo a c, θ t * (v t * g t)) =
      -(∫ t in Ioo a c, deriv θ t * v t ^ 2 / 2) := by
  have hθon : ContDiffOn ℝ 1 θ (uIcc a c) :=
    (hθ.of_le (by norm_num)).contDiffOn.mono (Set.subset_univ _)
  have hθac : AbsolutelyContinuousOnInterval θ a c :=
    hθon.absolutelyContinuousOnInterval
  have hibp := hθac.integral_mul_deriv_eq_deriv_mul (hv.mul hv)
  rw [hθa, hθc, zero_mul, zero_mul, sub_self, zero_sub,
    intervalIntegral.integral_of_le hac.le, intervalIntegral.integral_of_le hac.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  have hleft : (∫ t in Ioo a c, θ t * deriv (v * v) t) =
      2 * (∫ t in Ioo a c, θ t * (v t * g t)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hder] with t ht
    rw [(ht.mul ht).deriv]
    ring
  have hright : (∫ t in Ioo a c, deriv θ t * (v * v) t) =
      2 * (∫ t in Ioo a c, deriv θ t * v t ^ 2 / 2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [Pi.mul_apply]
    ring
  rw [hleft, hright] at hibp
  nlinarith

private theorem source_height_pointwise_dissipation_bound
    (τ θ dθ q v : ℝ) (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hzero : 0 < dθ → q = 0) :
    dθ * q ^ 2 / 2 - (θ / τ + dθ / 2) * (q - v) ^ 2 ≤
      (1 / 2) * max 0 (-dθ) * (q - v) ^ 2 := by
  by_cases hdθ : dθ ≤ 0
  · have hqterm : dθ * q ^ 2 / 2 ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hdθ (sq_nonneg q)) (by norm_num)
    have hcoef : -(θ / τ + dθ / 2) ≤ (-dθ) / 2 := by
      have hθτ : 0 ≤ θ / τ := div_nonneg hθ hτ.le
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (q - v))
    rw [max_eq_right (neg_nonneg.mpr hdθ)]
    nlinarith
  · have hq : q = 0 := hzero (lt_of_not_ge hdθ)
    have hpos : 0 < dθ := lt_of_not_ge hdθ
    have hcoef : 0 ≤ θ / τ + dθ / 2 := by positivity
    rw [hq, max_eq_left (neg_nonpos.mpr hpos.le)]
    have hnonneg : 0 ≤ (θ / τ + dθ / 2) * (q - v) ^ 2 :=
      mul_nonneg hcoef (sq_nonneg (q - v))
    nlinarith

private theorem source_height_abs_mul_bound
    {x y A B : ℝ} (hA : 0 ≤ A)
    (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) hA

private theorem source_height_abs_add_le (x y : ℝ) :
    |x + y| ≤ |x| + |y| := by
  calc
    |x + y| = |x - -y| := by congr 1; ring
    _ ≤ |x| + |-y| := by simpa using abs_sub_le x 0 (-y)
    _ = |x| + |y| := by rw [abs_neg]

private theorem source_height_section_dissipation
    {b a c τ M : ℝ} (hba : b < a) (hac : a < c) (hτ : 0 < τ)
    (hM : 0 ≤ M) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi b)))
    (hfbound : ∀ t ∈ Ioi b, |f t| ≤ M)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθnonneg : ∀ t, 0 ≤ θ t)
    (hθsupp : tsupport θ ⊆ Ioo a c)
    (hzero : ∀ t ∈ Ioo a c, 0 < deriv θ t → f t = 0) :
    let v : ℝ → ℝ := fun t =>
      τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t - s) / τ)
    (∫ t in Ioo a c,
      f t * (deriv θ t * v t + θ t * ((v t - f t) / τ))) ≤
      (1 / 2) * ∫ t in Ioo a c,
        max 0 (-deriv θ t) * (f t - v t) ^ 2 := by
  dsimp only
  let v : ℝ → ℝ := fun t =>
    τ⁻¹ * ∫ s in Ioi t, f s * Real.exp ((t - s) / τ)
  let μ : Measure ℝ := volume.restrict (Ioo a c)
  let g : ℝ → ℝ := fun t => (v t - f t) / τ
  let L : ℝ → ℝ := fun t => deriv θ t * v t + θ t * g t
  let A : ℝ → ℝ := fun t => deriv θ t * f t ^ 2 / 2
  let B : ℝ → ℝ := fun t => (θ t / τ + deriv θ t / 2) * (f t - v t) ^ 2
  let C : ℝ → ℝ := fun t => deriv θ t * v t ^ 2 / 2
  let D : ℝ → ℝ := fun t => θ t * v t * g t
  let E : ℝ → ℝ := fun t => max 0 (-deriv θ t) * (f t - v t) ^ 2
  let F : ℝ → ℝ := fun t => f t * L t
  let _ : IsFiniteMeasure μ := by
    dsimp [μ]
    exact isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hIoi : Ioo a c ⊆ Ioi b := fun t ht => hba.trans ht.1
  have hfI : AEStronglyMeasurable f μ := by
    exact hf.mono_measure (Measure.restrict_mono_set volume hIoi)
  have hweight :=
    PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded
      hτ hf hfbound
  have hvAC : AbsolutelyContinuousOnInterval v a c :=
    PParabolic.Capacity.Internal.Necessity.forward_exponential_absolutelyContinuousOnInterval
      hτ hba hac hweight
  have hvbound {t : ℝ} (ht : t ∈ Ioo a c) : |v t| ≤ M := by
    exact PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le
      hτ hf hfbound (hba.trans ht.1)
  have hvcont : ContinuousOn v (Icc a c) := by
    simpa only [uIcc_of_le hac.le] using hvAC.continuousOn
  have hvI : AEStronglyMeasurable v μ :=
    (hvcont.mono (by intro t ht; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).aestronglyMeasurable
      measurableSet_Ioo
  have hf2 : MemLp f 2 μ := by
    apply MemLp.of_bound hfI M
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hfbound t (hba.trans ht.1)
  have hv2 : MemLp v 2 μ := by
    apply MemLp.of_bound hvI M
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hvbound ht
  have hθbounds := source_height_continuous_compact_abs_bound
    θ hθ.continuous hθc
  obtain ⟨Cθ, hCθ, hθbound⟩ := hθbounds
  have hθdcont := hθ.continuous_deriv (by norm_num)
  have hθdbounds := source_height_continuous_compact_abs_bound
    (deriv θ) hθdcont hθc.deriv
  obtain ⟨Cd, hCd, hθdbound⟩ := hθdbounds
  have hθI : AEStronglyMeasurable θ μ := hθ.continuous.aestronglyMeasurable
  have hθdI : AEStronglyMeasurable (deriv θ) μ := hθdcont.aestronglyMeasurable
  have hgI : AEStronglyMeasurable g μ := by
    simpa [g, div_eq_mul_inv, mul_comm] using (hvI.sub hfI).const_mul τ⁻¹
  have hLI : AEStronglyMeasurable L μ := by
    dsimp [L]
    exact (hθdI.mul hvI).add (hθI.mul hgI)
  have hAI : AEStronglyMeasurable A μ := by
    dsimp [A]
    have hfSq : AEStronglyMeasurable (fun t => f t ^ 2) μ := by
      exact (hfI.mul hfI).congr (Eventually.of_forall fun t => by simp [pow_two])
    simpa [div_eq_mul_inv, mul_comm] using (hθdI.mul hfSq).const_mul (2⁻¹)
  have hBI : AEStronglyMeasurable B μ := by
    dsimp [B]
    have hcoef : AEStronglyMeasurable (fun t => θ t / τ + deriv θ t / 2) μ := by
      exact ((hθI.const_mul τ⁻¹).add (hθdI.const_mul (2⁻¹))).congr
        (Eventually.of_forall fun t => by simp [div_eq_mul_inv, mul_comm])
    have hdiffSq : AEStronglyMeasurable (fun t => (f t - v t) ^ 2) μ := by
      exact ((hfI.sub hvI).mul (hfI.sub hvI)).congr
        (Eventually.of_forall fun t => by simp [pow_two])
    exact hcoef.mul hdiffSq
  have hCI : AEStronglyMeasurable C μ := by
    dsimp [C]
    have hvSq : AEStronglyMeasurable (fun t => v t ^ 2) μ := by
      exact (hvI.mul hvI).congr (Eventually.of_forall fun t => by simp [pow_two])
    simpa [div_eq_mul_inv, mul_comm] using (hθdI.mul hvSq).const_mul (2⁻¹)
  have hDI : AEStronglyMeasurable D μ := by
    dsimp [D]
    exact (hθI.mul (hvI.mul hgI)).congr
      (Eventually.of_forall fun t => by simp [mul_assoc])
  have hEI : AEStronglyMeasurable E μ := by
    dsimp [E]
    have hdiffSq : AEStronglyMeasurable (fun t => (f t - v t) ^ 2) μ := by
      exact ((hfI.sub hvI).mul (hfI.sub hvI)).congr
        (Eventually.of_forall fun t => by simp [pow_two])
    exact (continuous_const.max (hθdcont.neg)).aestronglyMeasurable.mul
      hdiffSq
  have hFI : AEStronglyMeasurable F μ := by
    dsimp [F]
    exact hfI.mul hLI
  have hfb {t : ℝ} (ht : t ∈ Ioo a c) : |f t| ≤ M :=
    hfbound t (hba.trans ht.1)
  have hgb {t : ℝ} (ht : t ∈ Ioo a c) : |g t| ≤ (M + M) / τ := by
    dsimp [g]
    rw [abs_div, abs_of_pos hτ]
    apply div_le_div_of_nonneg_right _ hτ.le
    calc
      |v t - f t| ≤ |v t| + |f t| := by simpa using abs_sub_le (v t) 0 (f t)
      _ ≤ M + M := add_le_add (hvbound ht) (hfb ht)
  have hLb {t : ℝ} (ht : t ∈ Ioo a c) :
      |L t| ≤ Cd * M + Cθ * ((M + M) / τ) := by
    dsimp [L]
    calc
      |deriv θ t * v t + θ t * g t| ≤
          |deriv θ t * v t| + |θ t * g t| :=
            source_height_abs_add_le _ _
      _ ≤ Cd * M + Cθ * ((M + M) / τ) := by
        apply add_le_add
        · exact source_height_abs_mul_bound hCd
            (hθdbound t) (hvbound ht)
        · exact source_height_abs_mul_bound hCθ
            (hθbound t) (hgb ht)
  have hFb {t : ℝ} (ht : t ∈ Ioo a c) :
      |F t| ≤ M * (Cd * M + Cθ * ((M + M) / τ)) := by
    dsimp [F]
    exact source_height_abs_mul_bound hM
      (hfb ht) (hLb ht)
  have hAb {t : ℝ} (ht : t ∈ Ioo a c) :
      |A t| ≤ (Cd * M ^ 2) / 2 := by
    dsimp [A]
    have hf2b : |f t ^ 2| ≤ M ^ 2 := by
      rw [abs_pow]
      exact (sq_le_sq₀ (abs_nonneg (f t)) hM).2 (hfb ht)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right
      (source_height_abs_mul_bound hCd
        (hθdbound t) hf2b) (by norm_num)
  have hcoefb {t : ℝ} (ht : t ∈ Ioo a c) :
      |θ t / τ + deriv θ t / 2| ≤ Cθ / τ + Cd / 2 := by
    calc
      |θ t / τ + deriv θ t / 2| ≤ |θ t / τ| + |deriv θ t / 2| :=
        source_height_abs_add_le _ _
      _ = |θ t| / τ + |deriv θ t| / 2 := by
        rw [abs_div, abs_of_pos hτ, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ Cθ / τ + Cd / 2 := by
        exact add_le_add (div_le_div_of_nonneg_right (hθbound t) hτ.le)
          (div_le_div_of_nonneg_right (hθdbound t) (by norm_num))
  have hdiffb {t : ℝ} (ht : t ∈ Ioo a c) :
      |f t - v t| ≤ M + M :=
    calc
      |f t - v t| ≤ |f t| + |v t| := by simpa using abs_sub_le (f t) 0 (v t)
      _ ≤ M + M := add_le_add (hfb ht) (hvbound ht)
  have hBb {t : ℝ} (ht : t ∈ Ioo a c) :
      |B t| ≤ (Cθ / τ + Cd / 2) * (M + M) ^ 2 := by
    dsimp [B]
    have hsquare : |(f t - v t) ^ 2| ≤ (M + M) ^ 2 := by
      rw [abs_pow]
      exact (sq_le_sq₀ (abs_nonneg (f t - v t)) (by positivity)).2 (hdiffb ht)
    exact source_height_abs_mul_bound
      (add_nonneg (div_nonneg hCθ hτ.le) (div_nonneg hCd (by norm_num)))
      (hcoefb ht) hsquare
  have hCb {t : ℝ} (ht : t ∈ Ioo a c) : |C t| ≤ (Cd * M ^ 2) / 2 := by
    dsimp [C]
    have hv2b : |v t ^ 2| ≤ M ^ 2 := by
      rw [abs_pow]
      exact (sq_le_sq₀ (abs_nonneg (v t)) hM).2 (hvbound ht)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right
      (source_height_abs_mul_bound hCd
        (hθdbound t) hv2b) (by norm_num)
  have hDb {t : ℝ} (ht : t ∈ Ioo a c) :
      |D t| ≤ Cθ * M * ((M + M) / τ) := by
    dsimp [D]
    exact source_height_abs_mul_bound
      (mul_nonneg hCθ hM)
      (source_height_abs_mul_bound hCθ (hθbound t) (hvbound ht))
      (hgb ht)
  have hwtb {t : ℝ} : 0 ≤ max 0 (-deriv θ t) ∧
      max 0 (-deriv θ t) ≤ Cd := by
    constructor
    · exact le_max_left _ _
    · apply max_le hCd
      have hneg : |-(deriv θ t)| ≤ Cd := by
        simpa only [abs_neg] using hθdbound t
      exact le_trans (le_abs_self (-(deriv θ t))) hneg
  have hEb {t : ℝ} (ht : t ∈ Ioo a c) :
      |E t| ≤ Cd * (M + M) ^ 2 := by
    dsimp [E]
    have hwtabs : |max 0 (-deriv θ t)| ≤ Cd := by
      rw [abs_of_nonneg hwtb.1]
      exact hwtb.2
    have hsquare : |(f t - v t) ^ 2| ≤ (M + M) ^ 2 := by
      rw [abs_pow]
      exact (sq_le_sq₀ (abs_nonneg (f t - v t)) (by positivity)).2 (hdiffb ht)
    exact source_height_abs_mul_bound hCd
      hwtabs hsquare
  have hFint : Integrable F μ := Integrable.of_bound hFI
      (M * (Cd * M + Cθ * ((M + M) / τ))) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa only [Real.norm_eq_abs] using hFb ht)
  have hAint : Integrable A μ := Integrable.of_bound hAI ((Cd * M ^ 2) / 2) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hAb ht)
  have hBint : Integrable B μ := Integrable.of_bound hBI
      ((Cθ / τ + Cd / 2) * (M + M) ^ 2) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa only [Real.norm_eq_abs] using hBb ht)
  have hCint : Integrable C μ := Integrable.of_bound hCI ((Cd * M ^ 2) / 2) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hCb ht)
  have hDint : Integrable D μ := Integrable.of_bound hDI
      (Cθ * M * ((M + M) / τ)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa only [Real.norm_eq_abs] using hDb ht)
  have hEint : Integrable E μ := Integrable.of_bound hEI (Cd * (M + M) ^ 2) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hEb ht)
  have hder := (PParabolic.Capacity.Internal.Necessity.forward_exponential_ae_hasDerivAt
      hτ hweight).filter_mono
    (ae_mono (Measure.restrict_mono_set volume hIoi))
  have hder' : ∀ᵐ t ∂μ, HasDerivAt v ((v t - f t) / τ) t := by
    simpa [μ, v] using hder
  have haNot : a ∉ tsupport θ := by
    intro ha
    exact (lt_irrefl a) (hθsupp ha).1
  have hcNot : c ∉ tsupport θ := by
    intro hc
    exact (lt_irrefl c) (hθsupp hc).2
  have hθa : θ a = 0 := image_eq_zero_of_notMem_tsupport haNot
  have hθc : θ c = 0 := image_eq_zero_of_notMem_tsupport hcNot
  have hIBP := source_height_interval_square_ibp hac θ v g hθ hθa hθc hvAC hder'
  have hidentity : (∫ t in Ioo a c, F t) =
      (∫ t in Ioo a c, A t) - (∫ t in Ioo a c, B t) := by
    have hpoint (t : ℝ) : F t = A t - B t + (C t + D t) := by
      dsimp [F, L, A, B, C, D, g]
      field_simp [ne_of_gt hτ]
      ring
    calc
      (∫ t in Ioo a c, F t) =
          ∫ t in Ioo a c, A t - B t + (C t + D t) := by
        apply integral_congr_ae
        exact Eventually.of_forall hpoint
      _ = ((∫ t in Ioo a c, A t) - (∫ t in Ioo a c, B t)) +
          ((∫ t in Ioo a c, C t) + (∫ t in Ioo a c, D t)) := by
        have hadd : (∫ t, (A t - B t) + (C t + D t) ∂μ) =
            (∫ t, A t - B t ∂μ) + (∫ t, C t + D t ∂μ) :=
          integral_add (hAint.sub hBint) (hCint.add hDint)
        rw [hadd, integral_sub hAint hBint, integral_add hCint hDint]
      _ = (∫ t in Ioo a c, A t) - (∫ t in Ioo a c, B t) := by
        have hCD : (∫ t in Ioo a c, C t) + (∫ t in Ioo a c, D t) = 0 := by
          have hIBP' : (∫ t in Ioo a c, D t) = -(∫ t in Ioo a c, C t) := by
            simpa [C, D, mul_assoc] using hIBP
          rw [hIBP']
          ring
        rw [hCD]
        ring
  have hpoint_bound (t : ℝ) (ht : t ∈ Ioo a c) : A t - B t ≤ (1 / 2) * E t := by
    dsimp [A, B, E]
    simpa [mul_assoc] using source_height_pointwise_dissipation_bound τ (θ t)
      (deriv θ t) (f t) (v t) hτ (hθnonneg t) (fun hd => hzero t ht hd)
  have hEhalf : Integrable (fun t => (1 / 2) * E t) μ := by
    exact hEint.const_mul (1 / 2)
  have hmono : (∫ t in Ioo a c, A t - B t) ≤
      ∫ t in Ioo a c, (1 / 2) * E t :=
    integral_mono_ae (hAint.sub hBint) hEhalf
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hpoint_bound t ht)
  calc
    (∫ t in Ioo a c, F t) =
        (∫ t in Ioo a c, A t) - (∫ t in Ioo a c, B t) := hidentity
    _ = (∫ t in Ioo a c, A t - B t) := by rw [integral_sub hAint hBint]
    _ ≤ ∫ t in Ioo a c, (1 / 2) * E t := hmono
    _ = (1 / 2) * ∫ t in Ioo a c, E t := by rw [integral_const_mul]

private theorem source_height_scalar_average_eq
    {n : ℕ} (τ : ℝ) (q : Space n × ℝ → ℝ) (z : Space n × ℝ) :
    PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q z =
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ) := by
  rw [PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage]
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  ring

/-- The finite-slab
dissipation estimate for the shared literal scalar future average. -/
theorem source_height_cutoff_dissipation
    {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (b a c τ : ℝ) (hba : b < a) (hac : a < c) (hτ : 0 < τ)
    (q : Space n × ℝ → ℝ)
    (hq : MemLp q p.q (volume.restrict (D ×ˢ Ioi b)))
    (hcap : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ D ×ˢ Ioi b, |q z| ≤ M)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθsupp : tsupport θ ⊆ Ioo a c)
    (hθnonneg : ∀ t, 0 ≤ θ t)
    (hzero : ∀ z ∈ D ×ˢ Ioo a c, 0 < deriv θ z.2 → q z = 0) :
    crossEnergyCutoffDissipationIntegral D a c θ τ q
        (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) ≤
      collarErrorIntegral D a c θ q
        (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q) := by
  obtain ⟨M, hM, hqcap⟩ := hcap
  let U : Set (Space n × ℝ) := D ×ˢ Ioi b
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
  let μ : Measure (Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo a c)
  let μQ : Measure (Space n × ℝ) := μ.prod ν
  let v : Space n × ℝ → ℝ := PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ q
  let g : Space n × ℝ → ℝ := fun z => (v z - q z) / τ
  let L : Space n × ℝ → ℝ := fun z => deriv θ z.2 * v z + θ z.2 * g z
  let F : Space n × ℝ → ℝ := fun z => q z * L z
  let E : Space n × ℝ → ℝ := fun z =>
    max 0 (-deriv θ z.2) * (q z - v z) ^ 2
  have hQsubU : Q ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, hba.trans ht.1⟩
  have hQmeas : MeasurableSet Q := hD.prod measurableSet_Ioo
  have hUprod : μ.prod (volume.restrict (Ioi b)) = volume.restrict U := by
    dsimp [μ, U]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hQprod : μQ = volume.restrict Q := by
    dsimp [μQ, μ, ν, Q]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hDmeasure : volume D < ∞ := hDb.measure_lt_top
  let _ : IsFiniteMeasure μ := by
    dsimp [μ]
    exact isFiniteMeasure_restrict.mpr hDmeasure.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μQ := by
    dsimp [μQ]
    infer_instance
  have hqQ : MemLp q p.q (volume.restrict Q) :=
    hq.mono_measure (Measure.restrict_mono_set volume hQsubU)
  have hqμQ : MemLp q p.q μQ := by
    rw [hQprod]
    exact hqQ
  have hforward :=
    (PParabolic.FunctionSpaces.Evolution.tendsto_forwardExponentialAverage_on_future p D b hD q hq).1 τ hτ
  have hvQ : MemLp v p.q (volume.restrict Q) := by
    simpa [v, U] using
      hforward.mono_measure (Measure.restrict_mono_set volume hQsubU)
  have hvμQ : MemLp v p.q μQ := by
    rw [hQprod]
    exact hvQ
  have hqUμprod : MemLp q p.q (μ.prod (volume.restrict (Ioi b))) := by
    rw [hUprod]
    exact hq
  have hqsections := hqUμprod.aestronglyMeasurable.prodMk_left
  have h2p : (2 : ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q]
    have h := ENNReal.ofReal_le_ofReal hp.le
    simpa using h
  have hq2 : MemLp q 2 μQ := hqμQ.mono_exponent h2p
  have hv2 : MemLp v 2 μQ := hvμQ.mono_exponent h2p
  have hdiff2 : MemLp (fun z => v z - q z) 2 μQ := hv2.sub hq2
  have hg2 : MemLp g 2 μQ := by
    dsimp [g]
    simpa [div_eq_mul_inv, mul_comm] using hdiff2.const_mul τ⁻¹
  have hqvint : Integrable (fun z => q z * v z) μQ := hq2.integrable_mul hv2
  have hqgint : Integrable (fun z => q z * g z) μQ := hq2.integrable_mul hg2
  have hdiffsqint : Integrable
      (fun z => (v z - q z) * (v z - q z)) μQ := hdiff2.integrable_mul hdiff2
  have hθcont : Continuous (fun z : Space n × ℝ => θ z.2) :=
    hθ.continuous.comp continuous_snd
  have hθdcont : Continuous (fun z : Space n × ℝ => deriv θ z.2) :=
    (hθ.continuous_deriv (by norm_num)).comp continuous_snd
  have hWcont : Continuous (fun z : Space n × ℝ => max 0 (-deriv θ z.2)) :=
    continuous_const.max hθdcont.neg
  have hθA : AEStronglyMeasurable (fun z : Space n × ℝ => θ z.2) μQ :=
    hθcont.aestronglyMeasurable
  have hθdA : AEStronglyMeasurable (fun z : Space n × ℝ => deriv θ z.2) μQ :=
    hθdcont.aestronglyMeasurable
  have hWA : AEStronglyMeasurable
      (fun z : Space n × ℝ => max 0 (-deriv θ z.2)) μQ := hWcont.aestronglyMeasurable
  have hqA := hqμQ.aestronglyMeasurable
  have hvA := hvμQ.aestronglyMeasurable
  have hgA : AEStronglyMeasurable g μQ := by
    dsimp [g]
    simpa [div_eq_mul_inv, mul_comm] using (hvA.sub hqA).const_mul τ⁻¹
  have hLA : AEStronglyMeasurable L μQ := by
    dsimp [L]
    exact (hθdA.mul hvA).add (hθA.mul hgA)
  have hEA : AEStronglyMeasurable E μQ := by
    dsimp [E]
    have hdiffA : AEStronglyMeasurable (fun z => (q z - v z) ^ 2) μQ := by
      exact ((hqA.sub hvA).mul (hqA.sub hvA)).congr
        (Eventually.of_forall fun z => by simp [pow_two])
    exact hWA.mul hdiffA
  have hθbounds := source_height_continuous_compact_abs_bound
    θ hθ.continuous hθc
  obtain ⟨Cθ, hCθ, hθbound⟩ := hθbounds
  have hθdglobal := hθ.continuous_deriv (by norm_num)
  have hθdbounds := source_height_continuous_compact_abs_bound
    (deriv θ) hθdglobal hθc.deriv
  obtain ⟨Cd, hCd, hθdbound⟩ := hθdbounds
  have hθdB (z : Space n × ℝ) : ‖deriv θ z.2‖ ≤ Cd := by
    simpa only [Real.norm_eq_abs] using hθdbound z.2
  have hWbound (z : Space n × ℝ) :
      ‖max 0 (-deriv θ z.2)‖ ≤ Cd := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    apply max_le hCd
    have hneg : |-(deriv θ z.2)| ≤ Cd := by
      simpa only [abs_neg] using hθdbound z.2
    exact le_trans (le_abs_self (-(deriv θ z.2))) hneg
  have hterm₁ : Integrable
      (fun z => deriv θ z.2 * (q z * v z)) μQ :=
    hqvint.bdd_mul hθdA (Filter.Eventually.of_forall hθdB)
  have hterm₂ : Integrable
      (fun z => θ z.2 * (q z * g z)) μQ :=
    hqgint.bdd_mul hθA (by
      filter_upwards [] with z
      simpa only [Real.norm_eq_abs] using hθbound z.2)
  have hFint : Integrable F μQ := by
    have hsum : Integrable
        (fun z => deriv θ z.2 * (q z * v z) + θ z.2 * (q z * g z)) μQ :=
      hterm₁.add hterm₂
    apply hsum.congr
    filter_upwards [] with z
    dsimp [F, L]
    ring
  have hEint : Integrable E μQ := by
    have hweighted := hdiffsqint.bdd_mul hWA (Filter.Eventually.of_forall hWbound)
    apply hweighted.congr
    filter_upwards [] with z
    dsimp [E]
    ring
  have hprof : ∀ᵐ x ∂μ,
      (∫ t, F (x,t) ∂ν) ≤ (∫ t, (1 / 2) * E (x,t) ∂ν) := by
    filter_upwards [hqsections, ae_restrict_mem hD] with x hx hxD
    let fₓ : ℝ → ℝ := fun t => q (x,t)
    let vₓ : ℝ → ℝ := fun t => τ⁻¹ *
      ∫ s in Ioi t, fₓ s * Real.exp ((t-s)/τ)
    have hfbound : ∀ t ∈ Ioi b, |fₓ t| ≤ M := by
      intro t ht
      exact hqcap (x,t) ⟨hxD,ht⟩
    have hzerox : ∀ t ∈ Ioo a c, 0 < deriv θ t → fₓ t = 0 := by
      intro t ht hder
      exact hzero (x,t) ⟨hxD,ht⟩ hder
    have hlocal := source_height_section_dissipation
      hba hac hτ hM fₓ hx hfbound θ hθ hθc hθnonneg hθsupp hzerox
    have hleft : (∫ t, F (x,t) ∂ν) =
        (∫ t in Ioo a c,
          fₓ t * (deriv θ t * vₓ t + θ t * ((vₓ t-fₓ t)/τ))) := by
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [F, L, g, v, fₓ, vₓ]
      rw [source_height_scalar_average_eq]
    have hright : (∫ t, (1 / 2) * E (x,t) ∂ν) =
        (1 / 2) * ∫ t in Ioo a c,
          max 0 (-deriv θ t) * (fₓ t-vₓ t)^2 := by
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [E, v, fₓ, vₓ]
      rw [source_height_scalar_average_eq]
    rw [hleft, hright]
    exact hlocal
  have hhalfint : Integrable (fun z => (1 / 2) * E z) μQ := hEint.const_mul (1 / 2)
  have hFouter := hFint.integral_prod_left
  have hEouter := hhalfint.integral_prod_left
  have hmono : (∫ x, ∫ t, F (x,t) ∂ν ∂μ) ≤
      ∫ x, ∫ t, (1 / 2) * E (x,t) ∂ν ∂μ :=
    integral_mono_ae hFouter hEouter hprof
  have hprodF := integral_prod F hFint
  have hprodE := integral_prod (fun z => (1 / 2) * E z) hhalfint
  have htotal : (∫ z, F z ∂μQ) ≤ (1 / 2) * ∫ z, E z ∂μQ := by
    calc
      (∫ z, F z ∂μQ) = ∫ x, ∫ t, F (x,t) ∂ν ∂μ := hprodF
      _ ≤ ∫ x, ∫ t, (1 / 2) * E (x,t) ∂ν ∂μ := hmono
      _ = ∫ z, (1 / 2) * E z ∂μQ := hprodE.symm
      _ = (1 / 2) * ∫ z, E z ∂μQ := by rw [integral_const_mul]
  rw [hQprod] at htotal
  simpa [crossEnergyCutoffDissipationIntegral, collarErrorIntegral,
    crossEnergyCutoffDissipationWeight, F, E, L, g, v] using htotal


private theorem source_height_theta_deriv_nonneg_before_upper_ramp
    (b : ℝ) (m : ℕ) {t : ℝ}
    (ht : t < upperRampStart b m) :
    0 ≤ deriv (timeCutoff b m) t := by
  have hlocal : timeCutoff b m =ᶠ[𝓝 t]
      (fun s => Real.smoothTransition ((s - b) /
        cutoffWidth m - 1)) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have harg : 1 ≤ upperRampStart b m + 1 - s := by
      change s < b + (m : ℝ) at hs
      change 1 ≤ b + (m : ℝ) + 1 - s
      linarith
    change Real.smoothTransition ((s - b) / cutoffWidth m - 1) *
      Real.smoothTransition (upperRampStart b m + 1 - s) =
      Real.smoothTransition ((s - b) / cutoffWidth m - 1)
    rw [Real.smoothTransition.one_of_one_le harg, mul_one]
  have hδ : 0 < cutoffWidth m := by
    dsimp [cutoffWidth]
    positivity
  have hlin : HasDerivAt
      (fun s : ℝ => (s - b) / cutoffWidth m - 1)
      (cutoffWidth m)⁻¹ t := by
    simpa only [Function.comp_def, id_eq, one_div] using
      (((hasDerivAt_id t).sub_const b).div_const
        (cutoffWidth m)).sub_const 1
  have hσ : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition
        ((t - b) / cutoffWidth m - 1))
      ((t - b) / cutoffWidth m - 1) :=
    ((show ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable (by norm_num) _).hasDerivAt
  have hcomp := (hσ.comp t hlin)
  have hθhas : HasDerivAt (timeCutoff b m)
      (deriv Real.smoothTransition
        ((t - b) / cutoffWidth m - 1) *
          (cutoffWidth m)⁻¹) t :=
    hcomp.congr_of_eventuallyEq hlocal
  rw [hθhas.deriv]
  have hn := Real.smoothTransition.monotone.deriv_nonneg
    (x := (t - b) / cutoffWidth m - 1)
  exact mul_nonneg hn (inv_nonneg.mpr hδ.le)

private theorem source_height_theta_deriv_nonpos_above_lower_ramp
    (b : ℝ) (m : ℕ) {t : ℝ}
    (ht : b + 2 * cutoffWidth m < t) :
    deriv (timeCutoff b m) t ≤ 0 := by
  let δ := cutoffWidth m
  let r := upperRampStart b m
  have hδ : 0 < δ := by dsimp [δ, cutoffWidth]; positivity
  have hlocal : timeCutoff b m =ᶠ[𝓝 t]
      (fun s => Real.smoothTransition (r + 1 - s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have harg : 1 ≤ (s - b) / δ - 1 := by
      change b + 2 * δ < s at hs
      have hnum : 2 * δ ≤ s - b := by linarith
      have hratio : 2 ≤ (s - b) / δ := (le_div_iff₀ hδ).2 hnum
      linarith
    change Real.smoothTransition ((s - b) / δ - 1) *
      Real.smoothTransition (r + 1 - s) = Real.smoothTransition (r + 1 - s)
    rw [Real.smoothTransition.one_of_one_le harg, one_mul]
  have hlin : HasDerivAt (fun s : ℝ => r + 1 - s) (-1) t := by
    exact (hasDerivAt_id t).const_sub (r + 1)
  have hσ : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (r + 1 - t)) (r + 1 - t) :=
    ((show ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable (by norm_num) _).hasDerivAt
  have hcomp := hσ.comp t hlin
  have hθhas : HasDerivAt (timeCutoff b m)
      (deriv Real.smoothTransition (r + 1 - t) * -1) t :=
    hcomp.congr_of_eventuallyEq hlocal
  rw [hθhas.deriv]
  have hnonneg := Real.smoothTransition.monotone.deriv_nonneg
    (x := r + 1 - t)
  nlinarith

private theorem source_height_lower_ramp_end_lt_upper_ramp_start
    (b : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    b + 2 * cutoffWidth m <
      upperRampStart b m := by
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) + 2 := by positivity
  have hfrac : 2 / ((m : ℝ) + 2) < (m : ℝ) := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hδ : 2 * cutoffWidth m =
      2 / ((m : ℝ) + 2) := by
    simp [cutoffWidth]
    ring
  rw [hδ, upperRampStart]
  linarith

private theorem source_height_theta_deriv_eq_upper
    (b : ℝ) (m : ℕ) (hm : 2 ≤ m) {t : ℝ}
    (ht : upperRampStart b m ≤ t) :
    deriv (timeCutoff b m) t =
      deriv Real.smoothTransition (upperRampStart b m + 1 - t) * -1 := by
  let δ := cutoffWidth m
  let r := upperRampStart b m
  have hδ : 0 < δ := by dsimp [δ, cutoffWidth]; positivity
  have hlow : b + 2 * δ < t := by
    have hbase : b + 2 * δ < r := by
      simpa [δ, r] using source_height_lower_ramp_end_lt_upper_ramp_start b m hm
    exact lt_of_lt_of_le hbase ht
  have hlocal : timeCutoff b m =ᶠ[𝓝 t]
      (fun s : ℝ => Real.smoothTransition (r + 1 - s)) := by
    filter_upwards [Ioi_mem_nhds hlow] with s hs
    have harg : 1 ≤ (s - b) / δ - 1 := by
      change b + 2 * δ < s at hs
      have hnum : 2 * δ ≤ s - b := by linarith
      have hratio : 2 ≤ (s - b) / δ := (le_div_iff₀ hδ).2 hnum
      linarith
    change Real.smoothTransition ((s - b) / δ - 1) *
      Real.smoothTransition (r + 1 - s) = Real.smoothTransition (r + 1 - s)
    rw [Real.smoothTransition.one_of_one_le harg, one_mul]
  have hlin : HasDerivAt (fun s : ℝ => r + 1 - s) (-1) t :=
    (hasDerivAt_id t).const_sub (r + 1)
  have hσ : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (r + 1 - t)) (r + 1 - t) :=
    ((show ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable (by norm_num) _).hasDerivAt
  have hcomp := hσ.comp t hlin
  have hθhas : HasDerivAt (timeCutoff b m)
      (deriv Real.smoothTransition (r + 1 - t) * -1) t :=
    hcomp.congr_of_eventuallyEq hlocal
  exact hθhas.deriv

private theorem source_height_theta_deriv_zero_after_ramp
    (b : ℝ) (m : ℕ) {t : ℝ}
    (ht : upperRampStart b m + 1 < t) :
    deriv (timeCutoff b m) t = 0 := by
  let r := upperRampStart b m
  have hlocal : timeCutoff b m =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have harg : r + 1 - s ≤ 0 := by
      change r + 1 < s at hs
      linarith
    change Real.smoothTransition ((s - b) /
      cutoffWidth m - 1) * Real.smoothTransition (r + 1 - s) = 0
    rw [Real.smoothTransition.zero_of_nonpos harg, mul_zero]
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ) t := hasDerivAt_const t 0
  have hθhas : HasDerivAt (timeCutoff b m) 0 t :=
    hconst.congr_of_eventuallyEq hlocal
  exact hθhas.deriv

/-- Positive
derivative of the literal cutoff is eventually confined to the initial
interval `(b,b+η)`. -/
theorem source_height_cutoff_lower_ramp_localization
    (b η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ t : ℝ, b < t →
      0 < deriv (timeCutoff b m) t → t < b + η := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / η)
  apply Filter.eventually_atTop.2
  refine ⟨m₀, ?_⟩
  intro m hm t hbt hder
  have hmcast : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hprod : 2 < η * ((m : ℝ) + 2) := by
    have hprod₀ : 2 < η * (m₀ : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hη).1 hm₀
    have hmono : η * (m₀ : ℝ) ≤ η * ((m : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    exact lt_of_lt_of_le hprod₀ hmono
  have hδ : 2 * cutoffWidth m < η := by
    have hden : 0 < (m : ℝ) + 2 := by positivity
    have hfrac : 2 / ((m : ℝ) + 2) < η := (div_lt_iff₀ hden).2 hprod
    calc
      2 * cutoffWidth m = 2 / ((m : ℝ) + 2) := by
        simp [cutoffWidth]
        ring
      _ < η := hfrac
  by_contra hnot
  have htop : b + 2 * cutoffWidth m < t := by
    have hηt : b + η ≤ t := le_of_not_gt hnot
    linarith
  have hnonpos := source_height_theta_deriv_nonpos_above_lower_ramp b m htop
  linarith

/-- The negative
derivative weights have a uniform nonnegative bound and vanish off the
literal terminal collar for all sufficiently large indices. -/
theorem source_height_cutoff_negative_derivative_bound
    (b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ t : ℝ,
      0 ≤ negativeTimeCutoffDerivative b m t ∧
      negativeTimeCutoffDerivative b m t ≤ B ∧
      (t ∉ Icc (upperRampStart b m)
          (upperRampStart b m + 1) →
        negativeTimeCutoffDerivative b m t = 0) := by
  refine ⟨PParabolic.Analysis.smoothTransitionDerivativeBound,
    PParabolic.Analysis.smoothTransitionDerivativeBound_nonneg, ?_⟩
  apply Filter.eventually_atTop.2
  refine ⟨2, ?_⟩
  intro m hm t
  have hm' : 2 ≤ m := hm
  by_cases hlow : t < upperRampStart b m
  · have hd := source_height_theta_deriv_nonneg_before_upper_ramp b m hlow
    have hz : negativeTimeCutoffDerivative b m t = 0 := by
      simp [negativeTimeCutoffDerivative, max_eq_left (by linarith :
        -deriv (timeCutoff b m) t ≤ 0)]
    refine ⟨le_max_left 0 _, ?_, ?_⟩
    · simpa [hz] using PParabolic.Analysis.smoothTransitionDerivativeBound_nonneg
    · intro hout
      exact hz
  · by_cases hhigh : upperRampStart b m + 1 < t
    · have hd := source_height_theta_deriv_zero_after_ramp b m hhigh
      have hz : negativeTimeCutoffDerivative b m t = 0 := by
        simp [negativeTimeCutoffDerivative, hd]
      refine ⟨le_max_left 0 _, ?_, ?_⟩
      · simpa [hz] using PParabolic.Analysis.smoothTransitionDerivativeBound_nonneg
      · intro hout
        exact hz
    · have htc : upperRampStart b m ≤ t ∧
        t ≤ upperRampStart b m + 1 :=
        ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩
      have hd := source_height_theta_deriv_eq_upper b m hm' htc.1
      have hσ := Real.smoothTransition.monotone.deriv_nonneg
        (x := upperRampStart b m + 1 - t)
      have hB := PParabolic.Analysis.abs_deriv_smoothTransition_le_bound
        (upperRampStart b m + 1 - t)
      have hB' : deriv Real.smoothTransition
          (upperRampStart b m + 1 - t) ≤
            PParabolic.Analysis.smoothTransitionDerivativeBound := by
        simpa [abs_of_nonneg hσ] using hB
      have hweight : negativeTimeCutoffDerivative b m t =
          deriv Real.smoothTransition (upperRampStart b m + 1 - t) := by
        simp [negativeTimeCutoffDerivative, hd, hσ]
      refine ⟨?_, ?_, ?_⟩
      · rw [hweight]
        exact hσ
      · rw [hweight]
        exact hB'
      · intro hout
        exact (hout ⟨htc.1, htc.2⟩).elim

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison
