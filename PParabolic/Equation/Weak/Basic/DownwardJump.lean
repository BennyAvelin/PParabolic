/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


/-! A literal spatially constant downward jump belongs to the source class. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak

/-- A spatially constant function with upper value before s and lower afterward.
Its value at s is immaterial to the distributional carrier. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep {n : ℕ} (s upper lower : ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  lower + (Iic s).indicator (fun _ : ℝ => upper - lower) y.2

/-- The jump is jointly measurable without assuming any time continuity. -/
private theorem measurable_downwardStep {n : ℕ} (s upper lower : ℝ) :
    Measurable (PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep (n := n) s upper lower) :=
  measurable_const.add ((measurable_const.indicator measurableSet_Iic).comp measurable_snd)

/-- A constant raw spatial state has zero actual weak gradient on every domain. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const {n : ℕ} (D : Set (PParabolic.Space n)) (a : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => a) (fun _ _ => 0) := by
  have hw := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
    (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i)
      (contDiff_const : ContDiff ℝ 1 (fun _ : PParabolic.Space n => a)))
  simpa only [fderiv_const_apply, zero_apply] using hw

/-- Local energy membership admits jumps and imposes no lateral trace. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_downwardStep {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (b T s upper lower : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T (PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s upper lower) (fun _ => 0) where
  value_aestronglyMeasurable := (Wiener.LocalEnergy.Weak.measurable_downwardStep s upper lower).aestronglyMeasurable
  gradient_aestronglyMeasurable := aestronglyMeasurable_const
  localEnergy := by
    intro U _ hc _ a c _ _ _
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
      (hc.isBounded.subset subset_closure).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict U).prod (volume.restrict (Ioo a c))))
    refine ⟨?_, MemLp.zero, Eventually.of_forall (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const U
      (lower + (Iic s).indicator (fun _ : ℝ => upper - lower) t))⟩
    apply MemLp.of_bound (Wiener.LocalEnergy.Weak.measurable_downwardStep s upper lower).aestronglyMeasurable
      (|lower| + |upper-lower|)
    filter_upwards with y
    by_cases hy : y.2 ∈ Iic s
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, indicator_of_mem hy]
      exact norm_add_le _ _
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, indicator_of_notMem hy, add_zero]
      exact le_add_of_nonneg_right (abs_nonneg _)

/-- The actual joint time derivative is the derivative of each real-time section. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (x : PParabolic.Space n) (t : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t) = deriv (fun r => φ (x,r)) t := by
  have h := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
  exact h.deriv.symm

/-- Joint compact support gives compact support for each actual time section. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hc : HasCompactSupport φ) (x : PParabolic.Space n) : HasCompactSupport (fun t => φ (x,t)) := by
  apply HasCompactSupport.intro (hc.image continuous_snd)
  intro t ht
  exact image_eq_zero_of_notMem_tsupport (fun hm => ht ⟨(x,t), hm, rfl⟩)

/-- The atomic contribution at the jump is computed from the actual derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_downwardStep_time_derivative {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ)
    (s upper lower : ℝ) (x : PParabolic.Space n) :
    (∫ t, -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s upper lower (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t)) =
      -(upper-lower) * φ (x,s) := by
  let f : ℝ → ℝ := fun t => φ (x,t)
  have hf : ContDiff ℝ 1 f := (hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hfc : HasCompactSupport f := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hc x
  have hdi : Integrable (deriv f) := hf.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport hfc.deriv
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hzero : (∫ t, deriv f t) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hf.differentiable one_ne_zero t).hasDerivAt) hdi hfi
  have heq : (fun t => -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s upper lower (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t)) =
      (fun t => (-lower) * deriv f t - (Iic s).indicator
        (fun r => (upper-lower) * deriv f r) t) := by
    funext t
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ]
    by_cases ht : t ∈ Iic s
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, indicator_of_mem ht, f]
      ring
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, indicator_of_notMem ht, add_zero, sub_zero, f]
  rw [heq, integral_sub (hdi.const_mul _) ((hdi.const_mul _).indicator measurableSet_Iic),
    integral_const_mul, hzero, mul_zero, integral_indicator measurableSet_Iic,
    integral_const_mul, HasCompactSupport.integral_Iic_deriv_eq hf hfc s]
  ring

/-- Compact-test integrability on the source cylinder extends globally by the
actual vanishing of both derivatives outside the test support. -/
private theorem HasLocalEnergy.integrable_weakIntegrand_global {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G)
    (hD : IsOpen D) (hbT : b < T) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ) (volume.prod volume) := by
  have hi := h.integrable_weakIntegrand hD hbT φ
  apply (integrableOn_iff_integrable_of_support_subset (s := PParabolic.spaceTimeCylinder D b T) ?_).mp
  · simpa only [IntegrableOn, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, PParabolic.spaceTimeCylinder] using hi
  · intro y hy
    by_contra hny
    exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V G φ
      (fun hm => hny (φ.property.2.2 hm)))

/-- A spatially constant downward jump is an actual local weak subsolution.
The negative time atom is proved from the literal joint compact-test formula. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.isLocalWeakSubsolution_downwardStep {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ} (hbT : b < T)
    (s upper lower : ℝ) (horder : lower ≤ upper) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T (PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s upper lower) (fun _ => 0) where
  toHasLocalEnergy := PParabolic.Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_downwardStep p D b T s upper lower
  inequality := by
    intro φ hφ
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p _ _ φ.property.2.2]
    have hi := (Wiener.LocalEnergy.Weak.HasLocalEnergy.integrable_weakIntegrand_global (h := (PParabolic.Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_downwardStep p D b T s upper lower)) hD hbT φ)
    rw [integral_prod _ hi]
    apply integral_nonpos
    intro x
    have heq : (fun t => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s upper lower) (fun _ => 0) φ (x,t)) =
        (fun t => -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s upper lower (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t)) := by
      funext t
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left, add_zero]
    change (∫ t, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s upper lower) (fun _ => 0) φ (x,t)) ≤ 0
    rw [heq, PParabolic.Equation.Internal.LocalEnergy.Weak.integral_downwardStep_time_derivative φ.property.1 φ.property.2.1]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr horder)) (hφ (x,s))

end Wiener.LocalEnergy.Weak
