/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasLocalEnergy
end Wiener.LocalEnergy.Weak.HasLocalEnergy
namespace Wiener.LocalEnergy.Weak.IsLocalWeakSolution
end Wiener.LocalEnergy.Weak.IsLocalWeakSolution
namespace Wiener.LocalEnergy.Weak.IsLocalWeakSubsolution
end Wiener.LocalEnergy.Weak.IsLocalWeakSubsolution


/-! Addition of arbitrary constants in the original local energy class.
The time correction vanishes by compact support of the actual test, and
constants require Lp membership only on finite interior cylinders. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak

private theorem integral_add_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem weakGradient_add_const {n : ℕ} {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (h : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) (k : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x + k) g := by
  intro i φ hφ hc hs
  have hdcont : Continuous (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi : Integrable (fun x => k * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (volume.restrict D) :=
    ((hdcont.integrable_of_hasCompactSupport (μ := volume)
      (hc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i))).mono_measure Measure.restrict_le_self).const_mul k
  have hzero : (∫ x in D, k * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
    simpa only [zero_mul, integral_zero, neg_zero] using PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D k i φ hφ hc hs
  simp_rw [add_mul]
  rw [integral_add_zero _ _ hdi hzero]
  exact h i φ hφ hc hs

/-- A constant times the actual time derivative of a compact joint test
has zero integral on its physical cylinder. -/
private theorem integral_const_mul_testTimeDerivative_eq_zero {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (k : ℝ) :
    (∫ y, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  have heq : (∫ y in PParabolic.spaceTimeCylinder D b T, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y
      ∂volume.prod volume) = ∫ y : PParabolic.Space n × ℝ, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂volume.prod volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hd := fderiv_of_notMem_tsupport ℝ
      (fun hm => hy (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  change (∫ y in PParabolic.spaceTimeCylinder D b T, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂volume.prod volume) = 0
  rw [heq]
  simpa only [Measure.restrict_univ] using
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
      (φ.property.1.of_le (by simp)) φ.property.2.1 univ k

/-- Raw local energy membership is invariant under addition of a constant,
including on spatial domains of infinite volume. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T (fun y => V y + k) G where
  value_aestronglyMeasurable := h.value_aestronglyMeasurable.add aestronglyMeasurable_const
  gradient_aestronglyMeasurable := h.gradient_aestronglyMeasurable
  localEnergy := by
    intro U hU hc hUD a c hba hac hcT
    have he := h.localEnergy U hU hc hUD a c hba hac hcT
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
      (hc.isBounded.subset subset_closure).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict U).prod (volume.restrict (Ioo a c))))
    refine ⟨he.value_memLp.add (memLp_const k), he.gradient_memLp, ?_⟩
    filter_upwards [he.weakGradient] with t ht
    exact Wiener.LocalEnergy.Weak.weakGradient_add_const ht k

/-- The full distributional integral is unchanged by a constant shift.
The statement also respects the Bochner convention for a nonintegrable
original integrand: the added correction is integrable with integral zero. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (k : ℝ) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => V y + k) G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  have hi : Integrable (fun y => (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
      (φ.property.1.of_le (by simp)) φ.property.2.1 D).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).const_mul (-k)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => V y + k) G φ =
      fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y + (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y := by
    funext y
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [heq]
  exact Wiener.LocalEnergy.Weak.integral_add_zero _ _ hi (Wiener.LocalEnergy.Weak.integral_const_mul_testTimeDerivative_eq_zero φ (-k))

/-- Constant shifts preserve the original distributional subsolution class. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G) (k : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T (fun y => V y + k) G where
  toHasLocalEnergy := h.toHasLocalEnergy.add_const k
  inequality := by
    intro φ hφ
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const]
    exact h.inequality φ hφ

/-- Constant shifts preserve the original distributional solution class. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G) (k : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T (fun y => V y + k) G where
  toHasLocalEnergy := h.toHasLocalEnergy.add_const k
  equation := by
    intro φ
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const]
    exact h.equation φ

end Wiener.LocalEnergy.Weak
