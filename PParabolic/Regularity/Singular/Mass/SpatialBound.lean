/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Cutoffs
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Spatial cutoff work under a local annular height bound. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular

/-- The classical gradient vanishes outside the function's topological support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_gradient_mem_tsupport {n : ℕ} {φ : PParabolic.Space n → ℝ} {x : PParabolic.Space n}
    (hne : PParabolic.FunctionSpaces.smoothSpatialGradient φ x ≠ 0) : x ∈ tsupport φ := by
  by_contra hout
  apply hne
  apply PiLp.ext
  intro i
  change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
    (fun hm => hout (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) hm))

/-- Assuming the local bound (`hlocal`), the gradient bound (`hgrad`), and
integrability (`hi`), the spatial cutoff work is bounded by the corresponding
physical volume. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_spatial_work_le
    {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (X : α → PParabolic.Space n) (U : α → ℝ) {η : PParabolic.Space n → ℝ}
    {A : Set (PParabolic.Space n)} (hsη : tsupport η ⊆ A)
    {S B : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hlocal : ∀ᵐ y ∂μ, X y ∈ A → |U y| ≤ S)
    (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ B)
    (hi : Integrable (fun y => |U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η (X y)‖^p.val) μ) :
    (∫ y, |U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η (X y)‖^p.val ∂μ) ≤
      S^p.val*B^p.val*μ.real univ := by
  have hpoint : ∀ᵐ y ∂μ,
      |U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η (X y)‖^p.val ≤ S^p.val*B^p.val := by
    filter_upwards [hlocal] with y hy
    by_cases hz : PParabolic.FunctionSpaces.smoothSpatialGradient η (X y) = 0
    · rw [hz,norm_zero,Real.zero_rpow p.pos.ne',mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hS _) (Real.rpow_nonneg hB _)
    · exact mul_le_mul
        (Real.rpow_le_rpow (abs_nonneg _) (hy (hsη (PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_gradient_mem_tsupport hz))) p.pos.le)
        (Real.rpow_le_rpow (norm_nonneg _) (hgrad _) p.pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hS _)
  calc
    _ ≤ ∫ _y, S^p.val*B^p.val ∂μ := integral_mono_ae hi (integrable_const _) hpoint
    _ = _ := by rw [integral_const,smul_eq_mul]; ring

end Wiener.LocalEnergy.Singular
