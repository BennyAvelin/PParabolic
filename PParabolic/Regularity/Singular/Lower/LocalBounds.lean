/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Local cutoff integral bounds in the singular annular energy argument. -/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- A local height on the nonzero cutoff controls the initial weighted L2 energy. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.cutoff_square_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (V η : α → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hη : ∀ᵐ x ∂μ, 0 ≤ η x ∧ η x ≤ 1)
    (hV : ∀ᵐ x ∂μ, η x ≠ 0 → |V x| ≤ S) :
    (∫ x, (V x)^2 * (η x)^p.val ∂μ) ≤ S^2 * μ.real Set.univ := by
  apply (le_abs_self _).trans
  change ‖∫ x, (V x)^2 * (η x)^p.val ∂μ‖ ≤ _
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hη,hV] with x hx hheight
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1 _))]
  by_cases hηx : η x = 0
  · rw [hηx,Real.zero_rpow p.pos.ne',mul_zero]
    exact sq_nonneg _
  have hv2 : (V x)^2 ≤ S^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hS).mpr (hheight hηx)
  exact (mul_le_mul_of_nonneg_right hv2 (Real.rpow_nonneg hx.1 _)).trans
    (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one hx.1 hx.2 p.pos.le))

/-- The spatial cutoff error only needs the height where its gradient is nonzero. -/
private theorem cutoff_error_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (V : α → ℝ) (G : α → PParabolic.HilbertVec n) (S K : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hG : ∀ᵐ x ∂μ, ‖G x‖ ≤ K)
    (hV : ∀ᵐ x ∂μ, G x ≠ 0 → |V x| ≤ S) :
    (∫ x, |V x|^p.val * ‖G x‖^p.val ∂μ) ≤
      (S^p.val*K^p.val) * μ.real Set.univ := by
  apply (le_abs_self _).trans
  change ‖∫ x, |V x|^p.val * ‖G x‖^p.val ∂μ‖ ≤ _
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hG,hV] with x hx hheight
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
  by_cases hGx : G x = 0
  · rw [hGx,norm_zero,Real.zero_rpow p.pos.ne',mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hS _) (Real.rpow_nonneg hK _)
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hheight hGx) p.pos.le)
    (Real.rpow_le_rpow (norm_nonneg _) hx p.pos.le)
    (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hS _)

end Wiener.LocalEnergy.Singular.Lower
