/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.FluxPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener


/-! Exact conjugate energy of the original Euclidean p-flux for every p > 1.
These identities apply on any measure space, including the original product cylinder. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace Wiener

/-- Literal conjugate algebra; the factor p-1 is positive throughout the source range. -/
theorem _root_.PParabolic.Equation.Internal.sub_one_mul_conjugate (p : PParabolic.Exponent) : (p.val - 1) * p.conjugate = p.val := by
  change (p.val - 1) * (p.val / (p.val - 1)) = p.val
  exact mul_div_cancel₀ _ (sub_pos.mpr p.one_lt).ne'

/-- Exact Euclidean flux energy, also at zero and for 1 < p < 2. -/
theorem _root_.PParabolic.Equation.Internal.norm_pFlux_rpow_conjugate {n : ℕ} (p : PParabolic.Exponent) (z : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p z‖ ^ p.conjugate = ‖z‖ ^ p.val := by
  rw [PParabolic.Equation.Internal.norm_pFlux, ← Real.rpow_mul (norm_nonneg _), PParabolic.Equation.Internal.sub_one_mul_conjugate]

/-- No product/Bochner correspondence is needed for the literal flux energy identity. -/
private theorem integral_norm_pFlux_rpow_conjugate {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} (p : PParabolic.Exponent) (G : α → PParabolic.HilbertVec n) :
    (∫ z, ‖PParabolic.Equation.pFlux p (G z)‖ ^ p.conjugate ∂μ) = ∫ z, ‖G z‖ ^ p.val ∂μ := by
  simp_rw [PParabolic.Equation.Internal.norm_pFlux_rpow_conjugate]

/-- An actual p-energy bound bounds the same field's actual Lp seminorm. -/
theorem _root_.PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent) {G : α → E}
    (hG : MemLp G p.q μ) {B : ℝ} (hB : (∫ z, ‖G z‖ ^ p.val ∂μ) ≤ B) :
    eLpNorm G p.q μ ≤ ENNReal.ofReal (B ^ p.val⁻¹) := by
  have hq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  rw [hG.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top, PParabolic.Exponent.q_toReal]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _) hB (inv_nonneg.mpr p.pos.le))

end Wiener
