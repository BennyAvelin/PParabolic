/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.AveragedEuler
public import PParabolic.Existence.Rothe.Variational.EulerEstimates
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Uniform energy and genuine V-star derivative estimates for shifted Euler
steps. All constants precede the shift, previous datum and forcing. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Replacement

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Literal forcing as a member of V-star. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.stepLoad (Q : V →L[ℝ] H) (f : H) : StrongDual ℝ V :=
  (innerSL ℝ f).comp Q

@[simp] theorem _root_.PParabolic.Existence.Internal.Replacement.stepLoad_apply (Q : V →L[ℝ] H) (f : H) (v : V) :
    PParabolic.Existence.Internal.Replacement.stepLoad Q f v = inner ℝ f (Q v) := rfl

/-- The affine interpolant derivative on a cell, as an actual V-star element. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.stepTimeDerivative (Q : V →L[ℝ] H)
    (h : ℝ) (q : H) (z : V) : StrongDual ℝ V :=
  h⁻¹ • PParabolic.Existence.Internal.Replacement.stepLoad Q (Q z - q)

@[simp] theorem _root_.PParabolic.Existence.Internal.Replacement.stepTimeDerivative_apply (Q : V →L[ℝ] H)
    (h : ℝ) (q : H) (z v : V) :
    PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z v = h⁻¹ * inner ℝ (Q z - q) (Q v) := rfl

/-- Scaled Young for the produced coercivity coefficient. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_shifted_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M r : ℝ, 0 ≤ M → 0 ≤ r →
      M * r ≤ (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * r ^ p.val + C * M ^ p.conjugate := by
  have hc := PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.exists_scaled_young_constant p (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p)⁻¹
    (inv_nonneg.mpr hc.le)
  refine ⟨PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * C, mul_nonneg hc.le hC, fun M r hM hr => ?_⟩
  have hy := mul_le_mul_of_nonneg_left (hY M r hM hr) hc.le
  have hl : PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * (M * (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p)⁻¹ * r) = M * r := by
    field_simp
  rw [hl] at hy
  linarith only [hy]

/-- The source one-cell uniform energy estimate, with a V-star forcing norm and
no shift norm. Previous datum remains arbitrary in H. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_averagedEuler_energy_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (_hp : 2 < p.val)
      (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
      (h : ℝ), 0 < h → ∀ (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V),
      (∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
        PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v)) →
      (1 / 2 : ℝ) * ‖Q z‖ ^ 2 + (1 / 2 : ℝ) * ‖Q z - q‖ ^ 2 +
        (h * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * ‖z‖ ^ p.val ≤
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * h * ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ ^ p.conjugate := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.Replacement.exists_shifted_young_constant p
  refine ⟨C, hC, fun _hp G Q h hh q f a z heq => ?_⟩
  have he := PParabolic.Existence.Internal.Replacement.averagedEuler_energy_identity p G Q hh q f a z heq
  have hc := PParabolic.Existence.Internal.Replacement.lpShiftedFlux_coercive p _hp a (G z)
  rw [G.norm_map] at hc
  have hw : -inner ℝ f (Q z) ≤ ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ * ‖z‖ :=
    (neg_le_abs _).trans ((PParabolic.Existence.Internal.Replacement.stepLoad Q f).le_opNorm z)
  have hy := hY ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ ‖z‖ (norm_nonneg _) (norm_nonneg _)
  have hw' := mul_le_mul_of_nonneg_left (hw.trans hy) hh.le
  have hc' := mul_le_mul_of_nonneg_left hc hh.le
  linarith only [he, hw', hc']

/-- The equation identifies the cell derivative on every V test. -/
private theorem stepTimeDerivative_eq (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V)
    (heq : ∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v)) :
    PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z =
      -(PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z)).comp G.toContinuousLinearMap - PParabolic.Existence.Internal.Replacement.stepLoad Q f := by
  ext v
  change h⁻¹ * inner ℝ (Q z - q) (Q v) =
    -PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) - inner ℝ f (Q v)
  linarith only [heq v]

/-- A genuine operator-norm derivative bound, on the full V-star carrier. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.norm_stepTimeDerivative_le (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V)
    (heq : ∀ v : V, h⁻¹ * inner ℝ (Q z - q) (Q v) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v) = -inner ℝ f (Q v)) :
    ‖PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h q z‖ ≤
      ‖a + G z‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1) + ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ := by
  rw [Wiener.Replacement.stepTimeDerivative_eq p G Q h q f a z heq]
  calc
    _ ≤ ‖-(PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z)).comp G.toContinuousLinearMap‖ + ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ :=
      norm_sub_le _ _
    _ = ‖(PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z)).comp G.toContinuousLinearMap‖ + ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ := by
      rw [norm_neg]
    _ ≤ (‖a + G z‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1)) + ‖PParabolic.Existence.Internal.Replacement.stepLoad Q f‖ := by
      refine add_le_add ?_ le_rfl
      apply ((PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z)).comp G.toContinuousLinearMap).opNorm_le_bound
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      intro v
      change |PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (G z) (G v)| ≤ _
      simpa only [G.norm_map] using PParabolic.Existence.Internal.Replacement.abs_lpShiftedFlux_apply_le p a (G z) (G v)

end Wiener.Replacement
