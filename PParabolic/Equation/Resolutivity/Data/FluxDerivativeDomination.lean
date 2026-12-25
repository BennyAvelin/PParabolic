/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.GradientQuotient
namespace Wiener
end Wiener


/-! Pointwise normalized power derivative and its integrable quotient bound. -/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener

private theorem gradient_energy_dominator_integrable
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F V : α → PParabolic.HilbertVec n}
    (hF : MemLp F p.q μ) (hV : MemLp V p.q μ) :
    Integrable (fun x => (‖F x‖ + ‖V x‖) ^ (p.val - 1) * ‖V x‖) μ := by
  have hr : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hp := (hF.norm.add hV.norm).norm_rpow_div (q := ENNReal.ofReal (p.val - 1)) (Or.inl (ENNReal.ofReal_pos.mpr p.pos).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hp
  have he : p.q / ENNReal.ofReal (p.val - 1) = ENNReal.ofReal p.conjugate :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [he] at hp
  have hc : Real.HolderConjugate p.val p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  have : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hc.ennrealOfReal
  have hint := hp.integrable_mul hV.norm
  simpa only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using! hint

private theorem gradient_energy_derivative_bound {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) {t : ℝ} (ht : |t| ≤ 1) :
    ‖inner ℝ (PParabolic.Equation.pFlux p (a + t • b)) b‖ ≤
      (‖a‖ + ‖b‖) ^ (p.val - 1) * ‖b‖ := by
  have hn : ‖a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
    calc
      _ ≤ ‖a‖ + ‖t • b‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add_right
          ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (one_mul _)) _
  calc
    _ ≤ ‖PParabolic.Equation.pFlux p (a + t • b)‖ * ‖b‖ := norm_inner_le_norm _ _
    _ = ‖a + t • b‖ ^ (p.val - 1) * ‖b‖ := by rw [PParabolic.Equation.Internal.norm_pFlux]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hn (sub_pos.mpr p.one_lt).le) (norm_nonneg _)

/-- The derivative, the bound for both signs of the difference quotient, and
its Hölder-integrable dominating function, including at zero vectors. -/
theorem _root_.PParabolic.Equation.Internal.gradient_energy_derivative_and_quotient_domination
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F V : α → PParabolic.HilbertVec n}
    (hF : MemLp F p.q μ) (hV : MemLp V p.q μ) :
    (∀ x : α, HasDerivAt (fun s : ℝ => ‖F x + s • V x‖ ^ p.val / p.val)
      (inner ℝ (PParabolic.Equation.pFlux p (F x)) (V x)) 0) ∧
    (∀ x : α, ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      |((‖F x + t • V x‖ ^ p.val / p.val) - (‖F x‖ ^ p.val / p.val)) / t| ≤
        (‖F x‖ + ‖V x‖) ^ (p.val - 1) * ‖V x‖) ∧
    Integrable (fun x => (‖F x‖ + ‖V x‖) ^ (p.val - 1) * ‖V x‖) μ := by
  refine ⟨?_, ?_, Wiener.gradient_energy_dominator_integrable p hF hV⟩
  · intro x
    simpa only [zero_smul, add_zero] using PParabolic.Equation.Internal.hasDerivAt_gradient_energy p (F x) (V x) 0
  · intro x t ht0 ht1
    have hincrement := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => ‖F x + s • V x‖ ^ p.val / p.val)
      (f' := fun s : ℝ => inner ℝ (PParabolic.Equation.pFlux p (F x + s • V x)) (V x))
      (s := Set.Icc (-1 : ℝ) 1)
      (fun s _ => (PParabolic.Equation.Internal.hasDerivAt_gradient_energy p (F x) (V x) s).hasDerivWithinAt)
      (fun s hs => Wiener.gradient_energy_derivative_bound p (F x) (V x) (abs_le.mpr hs))
      (convex_Icc (-1 : ℝ) 1) (x := (0 : ℝ)) (y := t)
      (by norm_num) (abs_le.mp ht1)
    rw [abs_div, div_le_iff₀ ht0]
    simpa only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hincrement

end Wiener
