/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.GradientVariation
public import PParabolic.Equation.Resolutivity.Data.FluxDerivativeDomination
namespace Wiener
end Wiener


/-! The exact directional derivative of the whole-space gradient energy. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener

/-- The normalized whole-space gradient energy has the source directional
derivative. All energy and flux-pairing integrals are finite. -/
theorem _root_.PParabolic.Equation.Internal.lp_gradient_energy_directional_derivative
    {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (a b : Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))) :
    (∀ s : ℝ, Integrable (fun x : PParabolic.Space n => ‖a x + s • b x‖ ^ p.val) volume) ∧
    Integrable (fun x : PParabolic.Space n =>
      inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x)) volume ∧
    HasDerivAt
      (fun s : ℝ =>
        ∫ x : PParabolic.Space n, ‖a x + s • b x‖ ^ p.val / p.val ∂volume)
      (∫ x : PParabolic.Space n, inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x) ∂volume) 0 := by
  have ha := Lp.memLp a
  have hb := Lp.memLp b
  have hdom := PParabolic.Equation.Internal.gradient_energy_derivative_and_quotient_domination p ha hb
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (ha.add (hb.const_smul s))
  · have hmeas : AEStronglyMeasurable
        (fun x : PParabolic.Space n => inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x)) volume :=
      ((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable ha.aestronglyMeasurable).inner hb.aestronglyMeasurable
    apply hdom.2.2.mono' hmeas
    filter_upwards [] with x
    have hnorm : ‖inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x)‖ ≤
        (‖a x‖ + ‖b x‖) ^ (p.val - 1) * ‖b x‖ := by
      calc
        _ ≤ ‖PParabolic.Equation.pFlux p (a x)‖ * ‖b x‖ := norm_inner_le_norm _ _
        _ = ‖a x‖ ^ (p.val - 1) * ‖b x‖ := by rw [PParabolic.Equation.Internal.norm_pFlux]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
            (sub_pos.mpr p.one_lt).le) (norm_nonneg _)
    exact hnorm
  · have hd := PParabolic.Equation.Internal.hasDerivAt_integral_gradient_energy p ha hb
    simpa only [PParabolic.Equation.pFlux] using hd

end Wiener
