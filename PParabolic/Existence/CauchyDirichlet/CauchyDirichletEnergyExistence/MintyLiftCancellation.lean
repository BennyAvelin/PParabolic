/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Equation.Operator.Euler.FluxCalculus
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Cancellation of the actual lift's background flux. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Substituting the actual source definitions cancels the shared background flux. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_lift_pointwise_cancel {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (u v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t u v - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + u.val.fst.val.snd x))
        (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t
  have hu := Lp.memLp u.val.fst.val.snd
  have hv := Lp.memLp v.val.fst.val.snd
  have h0 := PParabolic.Equation.Internal.integrable_pFlux_inner p hg hv
  have h1 := PParabolic.Equation.Internal.integrable_pFlux_inner p (hg.add hu) hv
  have h1' : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + u.val.fst.val.snd x))
      (v.val.fst.val.snd x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [Pi.add_apply] using h1
  have hdiff : (∫ x, inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + u.val.fst.val.snd x) -
        PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x)) (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + u.val.fst.val.snd x))
        (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
        (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_sub h1' h0]
    apply integral_congr_ae
    filter_upwards with x
    exact inner_sub_left _ _ _
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator_apply, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing_apply_actual, hdiff]
  ring
/-- The identical source cancellation holds after time integration. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_lift_integral_cancel {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) :
    (∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t) (v t) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t (v t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    ∫ t, ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + (u t).val.fst.val.snd x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * (v t).val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  apply integral_congr_ae
  filter_upwards with t
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_lift_pointwise_cancel hn p hD hDb F t (u t) (v t)
end Wiener.Resolutivity.Dirichlet
end
