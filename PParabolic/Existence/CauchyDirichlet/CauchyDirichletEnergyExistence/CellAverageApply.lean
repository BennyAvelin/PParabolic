/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Evaluation of a time-cell average of a dual-valued function. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Evaluation commutes with the source cell average. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cell_average_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hB : Integrable B (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (k : Fin K) (v : V) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK B k v =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * ∫ t, B t v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, smul_apply, smul_eq_mul]
  have hi : Integrable B (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)) := hB.integrableOn
  rw [ContinuousLinearMap.integral_apply hi v]
/-- A dual equation of cell means gives its scalar form at every fixed test. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cell_equation_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (A : StrongDual ℝ V) (B Q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hB : Integrable B (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hQ : Integrable Q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (k : Fin K) (h : A + PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK B k = PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK Q k)
    (v : V) : A v + (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ *
        (∫ t, B t v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)) =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ *
        (∫ t, Q t v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)) := by
  have ht := congrArg (fun L : StrongDual ℝ V => L v) h
  simp only [add_apply] at ht
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cell_average_apply hab hK B hB k v,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cell_average_apply hab hK Q hQ k v] at ht
  exact ht
end Wiener.Resolutivity.Dirichlet
end
