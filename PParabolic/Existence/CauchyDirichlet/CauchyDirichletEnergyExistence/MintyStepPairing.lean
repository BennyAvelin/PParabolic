/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import Mathlib.Tactic
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Pairing two time-cell step profiles. -/
@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The dual pairing of two step profiles is their cellwise sum. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_step_pairing_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (A : Fin K → StrongDual ℝ V) (v : Fin K → V) :
    (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK A t)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * ∑ k, A k (v k) := by
  have hf : (fun t => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK A t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK v t)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK (fun k => A k (v k)) := by
    funext t
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  rw [hf, PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile]
  rfl

end Wiener.Resolutivity.Dirichlet
end
