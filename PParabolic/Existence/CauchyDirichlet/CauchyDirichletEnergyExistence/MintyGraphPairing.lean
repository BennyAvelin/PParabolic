/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyStepPairing
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Cellwise time pairing for the source graph. -/
@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The source graph's dual time pairing is its finite cell sum. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_graph_step_pairing {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    {K : ℕ} (hK : 0 < K)
    (A : Fin K → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (v : Fin K → PParabolic.MixedGraph p hD) :
    (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK A t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * ∑ k, A k (v k) := by
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_step_pairing_integral (PParabolic.MixedGraph p hD)
    inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) a b hab K hK A v

end Wiener.Resolutivity.Dirichlet
end
