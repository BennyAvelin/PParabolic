/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyUniform
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Time integrability of the actual source shifted operator. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyTimeIntegrableGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- For each graph vector the source shifted operator is time integrable. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_integrable {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.MixedGraph p hD) :
    let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨M, _hM, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_uniform hn p hD hDb F ‖v‖ (norm_nonneg v)
  let _ : SecondCountableTopology (PParabolic.FunctionSpaces.Evolution.Time a b) := inferInstance
  let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b)
      (StrongDual ℝ (PParabolic.MixedGraph p hD)) := ⟨Or.inl inferInstance⟩
  have hm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12ShiftedOperator_in_t hn p hD hDb F v).aestronglyMeasurable
  have he : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v‖ ≤ M :=
    Filter.Eventually.of_forall (fun t => hbound t v le_rfl)
  exact (MemLp.of_bound hm M he : MemLp _ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).integrable le_rfl

end Wiener.Resolutivity.Dirichlet
end
