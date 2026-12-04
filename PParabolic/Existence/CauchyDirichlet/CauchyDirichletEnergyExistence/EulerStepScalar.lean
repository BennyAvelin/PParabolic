/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.CellAverageApply
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyIntegrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ForcingIntegrable
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The literal source Euler equation as a scalar time-cell equation. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Testing a dual Euler step gives the identical scalar cell equation. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_step_scalar {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (w : Fin (N + 2) → PParabolic.MixedGraph p hD) (k : Fin (N + 1))
    (heq : (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc)) +
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ)) k =
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k)
    (v : PParabolic.MixedGraph p hD) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ * PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc)) v +
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ * (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ) v
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) =
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ * (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) := by
  let : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD
  let : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD
  have hB := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_integrable hn p hD hDb F (w k.succ)
  have hQ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_forcing_integrable_minty hn p hD hDb F
  have ht := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cell_equation_apply hab (Nat.zero_lt_succ N)
    ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc)))
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) hB hQ k heq v
  simpa only [smul_apply, smul_eq_mul] using ht
end Wiener.Resolutivity.Dirichlet
end
