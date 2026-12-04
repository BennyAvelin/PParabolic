/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyTerminalSum
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyGraphPairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The terminal estimate for any actual source Euler knot family. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The terminal identity and its bound hold for the supplied source knots. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_terminal_same_knots {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (u : Fin (N + 2) → PParabolic.MixedGraph p hD) (hu0 : u 0 = 0)
    (heq : ∀ k : Fin (N + 1),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) +
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k =
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k) :
    let beta := fun k : Fin (N + 1) => @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
      (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD)
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (N + 1) (Nat.zero_lt_succ N)
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k
    let q := @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)
    let w := fun k : Fin (N + 1) => u k.succ
    (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) beta t)
       (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
       (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (Fin.last (N + 1)))‖ ^ 2 +
       (∑ k : Fin (N + 1), (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) -
         PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)‖ ^ 2) =
       ∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) q t)
         (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  have hs := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_terminal_sum hn p hD hDb hab F (Nat.zero_lt_succ N) u hu0 heq
  have hb := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_graph_step_pairing p hD hab (Nat.zero_lt_succ N)
    (fun k => @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N)
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k) (fun k => u k.succ)
  have hq := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_graph_step_pairing p hD hab (Nat.zero_lt_succ N)
    (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) (fun k => u k.succ)
  have hc := congrArg (fun x : ℝ => x +
    (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (Fin.last (N + 1)))‖ ^ 2 +
    (∑ k : Fin (N + 1), (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)‖ ^ 2)) hb
  exact hc.trans (hs.trans hq.symm)
end Wiener.Resolutivity.Dirichlet
end
