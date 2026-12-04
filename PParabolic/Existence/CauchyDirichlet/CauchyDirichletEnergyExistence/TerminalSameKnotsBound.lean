/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TerminalSameKnots
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyProfileEq
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The terminal bound on the same source knot family. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Assuming the discrete Euler identity `heq`, nonnegative increments yield the terminal energy bound for the same knot sequence. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_terminal_same_knots_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    (∫ t, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N) (fun t =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => u k.succ) t))) t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => u k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
    (∫ t, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => u k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (Fin.last (N + 1)))‖ ^ 2 / 2 := by
  have hs := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_terminal_same_knots hn p hD hDb hab F N u hu0 heq
  dsimp only at hs
  have hj : 0 ≤ ∑ k : Fin (N + 1), (1 / 2 : ℝ) *
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro k _
    positivity
  have hb : (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N)
      (fun k => @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k) t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => u k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
    (∫ t, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => u k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (Fin.last (N + 1)))‖ ^ 2 / 2 := by
      unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile
      linarith only [hs, hj]
  have hp := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_euler_flux_profile_eq hn p hD hDb hab F N (fun k => u k.succ)
  rw [hp]
  exact hb
end Wiener.Resolutivity.Dirichlet
end
