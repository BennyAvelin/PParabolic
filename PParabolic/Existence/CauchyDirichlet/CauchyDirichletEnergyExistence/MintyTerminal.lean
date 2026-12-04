/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyTerminalPairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source terminal inequality, retaining the same knot sequence. -/
@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_euler_terminal_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ u : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD,
      (∀ N : ℕ, u N 0 = 0 ∧ ∀ k : Fin (N + 1),
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.succ - u N k.castSucc)) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
          (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u N k.succ)) k =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k) ∧
      (∀ N : ℕ,
        (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N)
          (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
            (fun s => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F s (u N k.succ)) k) t)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N)
            (fun k => u N k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N (Fin.last (N + 1)))‖ ^ 2 +
        (∑ k : Fin (N + 1), (1 / 2 : ℝ) *
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.succ) -
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.castSucc)‖ ^ 2) =
        ∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.zero_lt_succ N)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) t)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N)
            (fun k => u N k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b ) ∧
      ∀ N : ℕ,
        (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N)
          (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
            (fun s => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F s (u N k.succ)) k) t)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N)
            (fun k => u N k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
        (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.zero_lt_succ N)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) t)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N)
            (fun k => u N k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N (Fin.last (N + 1)))‖ ^ 2 / 2 := by
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_euler_terminal_pairing hn p hD hDb hab F
  let u := Classical.choose H
  have hu := Classical.choose_spec H
  refine ⟨u, hu.1, hu.2, ?_⟩
  intro N
  have hj : 0 ≤ ∑ k : Fin (N + 1), (1 / 2 : ℝ) *
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.succ) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.castSucc)‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro k _
    positivity
  have hs := hu.2 N
  linarith only [hj, hs]

end Wiener.Resolutivity.Dirichlet
end
