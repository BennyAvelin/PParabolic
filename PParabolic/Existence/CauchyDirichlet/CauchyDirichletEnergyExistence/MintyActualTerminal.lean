/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerFiniteSequence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyTerminalSum
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The terminal sum for one fixed source Euler sequence. -/
@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The actual Euler sequence satisfies its knot equations and tested terminal sum. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_euler_terminal_sums {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
      ∀ N : ℕ,
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1)) * (∑ k : Fin (N + 1),
          PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
            (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u N k.succ)) k (u N k.succ)) +
        (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N (Fin.last (N + 1)))‖ ^ 2 +
        (∑ k : Fin (N + 1), (1 / 2 : ℝ) *
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.succ) -
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.castSucc)‖ ^ 2) =
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1)) * (∑ k : Fin (N + 1),
          PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
            (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k (u N k.succ)) := by
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_finite_sequence hn p hD hDb hab F
  let u := Classical.choose H
  have hu := Classical.choose_spec H
  have heq : ∀ N : ℕ, u N 0 = 0 ∧ ∀ k : Fin (N + 1),
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.succ - u N k.castSucc)) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
          (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u N k.succ)) k =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ N)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k := hu
  refine ⟨u, heq, ?_⟩
  intro N
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_terminal_sum hn p hD hDb hab F (Nat.zero_lt_succ N)
    (u N) (heq N).1 (heq N).2

end Wiener.Resolutivity.Dirichlet
end
