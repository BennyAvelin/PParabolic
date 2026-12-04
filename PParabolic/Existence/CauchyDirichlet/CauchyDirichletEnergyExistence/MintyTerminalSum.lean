/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyEulerTest
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyKnotSum
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Terminal test of the actual Euler chain. -/
@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- Testing the actual source steps by their knots gives the exact terminal sum. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_terminal_sum {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (hu0 : u 0 = 0)
    (heq : ∀ k : Fin K, let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) +
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K) * (∑ k : Fin K,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k (u k.succ)) +
      (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (Fin.last K))‖ ^ 2 +
      (∑ k : Fin K, (1 / 2 : ℝ) *
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)‖ ^ 2) =
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K) * (∑ k : Fin K,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k (u k.succ)) := by
  let v := fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u j)
  let B : Fin K → ℝ := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k (u k.succ)
  let q : Fin K → ℝ := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k (u k.succ)
  have hv0 : v 0 = 0 := by simp only [v, hu0, map_zero]
  have hs : ∀ k : Fin K, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ *
      inner ℝ (v k.succ - v k.castSucc) (v k.succ) + B k = q k := by
    intro k
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_test_at_knot hn p hD hDb hab F hK u k (heq k)
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_knot_sum_terminal (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK) v hv0 B q hs

end Wiener.Resolutivity.Dirichlet
end
