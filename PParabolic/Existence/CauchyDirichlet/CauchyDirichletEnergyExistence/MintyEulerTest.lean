/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyPivot
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source Euler equation tested by its own new knot. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The source graph duality turns an Euler step into the Hilbert test identity. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_test_at_knot {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (k : Fin K)
    (heq : let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) +
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ *
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ)) +
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k (u k.succ) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k (u k.succ) := by
  have h := congrArg (fun L : StrongDual ℝ (PParabolic.MixedGraph p hD) => L (u k.succ)) heq
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  have hp := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_pivot_difference p hD hDb (u k.succ) (u k.castSucc)
  have hp' := congrArg (fun x : ℝ => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * x) hp
  linarith only [h, hp']

end Wiener.Resolutivity.Dirichlet
end
