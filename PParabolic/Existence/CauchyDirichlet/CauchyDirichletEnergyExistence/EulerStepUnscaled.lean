/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerStepScalar
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source Euler step in the unscaled form used for weak limits. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The dual knot equation implies the actual unscaled weak-limit Euler equation. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_step_unscaled {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ) v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ) := by
  have hs := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_step_scalar hn p hD hDb hab F N w k heq v
  have hz : (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.zero_lt_succ N)))
  have hm : (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
      (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc)) v +
        (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (w k.succ) v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) -
        (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ))) = 0 := by
    linarith only [hs]
  have hh := (mul_eq_zero.mp hm).resolve_left hz
  have ha := (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc)) v
  rw [ha] at hh
  linarith only [hh]
end Wiener.Resolutivity.Dirichlet
end
