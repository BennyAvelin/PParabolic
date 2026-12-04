/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSequence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Finite source Euler knot sequences for the step and affine profiles. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- One source Euler family over the finite knot types of every partition. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_finite_sequence {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ u : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD,
      ∀ N : ℕ, u N 0 = 0 ∧ ∀ k : Fin (N + 1),
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1)
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N k.succ - u N k.castSucc)) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u N k.succ) ∂μ =
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t ∂μ := by
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_difference_sequence hn p hD hDb hab F
  let U := Classical.choose H
  have hU := Classical.choose_spec H
  refine ⟨fun N k => U N k.val, ?_⟩
  intro N
  refine ⟨(hU N).1, ?_⟩
  intro k
  have hstep := (hU N).2 k.val k.isLt
  exact hstep

end Wiener.Resolutivity.Dirichlet
end
