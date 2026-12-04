/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerDifference
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! A common sequence of source Euler partitions. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_difference_sequence {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    :
    ∃ u : ℕ → ℕ → PParabolic.MixedGraph p hD, ∀ N, u N 0 = 0 ∧
      ∀ (k : ℕ) (hk : k < N + 1),
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1)
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) (⟨k, hk⟩ : Fin (N + 1)).castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) (⟨k, hk⟩ : Fin (N + 1)).succ)
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u N (k + 1) - u N k)) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u N (k + 1)) ∂μ =
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t ∂μ := by
  have H := fun N : ℕ => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_difference_family hn p hD hDb hab F
    (N + 1) (Nat.zero_lt_succ N)
  refine ⟨fun N => Classical.choose (H N), ?_⟩
  intro N
  exact Classical.choose_spec (H N)

end Wiener.Resolutivity.Dirichlet
end
