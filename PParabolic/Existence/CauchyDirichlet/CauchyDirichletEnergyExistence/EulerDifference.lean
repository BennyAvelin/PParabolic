/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerKnots
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source Euler equations in difference form. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
private theorem balance_sub {G : Type*} [AddCommGroup G] (A B C E : G)
    (h : A + B = C + E) : (A - C) + B = E := by
  apply add_left_cancel (a := C)
  calc
    C + ((A - C) + B) = A + B := by abel
    _ = C + E := h

/-- For each source partition, one sequence of knots satisfies all Euler equations. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_difference_family {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (hN : 0 < N) :
    ∃ u : ℕ → PParabolic.MixedGraph p hD, u 0 = 0 ∧
      ∀ (k : ℕ) (hk : k < N),
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN (⟨k, hk⟩ : Fin N).castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN (⟨k, hk⟩ : Fin N).succ)
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (k + 1) - u k)) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u (k + 1)) ∂μ =
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t ∂μ := by
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_knot_family hn p hD hDb hab F N hN
  let u := Classical.choose H
  have hu := Classical.choose_spec H
  refine ⟨u, hu.1, ?_⟩
  intro k hk
  have hs := hu.2 k hk
  simp only [map_sub, smul_sub]
  exact Wiener.Resolutivity.Dirichlet.balance_sub _ _ _ _ hs

end Wiener.Resolutivity.Dirichlet
end
