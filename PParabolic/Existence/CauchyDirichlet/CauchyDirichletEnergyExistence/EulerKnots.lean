/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerOne
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source Euler knots, chosen successively for each finite partition. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

private theorem successive_finite_choices {V : Type*} (N : ℕ) (initial : V)
    (R : Fin N → V → V → Prop) (hR : ∀ k v, ∃ w, R k v w) :
    ∃ u : ℕ → V, u 0 = initial ∧
      ∀ (k : ℕ) (hk : k < N), R ⟨k, hk⟩ (u k) (u (k + 1)) := by
  let next : ℕ → V → V := fun k v =>
    if hk : k < N then Classical.choose (hR ⟨k, hk⟩ v) else v
  let u : ℕ → V := fun k => Nat.rec initial (fun i v => next i v) k
  refine ⟨u, rfl, ?_⟩
  intro k hk
  change R ⟨k, hk⟩ (u k) (next k (u k))
  simp only [next, dif_pos hk]
  exact Classical.choose_spec (hR ⟨k, hk⟩ (u k))

/-- For each source partition, one sequence of knots satisfies all Euler equations. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_knot_family {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (hN : 0 < N) :
    ∃ u : ℕ → PParabolic.MixedGraph p hD, u 0 = 0 ∧
      ∀ (k : ℕ) (hk : k < N),
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN (⟨k, hk⟩ : Fin N).castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN (⟨k, hk⟩ : Fin N).succ)
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (k + 1))) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u (k + 1)) ∂μ =
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k)) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t ∂μ := by
  let R : Fin N → PParabolic.MixedGraph p hD → PParabolic.MixedGraph p hD → Prop :=
    fun k prev next =>
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD next) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t next ∂μ =
      (tau⁻¹ : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD prev) +
        (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t ∂μ
  have hR : ∀ k v, ∃ w, R k v w := by
    intro k v
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_euler_step hn p hD hDb hab F N hN k v
  exact Wiener.Resolutivity.Dirichlet.successive_finite_choices N 0 R hR

end Wiener.Resolutivity.Dirichlet
end
