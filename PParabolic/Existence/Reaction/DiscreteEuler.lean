/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Actual finite Euler construction and its energy identity on a uniform partition. -/
module

public import PParabolic.Existence.Reaction.FiniteEuler
public import PParabolic.Existence.Rothe.Variational.EulerEnergy
public import PParabolic.FunctionSpaces.TimeDependent.UniformPartition
public import PParabolic.Equation.Evolution.CellReaction
import Mathlib.Algebra.BigOperators.Fin
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsBoundedNonincreasingReaction
end Wiener.Evolution.IsBoundedNonincreasingReaction
namespace Wiener.IsFiniteDirichletEulerChain
end Wiener.IsFiniteDirichletEulerChain


@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- Restrict a finite Euler chain to any prefix without changing any state or reaction. -/
theorem _root_.PParabolic.Existence.Internal.IsFiniteDirichletEulerChain.prefix {K L : ℕ} {h : ℝ} {q : PParabolic.FunctionSpaces.ValueLp D}
    {f : Fin K → PParabolic.Space n → ℝ → ℝ} {u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D}
    (hu : PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q f u) (hLK : L ≤ K) :
    PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q
      (fun k : Fin L => f (k.castLE hLK))
      (fun k : Fin (L + 1) => u (k.castLE (Nat.add_le_add_right hLK 1))) := by
  exact ⟨hu.1, fun k => hu.2 (k.castLE hLK)⟩

/-- An actual finite chain has V witnesses satisfying the exact finite energy
identity. In particular its initial state requires only L2 membership. -/
private theorem IsFiniteDirichletEulerChain.exists_energy_identity {K : ℕ} {h : ℝ}
    (hh : 0 < h) {q : PParabolic.FunctionSpaces.ValueLp D} {f : Fin K → PParabolic.Space n → ℝ → ℝ}
    {u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D}
    (hu : PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q f u) :
    ∃ w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
        PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h (u k.castSucc) (f k) (w k)) ∧
      (1 / 2 : ℝ) * ‖u (Fin.last K)‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) +
        h * (∑ k : Fin K, ‖w k‖ ^ p.val) =
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + h * (∑ k : Fin K,
          ∫ x, f k x (u k.succ x) * u k.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  classical
  let w (k : Fin K) := (hu.step_existsUnique hn ho hb p hp k).exists.choose
  have hw (k : Fin K) : u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h (u k.castSucc) (f k) (w k) :=
    (hu.step_existsUnique hn ho hb p hp k).exists.choose_spec
  refine ⟨w, hw, ?_⟩
  have hs (k : Fin K) := PParabolic.Existence.Internal.dirichlet_euler_energy_step hn ho hb p hp h hh
    (u k.castSucc) (f k) (w k) (hw k).2
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun k _ => hs k)
  simp only [← (hw _).1] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have ht : (∑ k : Fin K, ‖u k.succ‖ ^ 2) -
      (∑ k : Fin K, ‖u k.castSucc‖ ^ 2) = ‖u (Fin.last K)‖ ^ 2 - ‖q‖ ^ 2 := by
    have hs' := Fin.sum_univ_succ (fun k => ‖u k‖ ^ 2)
    have hl := Fin.sum_univ_castSucc (fun k => ‖u k‖ ^ 2)
    rw [hu.1] at hs'
    linarith only [hs', hl]
  linarith only [hsum, ht]

namespace Evolution

/-- The original reaction averaged over each actual uniform partition cell. -/
def _root_.PParabolic.Existence.Internal.Evolution.uniformCellReaction {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (k : Fin K) : PParabolic.Space n → ℝ → ℝ :=
  PParabolic.Equation.Internal.Evolution.cellReaction (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) g

/-- The normalization of every uniform cell is exactly the common step length. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.uniformCellReaction_eq {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (k : Fin K) (x : PParabolic.Space n) (z : ℝ) :
    PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g k x z =
      (∫ τ, g x τ z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
  simp only [PParabolic.Existence.Internal.Evolution.uniformCellReaction, PParabolic.Equation.Internal.Evolution.cellReaction, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]

/-- The original space-time hypotheses produce every spatial Euler input. -/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (k : Fin K) :
    PParabolic.Equation.IsBoundedNonincreasingReaction D M (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g k) :=
  (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.cellReaction (hg := hg) _ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k))

/-- Unique finite Euler evolution driven by the actual averages of the original
reaction. There is no separate time-cell validity assumption. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_unique_uniform_euler_chain (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ} (hbt : b < T) (q : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (K : ℕ) (hK : 0 < K) :
    ∃! u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D,
      PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) q
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g) u :=
  PParabolic.Existence.Internal.exists_unique_finite_dirichlet_euler_chain hn ho hb p hp hDboundary
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK) q M K _
    (fun k => (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction (hg := hg) hbt hK k))

/-- The constructed original-reaction Euler chain and its literal finite energy
identity, with arbitrary initial L2 data and the original cell reaction. -/
private theorem exists_uniform_euler_chain_with_energy (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ} (hbt : b < T) (q : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (K : ℕ) (hK : 0 < K) :
    ∃ (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) q
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g) u ∧
      (∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
        PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
          (u k.castSucc) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g k) (w k)) ∧
      (1 / 2 : ℝ) * ‖u (Fin.last K)‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K, ‖w k‖ ^ p.val) =
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K,
          ∫ x, PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g k x (u k.succ x) * u k.succ x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨u, hu, _⟩ := PParabolic.Existence.Internal.Evolution.exists_unique_uniform_euler_chain hn ho hb p hp
    hDboundary hbt q M g hg K hK
  obtain ⟨w, hw, he⟩ := (Wiener.IsFiniteDirichletEulerChain.exists_energy_identity (hu := hu) hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK))
  exact ⟨u, w, hu, hw, he⟩

end Evolution
end Wiener
end
