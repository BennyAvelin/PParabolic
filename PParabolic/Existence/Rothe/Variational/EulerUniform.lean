/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Finite Euler estimates with general bounded Lp-conjugate forcing. -/
module

public import PParabolic.Existence.Rothe.Variational.EulerEstimates
public import PParabolic.Existence.Rothe.Variational.EulerDual
public import PParabolic.Existence.Reaction.DiscreteEuler
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener

/-- A measurable bounded force is a scalar-constant Euler reaction. -/
private theorem isBoundedNonincreasingReaction_const_scalar {n : ℕ} {D : Set (PParabolic.Space n)}
    {M : ℝ} {F : PParabolic.Space n → ℝ} (hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.spatialMeasure D))
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |F x| ≤ M) :
    PParabolic.Equation.IsBoundedNonincreasingReaction D M (fun x _ => F x) := by
  refine ⟨⟨fun _ => hF.aemeasurable.nullMeasurable, Filter.Eventually.of_forall
    (fun _ => continuous_const)⟩, ?_⟩
  exact hbound.mono fun _ hx => ⟨fun _ => hx, fun _ _ _ => le_rfl⟩

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)

/-- The complete finite Euler energy lemma for general bounded Lp-conjugate
forces. Both constants precede the mesh, number of steps and all data. -/
private theorem exists_finite_euler_energy_constants :
    ∃ C₁ C : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h : ℝ), 0 < h → ∀ (K : ℕ) (M : ℝ), 0 ≤ M →
      ∀ (q : PParabolic.FunctionSpaces.ValueLp D) (u : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (F : ℕ → PParabolic.Space n → ℝ),
      (∀ k < K, MemLp (F k) (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.spatialMeasure D)) →
      (∀ k < K, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |F k x| ≤ M) →
      (∀ k < K, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp) -
          (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp))) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, F k x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) →
      ((1 / 2 : ℝ) * ‖(if K = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (K - 1))) hp))‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range K,
          ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp) - (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp))‖ ^ 2) +
        h * (∑ k ∈ Finset.range K, ‖u k‖ ^ p.val) =
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + h * (∑ k ∈ Finset.range K,
          ∫ x, F k x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
      ((1 / 2 : ℝ) * ‖(if K = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (K - 1))) hp))‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range K,
          ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp) - (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp))‖ ^ 2) +
        (h / 2) * (∑ k ∈ Finset.range K, ‖u k‖ ^ p.val) ≤
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * (K : ℝ) * h * M ^ p.conjugate) ∧
      (∀ k < K, ∃! d : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        (∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          d v = h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u k)) hp) -
            (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp))) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
        ‖d‖ ≤ ‖u k‖ ^ (p.val - 1) + C₁ * M) := by
  obtain ⟨C₁, hC₁, hD⟩ := PParabolic.Existence.Internal.exists_euler_time_difference_dual_constant hn ho hb p
  obtain ⟨C, hC, hE⟩ := PParabolic.Existence.Internal.exists_dirichlet_euler_prefix_estimate_constant_of_nonneg hn ho hb p
  refine ⟨C₁, C, hC₁, hC, ?_⟩
  intro hp h hh K M hM q u F hF hbound heq
  let f (k : ℕ) (x : PParabolic.Space n) (_ : ℝ) := F k x
  have hf (k : ℕ) (hk : k < K) : PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k) :=
    isBoundedNonincreasingReaction_const_scalar (hF k hk).aestronglyMeasurable (hbound k hk)
  have he (k : ℕ) (hk : k < K) : PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h
      (if k = 0 then q else (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u (k - 1))) hp)) (f k) (u k) := heq k hk
  refine ⟨PParabolic.Existence.Internal.dirichlet_euler_energy_telescope hn ho hb p hp h hh q u f K he,
    hE hp h hh K M hM q u f hf he, ?_⟩
  intro k hk
  exact hD hp h M hM _ (f k) (u k) (hf k hk) (he k hk)

namespace Evolution

/-- Actual uniform Euler evolutions for the original reaction satisfy the
uniform energy inequality and exact dual time-difference bounds. The constants
are chosen before the time interval, mesh, reaction and initial L2 data. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_uniform_euler_estimate_constants :
    ∃ C₁ C : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (_hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
      (q : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ),
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g → ∀ (K : ℕ) (hK : 0 < K),
      ∃ (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) q
          (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g) u ∧
        (∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) ∧
          PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
            (u k.castSucc) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g k) (w k)) ∧
        ((1 / 2 : ℝ) * ‖u (Fin.last K)‖ ^ 2 +
          (1 / 2 : ℝ) * (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) +
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 2) * (∑ k : Fin K, ‖w k‖ ^ p.val) ≤
          (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * (T - b) * |M| ^ p.conjugate) ∧
        (∀ k : Fin K, ∃! d : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
          (∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            d v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * inner ℝ (u k.succ - u k.castSucc)
              ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
          ‖d‖ ≤ ‖w k‖ ^ (p.val - 1) + C₁ * |M|) := by
  obtain ⟨C₁, hC₁, hD⟩ := PParabolic.Existence.Internal.exists_euler_time_difference_dual_constant_real hn ho hb p
  obtain ⟨C, hC, hE⟩ := PParabolic.Existence.Internal.exists_finite_dirichlet_euler_estimate_constant hn ho hb p
  refine ⟨C₁, C, hC₁, hC, ?_⟩
  intro hp hDboundary b T hbt q M g hg K hK
  let f := PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hK g
  have hf (k : Fin K) : PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k) :=
    (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction (hg := hg) hbt hK k)
  obtain ⟨u, hu, _⟩ := PParabolic.Existence.Internal.Evolution.exists_unique_uniform_euler_chain hn ho hb p hp hDboundary
    hbt q M g hg K hK
  obtain ⟨w, hw, he⟩ := hE hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)
    K M q f u hf hu
  have hm : C * (K : ℝ) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K = C * (T - b) := by
    rw [mul_assoc, mul_comm (K : ℝ), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count hK]
  rw [hm] at he
  refine ⟨u, w, hu, hw, he, ?_⟩
  intro k
  have hd := hD hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) M (u k.castSucc) (f k) (w k) (hf k) (hw k).2
  simpa only [← (hw k).1] using hd

end Evolution
end Wiener
end
