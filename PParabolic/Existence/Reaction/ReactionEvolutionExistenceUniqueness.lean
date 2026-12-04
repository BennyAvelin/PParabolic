/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.Rothe.Variational.EulerMintyExistence
public import PParabolic.Existence.Reaction.ClippedEvolutionBounds
public import PParabolic.Existence.CauchyDirichlet.Uniqueness
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.FullE5Provider
end Wiener.Evolution.FullE5Provider


public section
open MeasureTheory
open scoped ENNReal Topology
namespace Wiener.Evolution.FullE5Provider

/-- Assuming the source exponent condition (`hp`), Lipschitz boundary (`hDboundary`),
positive time interval (`hbt`), and bounded nonincreasing reaction (`hg`), each
initial value has a unique evolution solution with an energy identity and the
stated conditional clipped bounds. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T : ℝ) (hbt : b < T) (M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u0 : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0 g u ∧
      (∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hDopen hDbounded)
         (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hDopen hDbounded)
         (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
         (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hDopen hDbounded hp g u z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p hDopen hDbounded u z U G ∧
        PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U G ∧
        (∀ (x0 : PParabolic.Space n) (R a N : ℝ) (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
          0 < R → D = {x | PParabolic.spatialLength (x - x0) < R} → u0 = 0 →
          NullMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ y.1 y.2)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y.1 y.2 ∧ ψ y.1 y.2 ≤ a) →
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
            g y.1 y.2 s = N * max (ψ y.1 y.2 - max s 0) 0) →
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
            0 ≤ U y ∧ U y ≤ a ∧
            g y.1 y.2 (U y) = N * max (ψ y.1 y.2 - U y) 0) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a))) ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0 g v → v = u) := by
  obtain ⟨u, z, d, U, G, hsol, hwitness, hrep, _hU, _hG, henergy⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_minty_evolution hn hDopen hDbounded p hp hDboundary b T hbt u0 M g hg
  refine ⟨u, hsol, ⟨z, d, U, G, hwitness, hrep, henergy, ?_⟩, ?_⟩
  · intro _x0 _R a N ψ _hR _hD hu0 _hψmeas hψ hclip
    exact hsol.clipped_bounds hp hbt hg hu0 hrep hψ hclip
  · intro v hv
    exact hv.eq hp hbt hg hsol

end Wiener.Evolution.FullE5Provider

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener

/-- Assuming `hg` is a bounded nonincreasing reaction, there is a unique
evolution solution with an energy identity and the stated conditional clipped
reaction bounds. -/
theorem _root_.PParabolic.existsUnique_reaction_solution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsEnergyExponent n p)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T : ℝ) (hbt : b < T) (M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u0 : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0 g u ∧
      (∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hDopen hDbounded)
         (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hDopen hDbounded)
         (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
         (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hDopen hDbounded hp g u z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p hDopen hDbounded u z U G ∧
        PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U G ∧
        (∀ (x0 : PParabolic.Space n) (R a N : ℝ) (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
          0 < R → D = {x | PParabolic.spatialLength (x - x0) < R} → u0 = 0 →
          NullMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ y.1 y.2)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y.1 y.2 ∧ ψ y.1 y.2 ≤ a) →
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
            g y.1 y.2 s = N * max (ψ y.1 y.2 - max s 0) 0) →
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
            0 ≤ U y ∧ U y ≤ a ∧
            g y.1 y.2 (U y) = N * max (ψ y.1 y.2 - U y) 0) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a))) ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0 g v → v = u) := by
  exact PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp D hDopen hDbounded hDboundary b T hbt M g hg u0

end Wiener
