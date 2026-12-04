/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation

public import PParabolic.Existence.Reaction.IntervalPreservation
public import PParabolic.Analysis.LipschitzBoundary
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HomogeneousBoundsProvider
end Wiener.Evolution.HomogeneousBoundsProvider


public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener.Evolution.HomogeneousBoundsProvider

/-- Bounds for every L² time slice of a homogeneous energy solution. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.HomogeneousBoundsProvider.homogeneous_evolution_bounds
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T : ℝ) (hbt : b < T) (a : ℝ) (u0 : PParabolic.FunctionSpaces.ValueLp D)
    (hu0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0
      (fun _ _ _ => 0) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a := by
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Filter.Eventually.of_forall fun _ => continuous_const⟩,
      Filter.Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero, le_refl], antitone_const⟩⟩
  exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant hp hbt hg hu hu0
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)

end Wiener.Evolution.HomogeneousBoundsProvider

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener

/-- Assuming `hu0` gives `0 ≤ u₀ ≤ a` almost everywhere and `hu` is the
homogeneous evolution solution, every closed-time slice obeys the same bounds. -/
theorem _root_.PParabolic.Existence.Internal.homogeneous_evolution_bounds
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T : ℝ) (hbt : b < T) (a : ℝ) (u0 : PParabolic.FunctionSpaces.ValueLp D)
    (hu0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0
      (fun _ _ _ => 0) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a := by
  exact PParabolic.Existence.Internal.Evolution.HomogeneousBoundsProvider.homogeneous_evolution_bounds n hn p hp D hDopen hDbounded hDboundary b T hbt a u0 hu0 u hu

end Wiener
