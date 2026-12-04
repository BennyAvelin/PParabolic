/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation

public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Existence.CauchyDirichlet.Uniqueness
public import PParabolic.Analysis.LipschitzBoundary
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HorizonCompatibilityProvider
end Wiener.Evolution.HorizonCompatibilityProvider


public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener.Evolution.HorizonCompatibilityProvider

/-- Finite-horizon restriction compatibility for the original evolution solution class. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T1 T2 : ℝ) (hbt : b < T1) (hT : T1 ≤ T2) (M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T2 → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T2 M g)
    (u0 : PParabolic.FunctionSpaces.ValueLp D) (u1 : PParabolic.FunctionSpaces.Evolution.HPath D b T1) (u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T2)
    (hu1 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0
      (fun x t s => g x ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 hT⟩ s) u1)
    (hu2 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp
      (lt_of_lt_of_le hbt hT) u0 g u2) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T1,
      u1 t = u2 ⟨t.val, t.property.1, le_trans t.property.2 hT⟩ := by
  have hrestricted := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.restrictHorizon hbt hT hu2
  have hreaction := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.restrictHorizon (hg := hg) hDbounded hT)
  have heq := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbt hreaction hu1 hrestricted
  intro t
  exact congrArg (fun u : PParabolic.FunctionSpaces.Evolution.HPath D b T1 => u t) heq

end Wiener.Evolution.HorizonCompatibilityProvider

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener

/-- Assuming `hg` is a bounded nonincreasing reaction and `hu1`, `hu2` solve
the corresponding problems on nested time horizons, their restrictions agree. -/
theorem _root_.PParabolic.Existence.Internal.reaction_evolution_horizon_compatible
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T1 T2 : ℝ) (hbt : b < T1) (hT : T1 ≤ T2) (M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T2 → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T2 M g)
    (u0 : PParabolic.FunctionSpaces.ValueLp D) (u1 : PParabolic.FunctionSpaces.Evolution.HPath D b T1) (u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T2)
    (hu1 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hbt u0
      (fun x t s => g x ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 hT⟩ s) u1)
    (hu2 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp
      (lt_of_lt_of_le hbt hT) u0 g u2) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T1,
      u1 t = u2 ⟨t.val, t.property.1, le_trans t.property.2 hT⟩ := by
  exact PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible n hn p hp D hDopen hDbounded hDboundary b T1 T2 hbt hT M g hg u0 u1 u2 hu1 hu2

end Wiener
