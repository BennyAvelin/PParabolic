/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.ClippedExistence
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

theorem _root_.PParabolic.Obstacle.Internal.Evolution.continuous_obstacle_clipped_evolution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (N a : ℝ) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hcontinuous : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ y.1 y.2))
    (hψ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y.1 y.2 ∧ ψ y.1 y.2 ≤ a) :
    let hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
      have hcmp : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hp
    
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T (N*a)
      (fun x t s => N * max (ψ x t - max s 0) 0) ∧
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
      0 ≤ N * max (ψ y.1 y.2 - max s 0) 0 ∧
      N * max (ψ y.1 y.2 - max s 0) 0 ≤ N*a ∧
      (N * max (ψ y.1 y.2 - max s 0) 0)*s ≤ N*a^2) ∧
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hpH hbt 0
        (fun x t s => N * max (ψ x t - max s 0) 0) u ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hpH hbt 0
          (fun x t s => N * max (ψ x t - max s 0) 0) v → v = u) := by
  exact PParabolic.Obstacle.Internal.Evolution.exists_unique_clipped_penalty n hn p hp D ho hb hboundary b T hbt N a hN ha ψ hcontinuous.measurable.nullMeasurable hψ

end Wiener.Evolution
