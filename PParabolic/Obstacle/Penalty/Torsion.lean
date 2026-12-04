/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The original obstacle data yield a solution bounded by the singular torsion
profile. -/
module
public import PParabolic.Obstacle.Penalty.Existence
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_penalty_solution_with_singular_torsion
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 < a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hLψ : ∃ Kψ : NNReal, ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hbt : b < T) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      (∀ x : PParabolic.Space n, PParabolic.Equation.pFlux p (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N) x) =
        (-((N : ℝ) * a / (n : ℝ))) • PParabolic.HilbertVec.ofVec x) ∧
      (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ PParabolic.euclideanBall R →
        (∫ x in PParabolic.euclideanBall R,
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N) x))
            (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = (N : ℝ) * a * ∫ x in PParabolic.euclideanBall R, φ x) ∧
      (∃ K : NNReal, LipschitzOnWith K (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
        (closure (PParabolic.euclideanBall R))) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall (n := n) R), PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N x = 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u t x ∧ u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N x) ∧
      (∃ Kψ : NNReal, ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) := by
  obtain ⟨hp, _, u, hu, _⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon
    n hn p hpc R hR b c hbc a ha.le ψ hψ hcψ hsψ hψbounds N hN T hbt
  obtain ⟨hflux, hweak, hLip, hzero, hbound⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.singular_torsion_barrier
    n hn p hp2 hp R a hR ha N hN b T hbt ψ hψ hψbounds u hu
  exact ⟨hp, u, hu, hflux, hweak, hLip, hzero, hbound, hLψ⟩

end Wiener.Evolution.Penalty
