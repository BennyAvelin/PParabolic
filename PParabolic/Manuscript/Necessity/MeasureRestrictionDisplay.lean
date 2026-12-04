/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PenaltySourceRestrictionNarrativeUse
public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak Wiener.Capacity Wiener.Comparison
open scoped Topology ENNReal NNReal

theorem necessity_measure_restriction_display {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψQ : ContinuousOn ψ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c))
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψboundsQ : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hfinite : p.val < 2 → ∃ (I : Finset ℕ) (hI : I.Nonempty)
      (ψi : ℕ → PParabolic.Space n × ℝ → ℝ), ψ = I.sup' hI ψi ∧
        ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i)) :
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j T hT).interior t) ∧
      ∀ (D : PParabolic.CapacityDatum n), D.height = a →
        closure (PParabolic.euclideanBall (n := n) D.radius) ⊆ PParabolic.euclideanBall R →
        b < D.bottom → ∀ j,
          (∫ y in D.compactSet, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
            (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding D).toReal := by
  exact PParabolic.Boundary.Internal.Necessity.necessity_penalty_source_restriction_narrative_use hn p hpStanding R b c a hR hbc ha ψ
    hψQ hcψ hsψ hψboundsQ hfinite
end Wiener.Necessity
