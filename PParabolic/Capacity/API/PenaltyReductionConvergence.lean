/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.Necessity.RemovalPenaltyConvergence

/-! Capacity and superparabolicity statements with named exponent guards. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Continuous obstacle penalties converge locally uniformly to the canonical reduction. -/
theorem PParabolic.tendsto_penalty_reduction :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a),
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (paths j T hT)) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j z => u j z) U atTop K) ∧
      (∀ z ∈ Ω,
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z =
          (U z : EReal)) :=
  @PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction

