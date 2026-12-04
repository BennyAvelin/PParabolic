/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.Necessity.ContinuousPenalization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology

/-- The original zero-data penalty sequence converges locally uniformly to the
canonical obstacle reduction in the prescribed ball continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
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
          (U z : EReal)) := by
  obtain ⟨hpE, paths, u, f, U, G, H, μ, ν, B, C, hs, _hu, _hcont,
    hsect, _hbounds, _hmon, _hf, hconv, _hU, hid, _hrest⟩ :=
      PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete hn p (Or.inr hp)
        R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds (fun h => (not_lt_of_gt hp h).elim)
  refine ⟨hpE, paths, u, U, hs, hsect, ?_, fun z hz => (hid z hz).2.2.2.2⟩
  intro K hK hKΩ
  apply (hconv K hK hKΩ).congr_right
  exact fun z hz => (hid z (hKΩ hz)).1
end Wiener.Necessity
