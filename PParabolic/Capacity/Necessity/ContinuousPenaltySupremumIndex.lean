/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenaltySupremumSource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal NNReal

/-- Assuming the obstacle satisfies the continuity, support, and `[0,a]` bounds
(`hψ`, `hcψ`, `hsψ`, `hψbounds`) and the spatial Lipschitz condition `hKψ`
when `p < 2`, there are compatible finite-horizon penalty solutions and
continuous weak supersolution representatives whose supremum has a common
compact-boundary minorant index. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuous_penalty_original_sequence_common_index_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) (paths j T hT)) ∧
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
        (∀ j, PParabolic.IsWeakSupersolution p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j)) ∧
        (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
          0 ≤ u j z ∧ u j z ≤ a) ∧
        (∀ (z : PParabolic.Space n × ℝ), z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
          Monotone (fun j => u j z)) ∧
        (∀ j T (hT : b < T),
          ContinuousOn (u j) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
        ∃ U : PParabolic.Space n × ℝ → EReal,
          U = (fun z => ⨆ j : ℕ, (u j z : EReal)) ∧
          LowerSemicontinuousOn U (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
            (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
          PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) U ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b →
            ∀ q : PParabolic.Space n × ℝ → ℝ, ContinuousOn q K →
            (∀ z ∈ K, (q z : EReal) ≤ U z) →
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z ∈ K, q z - ε < u N z) := by
  obtain ⟨hpE, paths, hsol, u, hcont, hweak, hbounds, hmono, hrep,
      U, hU, hlsc, hrange, hsuper⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_supremum_from_original_sequence_source
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  refine ⟨hpE, paths, hsol, u, hcont, hweak, hbounds, hmono, hrep,
      U, hU, hlsc, hrange, hsuper, ?_⟩
  intro K hK hKΩ q hq hbd ε hε
  apply PParabolic.Obstacle.Internal.Necessity.continuous_penalty_compact_boundary_minorant_source K hK q u hq
    (fun j => (hcont j).mono hKΩ) (fun z hz => hmono z (hKΩ hz))
  · intro z hz
    simpa only [hU] using hbd z hz
  · exact hε

/-- Assuming the obstacle satisfies the continuity, support, and `[0,a]` bounds
(`hψ`, `hcψ`, `hsψ`, `hψbounds`) and the spatial Lipschitz condition `hKψ`
when `p < 2`, the compatible finite-horizon penalty solutions and continuous
weak supersolution representatives have a supremum with the compact-boundary
approximation property. -/
private theorem continuous_penalty_original_step_five_with_index_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) (paths j T hT)) ∧
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
        (∀ j, PParabolic.IsWeakSupersolution p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j)) ∧
        (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
          0 ≤ u j z ∧ u j z ≤ a) ∧
        (∀ (z : PParabolic.Space n × ℝ), z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
          Monotone (fun j => u j z)) ∧
        (∀ j T (hT : b < T),
          ContinuousOn (u j) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
        ∃ U : PParabolic.Space n × ℝ → EReal,
          U = (fun z => ⨆ j : ℕ, (u j z : EReal)) ∧
          LowerSemicontinuousOn U (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
            (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
          PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) U ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b →
            ∀ q : PParabolic.Space n × ℝ → ℝ, ContinuousOn q K →
            (∀ z ∈ K, (q z : EReal) ≤ U z) →
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z ∈ K, q z - ε < u N z) := by
  exact PParabolic.Capacity.Internal.Necessity.continuous_penalty_original_sequence_common_index_source
    hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ

end Wiener.Necessity
end
