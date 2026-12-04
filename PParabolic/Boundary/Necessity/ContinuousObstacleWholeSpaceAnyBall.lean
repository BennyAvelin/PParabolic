/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceCoherentProofStep
import PParabolic.Capacity.Necessity.ContinuousObstacleCrossBallPenaltySequences
import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
import PParabolic.Boundary.Necessity.ContinuousObstacleCrossBallCompatibility
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem continuous_obstacle_whole_space_potential {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧

      ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) V ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b H,
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b H, V (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b H)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b H),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => V (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H \ tsupport ψ) V ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b H v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          V z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) (fun z => (V z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H, (V z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ) z = (V z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (V z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ Z : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Z (closure (PParabolic.euclideanBall L') ×ˢ Icc b H) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ z = (Z z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ) z = (Z z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (Z z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (Z z : EReal) ∧
            0 ≤ Z z ∧ Z z ≤ a ∧ ψ z ≤ Z z) ∧
          ∀ t ∈ Icc b H,
            (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t))) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn v V atTop K) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧
          (∀ j z, z ∈ Q → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 1 < PParabolic.spatialLength z.1 → v j z = 0) ∧
          ∀ j z, z ∉ tsupport ψ →
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
          closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞),
            C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
            ∀ L' : ℝ, L ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
              (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
                PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) := by
  exact PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_coherent_proof_step hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_any_stabilizing_balls_potential_agree {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R L₁ L₂ a b t₁ t₂ T : ℝ)
    (hR : 0 < R) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL₁ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L₁)
    (hL₂ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∀ t ∈ Ioo b T,
      (PParabolic.euclideanBall L₁).indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
        (PParabolic.Analysis.Comparison.continuationCylinder L₁ b) ψ (x,t)).toReal) =
      (PParabolic.euclideanBall L₂).indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
        (PParabolic.Analysis.Comparison.continuationCylinder L₂ b) ψ (x,t)).toReal) := by
  have hmax : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < max L₁ L₂ :=
    hL₁.trans_le (le_max_left _ _)
  obtain ⟨V₁,W₁,hV₁,hW₁,he₁⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_cross_ball_horizons_agree hn p R L₁
    (max L₁ L₂) a b t₁ t₂ T T hR hbt₁ ht₁t₂ ht₂T le_rfl hL₁ hmax
    (le_max_left _ _) ψ hψc hψb hψs
  obtain ⟨V₂,W₂,hV₂,hW₂,he₂⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_cross_ball_horizons_agree hn p R L₂
    (max L₁ L₂) a b t₁ t₂ T T hR hbt₁ ht₁t₂ ht₂T le_rfl hL₂ hmax
    (le_max_right _ _) ψ hψc hψb hψs
  intro t ht
  have h₁ : (PParabolic.euclideanBall L₁).indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
      (PParabolic.Analysis.Comparison.continuationCylinder L₁ b) ψ (x,t)).toReal) =
      (PParabolic.euclideanBall L₁).indicator (fun x => V₁ (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    dsimp only
    rw [hV₁ (x,t) ⟨hx,ht.1,ht.2.le⟩]
    simp
  have h₂ : (PParabolic.euclideanBall L₂).indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
      (PParabolic.Analysis.Comparison.continuationCylinder L₂ b) ψ (x,t)).toReal) =
      (PParabolic.euclideanBall L₂).indicator (fun x => V₂ (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    dsimp only
    rw [hV₂ (x,t) ⟨hx,ht.1,ht.2.le⟩]
    simp
  have hW : (PParabolic.euclideanBall (max L₁ L₂)).indicator (fun x => W₁ (x,t)) =
      (PParabolic.euclideanBall (max L₁ L₂)).indicator (fun x => W₂ (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    apply EReal.coe_injective
    exact (hW₁ (x,t) ⟨hx,ht.1,ht.2.le⟩).symm.trans (hW₂ (x,t) ⟨hx,ht.1,ht.2.le⟩)
  exact h₁.trans ((he₁ t ht).trans (hW.trans ((he₂ t ht).symm.trans h₂.symm)))
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal
private theorem continuous_obstacle_any_stabilizing_balls_penalties_agree {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R L₁ L₂ a b t₁ t₂ T : ℝ)
    (hR : 0 < R) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL₁ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L₁)
    (hL₂ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
    ∃ (P : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L₁ b) (Q : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L₂ b)
      (u v : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L₁)
        (PParabolic.Analysis.isBounded_euclideanBall L₁) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j S hS)) ∧
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L₂)
        (PParabolic.Analysis.isBounded_euclideanBall L₂) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (Q j S hS)) ∧
      (∀ j S (hS : b < S), ContinuousOn (u j) (closure (PParabolic.euclideanBall L₁) ×ˢ Icc b S) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L₁)]
          ((P j S hS).interior t : PParabolic.Space n → ℝ)) ∧
      (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L₂) ×ˢ Icc b S) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L₂)]
          ((Q j S hS).interior t : PParabolic.Space n → ℝ)) ∧
      ∀ j t, t ∈ Ioo b T →
        (PParabolic.euclideanBall L₁).indicator (fun x => u j (x,t)) =
          (PParabolic.euclideanBall L₂).indicator (fun x => v j (x,t)) := by
  have hmax : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < max L₁ L₂ := hL₁.trans_le (le_max_left _ _)
  have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  obtain ⟨hp₁,P,A,u,w,hP,hA,hu,hw,he₁⟩ := PParabolic.Capacity.Internal.Necessity.continuous_obstacle_two_ball_penalty_sequences_agree hn p R L₁
    (max L₁ L₂) a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL₁ (le_max_left _ _) ψ hψc hψb hψs
  obtain ⟨hp₂,Q,B,v,z,hQ,hB,hv,hz,he₂⟩ := PParabolic.Capacity.Internal.Necessity.continuous_obstacle_two_ball_penalty_sequences_agree hn p R L₂
    (max L₁ L₂) a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL₂ (le_max_right _ _) ψ hψc hψb hψs
  refine ⟨hp₁,P,Q,u,v,hP,hQ,hu,hv,?_⟩
  intro j t ht
  have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (max L₁ L₂)) b T ⊆
      closure (PParabolic.euclideanBall (max L₁ L₂)) ×ˢ Icc b T := by
    intro x hx
    exact ⟨subset_closure hx.1,hx.2.1.le,hx.2.2.le⟩
  have hs : EqOn (w j) (z j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (max L₁ L₂)) b T) := by
    apply PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p.val hp₁ (PParabolic.euclideanBall (max L₁ L₂))
      (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) b T a hbT ha ψ hψc hψb (j+1)
      (A j T hbT) (B j T hbT) (w j) (z j) (hA j T hbT) (hB j T hbT)
      ((hw j T hbT).1.mono hsub) ((hz j T hbT).1.mono hsub)
      (hw j T hbT).2 (hz j T hbT).2
  have he : (PParabolic.euclideanBall (max L₁ L₂)).indicator (fun x => w j (x,t)) =
      (PParabolic.euclideanBall (max L₁ L₂)).indicator (fun x => z j (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    exact hs ⟨hx,ht⟩
  exact (he₁ j t ht).trans (he.trans (he₂ j t ht).symm)
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_potential_any_ball {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧

      ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) V ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b H,
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b H, V (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b H)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b H),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => V (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H \ tsupport ψ) V ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b H v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          V z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) (fun z => (V z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H, (V z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ) z = (V z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (V z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ Z : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Z (closure (PParabolic.euclideanBall L') ×ˢ Icc b H) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ z = (Z z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ) z = (Z z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (Z z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (Z z : EReal) ∧
            0 ≤ Z z ∧ Z z ≤ a ∧ ψ z ≤ Z z) ∧
          ∀ t ∈ Icc b H,
            (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t))) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn v V atTop K) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧
          (∀ j z, z ∈ Q → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 1 < PParabolic.spatialLength z.1 → v j z = 0) ∧
          ∀ j z, z ∉ tsupport ψ →
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
          closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞),
            C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
            ∀ L' : ℝ, L ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
              (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
                PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∀ L' : ℝ,
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L' →
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ z, z.2 ∈ Ioo b T → U z = (PParabolic.euclideanBall L').indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal) z.1) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L').indicator (fun x => v j (x,z.2)) z.1)) := by
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv⟩ :=
    Wiener.Necessity.continuous_obstacle_whole_space_potential hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,?_⟩
  intro T ht₂ L' hL'
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  have hTH : T ≤ H := by dsimp [H]; linarith [le_max_left T t₂]
  have hbt : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property R a b ha hTH
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L := by dsimp [L]; linarith
  obtain ⟨hp0,P0,v0,hsol0,hcompat0,hrep0,hglobal⟩ := hpaths T
  obtain ⟨hp,P,Q,v,w,hP,hQ,hv,hw,heq⟩ :=
    Wiener.Necessity.continuous_obstacle_any_stabilizing_balls_penalties_agree hn p R L L' a b t₁ t₂ T
      hR hbt₁ ht₁t₂ ht₂ hL hL' ψ hψc hψb hψs
  have hpot := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_any_stabilizing_balls_potential_agree hn p R L L' a b t₁ t₂ T
    hR hbt₁ ht₁t₂ ht₂ hL hL' ψ hψc hψb hψs
  refine ⟨hp,Q,w,hQ,hw,?_,?_⟩
  · intro z hz
    have hzpin := (hpin T).2 z hz.2.le
    have hb : ¬ z.2 ≤ b := not_le_of_gt hz.1
    rw [if_neg hb] at hzpin
    exact hzpin.trans (congrFun (hpot z.2 hz) z.1)
  · intro j z hz
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T ⊆
        closure (PParabolic.euclideanBall L) ×ˢ Icc b T := by
      intro y hy
      exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have hs : EqOn (v0 j) (v j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
      apply PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p.val hp (PParabolic.euclideanBall L)
        (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) b T a hbt ha ψ hψc hψb (j+1)
        (P0 j T hbt) (P j T hbt) (v0 j) (v j) (hsol0 j T hbt) (hP j T hbt)
        ((hrep0 j T hbt).1.mono hsub) ((hv j T hbt).1.mono hsub)
        (hrep0 j T hbt).2 (hv j T hbt).2
    have hi : (PParabolic.euclideanBall L).indicator (fun x => v0 j (x,z.2)) =
        (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) := by
      apply Set.indicator_congr
      intro x hx
      exact hs ⟨hx,hz⟩
    exact (hglobal j z hz).trans ((congrFun hi z.1).trans (congrFun (heq j z.2 hz) z.1))
end Wiener.Necessity
