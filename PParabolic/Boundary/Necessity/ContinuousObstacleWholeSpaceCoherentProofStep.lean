/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Capacity.Necessity.RemovalPenaltyConvergence
import PParabolic.Boundary.Necessity.ContinuousObstacleUniformLocalEnergy
import PParabolic.Boundary.Necessity.ContinuousObstacleCrossBallCompatibility
public import PParabolic.Boundary.Necessity.ContinuousObstacleGlobalGluing
public import PParabolic.Capacity.WholeSpace.WholeSpacePotentialUse
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem continuous_obstacle_global_E9_transfer_private {n : ℕ} (hn : 2 ≤ n)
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
      ∀ T : ℝ,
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
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t)) := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  obtain ⟨V,hcont,hweak,hbounds,hbottom,hlat,htrace,hcontact,hoff,hweakmin,
    hsuper,hmin,hred,hcontred,hlarger⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source hn p R b t₁ t₂ H a
      hR hbt₁ ht₁t₂ ht₂H ψ hψc hψb hψs
  have heq : ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z := by
    intro z hz
    have hzH : z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H := ⟨hz.1,hz.2.1,hz.2.2.trans hTH.le⟩
    have he := (hpin T).2 z hz.2.2
    change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at he
    rw [he]
    simp only [not_le.mpr hz.2.1, if_false, Set.indicator_of_mem hz.1]
    rw [(hcontred z hzH).1]
    simp
  exact ⟨V,heq,hcont,hweak,hbounds,hbottom,hlat,htrace,hcontact,hoff,hweakmin,
    hsuper,hmin,hred,hcontred,hlarger⟩

private theorem continuous_obstacle_global_penalty_transfer_private {n : ℕ} (hn : 2 ≤ n)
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
      ∀ T : ℝ,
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
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0 := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 2 < L := by dsimp [L]; linarith
  obtain ⟨hpE,P,_P',v,_v',V,_V',hP,_hP',hv,_hv',hV,_hV',hconv,_hconv',
    _hg,_hg',hred,_hred',hsp,_hsp',_hveq,_hVeq⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R L L a b t₁ t₂ H
      hR hbt₁ ht₁t₂ ht₂H hL le_rfl ψ hψc hψb hψs
  have heq : ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z := by
    intro z hz
    have hzH : z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H := ⟨hz.1,hz.2.1,hz.2.2.trans hTH.le⟩
    have he := (hpin T).2 z hz.2.2
    change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at he
    rw [he]
    simp only [not_le.mpr hz.2.1, if_false, Set.indicator_of_mem hz.1]
    rw [(hred z hzH).1]
    simp
  refine ⟨hpE,P,v,V,hP,hv,hV,hconv,hred,heq,hsp,?_⟩
  intro j z hz
  have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
  simp [hψ0]

private theorem continuous_obstacle_global_E9_penalty_composition {n : ℕ} (hn : 2 ≤ n)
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
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) := by
  obtain ⟨U,hzero,hpin,hE9⟩ := continuous_obstacle_global_E9_transfer_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  obtain ⟨V,_hzeroV,hpinV,hpen⟩ := continuous_obstacle_global_penalty_transfer_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have heq : U = V := by
    funext z
    exact ((hpin z.2).2 z le_rfl).trans (((hpinV z.2).2 z le_rfl).symm)
  subst V
  exact ⟨U,hzero,hpin,hE9,hpen⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem continuous_obstacle_uniform_local_energy_private {n : ℕ} (hn : 2 ≤ n)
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
      ∀ T : ℝ,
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
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  obtain ⟨V,_hcont,hweak,_hbound,_hbottom,_hlat,_htrace,_hcontact,_hoff,_hmin,
    _hsuper,_hpoint,_hred,hcontred,hlarger⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source hn p R b t₁ t₂ H a
      hR hbt₁ ht₁t₂ ht₂H ψ hψc hψb hψs
  intro D hD s t hst hcompact hsub
  have hsubH : closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H := by
    intro z hz
    have hz' := hsub hz
    exact ⟨hz'.1,hz'.2.1,hz'.2.2.trans hTH⟩
  obtain ⟨G,hG,_hineq⟩ := hweak.2
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V G := hG.2 D hD s t hst hcompact hsubH
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t = volume.restrict (PParabolic.spaceTimeCylinder D s t) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hAE : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, z ∈ PParabolic.spaceTimeCylinder D s t := by
    rw [hμ]
    exact ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet
  have hVU : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t] U := by
    filter_upwards [hAE] with z hz
    have hzT := hsub (subset_closure hz)
    have hzH : z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H := ⟨hzT.1,hzT.2.1,hzT.2.2.le.trans hTH.le⟩
    have he := (hpin T).2 z hzT.2.2.le
    change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at he
    have hx : z.1 ∈ PParabolic.euclideanBall L := hzT.1
    rw [he]
    simp only [not_le.mpr hzT.2.1, if_false, Set.indicator_of_mem hx]
    change V z = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z).toReal
    rw [(hcontred z hzH).1]
    simp
  refine ⟨G,eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t),henergy.gradient_memLp.eLpNorm_lt_top,
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := henergy) hVU EventuallyEq.rfl),le_rfl,?_⟩
  intro L' hLL
  obtain ⟨V',_hc',_hr',hcr',hstable⟩ := hlarger L' hLL
  refine ⟨V', (fun z hz => (hcr' z hz).1), ?_, le_rfl⟩
  have hVV' : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t] V' := by
    filter_upwards [hAE] with z hz
    have hzT := hsub (subset_closure hz)
    have ht : z.2 ∈ Icc b H := ⟨hzT.2.1.le,hzT.2.2.le.trans hTH.le⟩
    have hx' : z.1 ∈ PParabolic.euclideanBall L' := lt_of_lt_of_le hzT.1 hLL
    have hx : z.1 ∈ PParabolic.euclideanBall L := hzT.1
    have he := congrFun (hstable z.2 ht) z.1
    change (PParabolic.euclideanBall L).indicator (fun x => V (x,z.2)) z.1 =
      (PParabolic.euclideanBall L').indicator (fun x => V' (x,z.2)) z.1 at he
    simpa [hx,hx'] using he
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := henergy) hVV' EventuallyEq.rfl)

private theorem continuous_obstacle_global_inherited_properties {n : ℕ} (hn : 2 ≤ n)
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
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) := by
  obtain ⟨U,hzero,hpin,hE9,hpen⟩ := continuous_obstacle_global_E9_penalty_composition hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  obtain ⟨V,_hzeroV,hpinV,henergy⟩ := continuous_obstacle_uniform_local_energy_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have heq : U = V := by
    funext z
    exact ((hpin z.2).2 z le_rfl).trans (((hpinV z.2).2 z le_rfl).symm)
  subst V
  exact ⟨U,hzero,hpin,hE9,hpen,henergy⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped ENNReal

/-- The whole-space object obtained from a larger support ball is identical. -/
private theorem continuous_obstacle_global_support_radius_independent_private {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R' a b t₁ t₂ : ℝ) (hR : 0 < R) (hRR : R ≤ R')
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R' a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,(fun T => (hpin T).2),?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  let L' := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R' a b H + 3
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  have hLL : L ≤ L' := by dsimp [L,L',PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius]; linarith
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 2 < L := by dsimp [L]; linarith
  have hL' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 2 < L' := by linarith
  obtain ⟨V,V',hV,hV',heq⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_cross_ball_horizons_agree hn p R L L' a b t₁ t₂ H H
      hR hbt₁ ht₁t₂ ht₂H le_rfl hL hL' hLL ψ hψc hψb hψs
  intro z hz
  have hu := (hpin T).2 z hz
  change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
    (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at hu
  rw [hu]
  by_cases hzb : z.2 ≤ b
  · simp [hzb]
  · have hbz : b < z.2 := lt_of_not_ge hzb
    have hzH : z.2 < H := hz.trans_lt hTH
    have h₁ : (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) =
        (PParabolic.euclideanBall L).indicator (fun x => V (x,z.2)) := by
      apply Set.indicator_congr
      intro x hx
      change (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal = V (x,z.2)
      rw [hV (x,z.2) ⟨hx,hbz,hzH.le⟩]
      simp
    have h₂ : (PParabolic.euclideanBall L').indicator
        (fun x => V' (x,z.2)) =
        (PParabolic.euclideanBall L').indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal) := by
      apply Set.indicator_congr
      intro x hx
      change V' (x,z.2) = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal
      rw [hV' (x,z.2) ⟨hx,hbz,hzH.le⟩]
      simp
    have he := congrFun (h₁.trans ((heq z.2 ⟨hbz,hzH⟩).trans h₂)) z.1
    simpa only [hzb,if_false] using he

/-- Every compact cylinder has a finite energy norm valid for all larger
stabilizing balls, for the same global continuous-obstacle potential. -/
private theorem continuous_obstacle_arbitrary_cylinder_uniform_energy_private {n : ℕ} (hn : 2 ≤ n)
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
      ∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T D hD s t hst hcompact htime
  let K := closure (PParabolic.spaceTimeCylinder D s t)
  have hK : IsCompact K := hcompact
  have hproj : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  obtain ⟨B,hB⟩ := (hproj.image (PParabolic.HilbertVec.ofVecL n).continuous).isBounded.subset_closedBall
    (0 : PParabolic.HilbertVec n)
  let R' : ℝ := max R (max B 0 + 1)
  have hRR : R ≤ R' := le_max_left _ _
  have hR' : 0 < R' := hR.trans_le hRR
  have hspace : K ⊆ PParabolic.euclideanBall R' ×ˢ Ioo b T := by
    intro z hz
    have hzproj : z.1 ∈ Prod.fst '' K := ⟨z,hz,rfl⟩
    have hv := hB ⟨z.1,hzproj,rfl⟩
    have hl : PParabolic.spatialLength z.1 ≤ B := by
      simpa only [Metric.mem_closedBall,dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using hv
    refine ⟨?_, (htime hz).2⟩
    change PParabolic.spatialLength z.1 < R'
    have hBR : B < R' := by dsimp [R']; linarith [le_max_left B 0, le_max_right R (max B 0 + 1)]
    exact hl.trans_lt hBR
  have hs' : tsupport ψ ⊆ PParabolic.euclideanBall R' ×ˢ Icc t₁ t₂ := by
    intro z hz
    have h := hψs hz
    exact ⟨lt_of_lt_of_le h.1 hRR,h.2⟩
  obtain ⟨W,_hzW,hWR,hWR'⟩ :=
    continuous_obstacle_global_support_radius_independent_private hn p R R' a b t₁ t₂
      hR hRR hbt₁ ht₁t₂ ψ hψc hψb hψs
  obtain ⟨V,_hzV,hVpin,henergy⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_uniform_local_energy hn p R' a b t₁ t₂
      hR' hbt₁ ht₁t₂ ψ hψc hψb hs'
  have hUW : U = W := by
    funext z
    exact ((hpin z.2).2 z le_rfl).trans ((hWR z.2 z le_rfl).symm)
  have hWV : W = V := by
    funext z
    exact (hWR' z.2 z le_rfl).trans (((hVpin z.2).2 z le_rfl).symm)
  have hUV : U = V := hUW.trans hWV
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R' a b H + 3
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbH : b ≤ H := by dsimp [H]; linarith [hbt₁,ht₁t₂,le_max_right T t₂]
  have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R' a b H ha hbH
  have hRL : R' < L := by dsimp [L]; linarith
  have hsub : K ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T := by
    intro z hz
    have h := hspace hz
    exact ⟨h.1.trans hRL,h.2⟩
  obtain ⟨G,C,hC,hV,hbound,hall⟩ := henergy T D hD s t hst hcompact hsub
  refine ⟨G,C,L,hC,?_,hbound,?_⟩
  · simpa [hUV] using hV
  · intro L' hLL
    exact hall L' hLL

private theorem continuous_obstacle_whole_space_proof_step {n : ℕ} (hn : 2 ≤ n)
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
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) := by
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal⟩ := continuous_obstacle_global_inherited_properties hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  obtain ⟨V,_hzeroV,hpinV,henergy⟩ := continuous_obstacle_arbitrary_cylinder_uniform_energy_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have heq : U = V := by
    funext z
    exact ((hpin z.2).2 z le_rfl).trans (((hpinV z.2).2 z le_rfl).symm)
  subst V
  exact ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem continuous_obstacle_whole_space_compact_horizon_convergence_private {n : ℕ} (hn : 2 ≤ n)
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
      ∀ T : ℝ,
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
              U atTop K := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 2 < L := by dsimp [L]; linarith
  obtain ⟨hpE,P,_P',v,_v',V,_V',hP,_hP',hv,_hv',_hV,_hV',_hconv,_hconv',
    hg,_hg',hred,_hred',_hsp,_hsp',_hveq,_hVeq⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R L L a b t₁ t₂ H
      hR hbt₁ ht₁t₂ ht₂H hL le_rfl ψ hψc hψb hψs
  refine ⟨hpE,P,v,hP,hv,?_⟩
  intro K hK hKT
  have hKH : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b H := by
    intro z hz
    have h := hKT hz
    exact ⟨trivial,h.2.1,h.2.2.trans hTH⟩
  apply (hg K hK hKH).congr_right
  intro z hz
  have hzT := (hKT hz).2
  have he := (hpin T).2 z hzT.2.le
  change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
    (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at he
  rw [he]
  simp only [not_le.mpr hzT.1,if_false]
  by_cases hx : z.1 ∈ PParabolic.euclideanBall L
  · simp only [Set.indicator_of_mem hx]
    change V z = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z).toReal
    rw [(hred z ⟨hx,hzT.1,hzT.2.le.trans hTH.le⟩).1]
    simp
  · simp [hx]

private theorem continuous_obstacle_whole_space_horizon_composition {n : ℕ} (hn : 2 ≤ n)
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
              U atTop K) := by
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy⟩ := continuous_obstacle_whole_space_proof_step hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  obtain ⟨V,_hzeroV,hpinV,hconv⟩ := continuous_obstacle_whole_space_compact_horizon_convergence_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have heq : U = V := by
    funext z
    exact ((hpin z.2).2 z le_rfl).trans (((hpinV z.2).2 z le_rfl).symm)
  subst V
  exact ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconv⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

/-- Two continuous physical representatives of one energy path agree at
all interior points, not merely almost everywhere. -/
private theorem continuous_representatives_of_same_energy_path_private {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder D b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder D b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ)) :
    EqOn u v (PParabolic.spaceTimeCylinder D b T) := by
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hum : AEStronglyMeasurable u (volume.restrict Q) := hu.aestronglyMeasurable hQ.measurableSet
  have hvm : AEStronglyMeasurable v (volume.restrict Q) := hv.aestronglyMeasurable hQ.measurableSet
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (x,t.val) = v (x,t.val) := by
    filter_upwards [hurep,hvrep] with t ht ht'
    exact ht.trans ht'.symm
  have hlo := ae_cylinder_le_of_sections D b T u v hum hvm (hs.mono fun _ h => h.mono fun _ he => he.le)
  have hhi := ae_cylinder_le_of_sections D b T v u hvm hum (hs.mono fun _ h => h.mono fun _ he => he.ge)
  have he : u =ᵐ[volume.restrict Q] v := by
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  exact Measure.eqOn_open_of_ae_eq he hQ hu hv

/-- Original all-horizon penalty sequences on two nested stabilizing balls
agree pointwise after zero extension on the earlier source horizon. -/
private theorem continuous_obstacle_two_ball_penalty_sequences_agree_private {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L) (hLL : L ≤ L')
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
    ∃ (P : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (Q : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b)
      (u v : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j S hS)) ∧
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
        (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (Q j S hS)) ∧
      (∀ j S (hS : b < S), ContinuousOn (u j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
          ((P j S hS).interior t : PParabolic.Space n → ℝ)) ∧
      (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((Q j S hS).interior t : PParabolic.Space n → ℝ)) ∧
      ∀ j t, t ∈ Ioo b T →
        (PParabolic.euclideanBall L).indicator (fun x => u j (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => v j (x,t)) := by
  classical
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbT.le
  have hRL : R < L := by linarith
  have hLpos : 0 < L := hR.trans hRL
  have hL'pos : 0 < L' := hLpos.trans_le hLL
  let c := (t₂+T)/2
  have hbc : b < c := by dsimp [c]; linarith [hbt₁,ht₁t₂,ht₂T]
  have hcT : c < T := by dsimp [c]; linarith
  have hcψ : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro z hz
    have h := hψs hz
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by dsimp [c]; linarith [h.2.2,ht₂T]⟩
  have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b c := by
    intro z hz
    have h := hs hz
    exact ⟨lt_of_lt_of_le h.1 hLL,h.2⟩
  obtain ⟨hpP,P,u,_U,hP,hu,_hconv,_hred⟩ :=
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p.val p.property L hLpos b c a
      hbc ha ψ hψc hcψ hs hψb
  obtain ⟨hpQ,Q,v,_V,hQ,hv,_hconv',_hred'⟩ :=
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p.val p.property L' hL'pos b c a
      hbc ha ψ hψc hcψ hs' hψb
  obtain ⟨hp0,P0,Q0,u0,v0,_U0,_V0,hP0,hQ0,hu0,hv0,_hUc,_hVc,_hconv0,_hconv0',
    _hg,_hg',_hred0,_hred0',_hsp,_hsp',heq,_heqU⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R L L' a b t₁ t₂ T
      hR hbt₁ ht₁t₂ ht₂T hL hLL ψ hψc hψb hψs
  refine ⟨hp0,P,Q,u,v,hP,hQ,hu,hv,?_⟩
  intro j t ht
  have hgP := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L) (b := b) (T := T)
    (j+1) a ha ψ hψc hψb
  have hgQ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
    (j+1) a ha ψ hψc hψb
  have hPeq : P j T hbT = P0 j := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp0 hbT hgP (hP j T hbT) (hP0 j)
  have hQeq : Q j T hbT = Q0 j := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp0 hbT hgQ (hQ j T hbT) (hQ0 j)
  have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T ⊆ closure (PParabolic.euclideanBall L) ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hsub' : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T ⊆ closure (PParabolic.euclideanBall L') ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hsame : EqOn (u j) (u0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
    apply continuous_representatives_of_same_energy_path_private (PParabolic.euclideanBall L) (PParabolic.Analysis.isOpen_euclideanBall L) b T (P0 j)
      (u j) (u0 j) ((hu j T hbT).1.mono hsub) ((hu0 j).1.mono hsub)
    · simpa only [hPeq] using (hu j T hbT).2
    · exact (hu0 j).2
  have hsame' : EqOn (v j) (v0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
    apply continuous_representatives_of_same_energy_path_private (PParabolic.euclideanBall L') (PParabolic.Analysis.isOpen_euclideanBall L') b T (Q0 j)
      (v j) (v0 j) ((hv j T hbT).1.mono hsub') ((hv0 j).1.mono hsub')
    · simpa only [hQeq] using (hv j T hbT).2
    · exact (hv0 j).2
  have hi : (PParabolic.euclideanBall L).indicator (fun x => u j (x,t)) =
      (PParabolic.euclideanBall L).indicator (fun x => u0 j (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    exact hsame ⟨hx,ht⟩
  have hi' : (PParabolic.euclideanBall L').indicator (fun x => v0 j (x,t)) =
      (PParabolic.euclideanBall L').indicator (fun x => v j (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    exact (hsame' ⟨hx,ht⟩).symm
  exact hi.trans ((heq j t ht).trans hi')

private theorem continuous_penalty_representatives_unique_private {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T a : ℝ) (hbt : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ)
    (P Q : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) Q)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder D b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder D b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q.interior t : PParabolic.Space n → ℝ)) :
    EqOn u v (PParabolic.spaceTimeCylinder D b T) := by
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) N a ha ψ hψ hψb
  have he : P = Q := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbt hg hP hQ
  apply continuous_representatives_of_same_energy_path_private D hD b T Q u v hu hv
  · simpa only [he] using hurep
  · exact hvrep

private theorem continuous_obstacle_fixed_ball_coherent_penalty_sequence_private {n : ℕ} (hn : 2 ≤ n)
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
      ∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
            TendstoUniformlyOn v U atTop K := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  let c := (t₂ + H) / 2
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  have hbc : b < c := by dsimp [c]; linarith [hbt₁,ht₁t₂,ht₂H]
  have hcH : c < H := by dsimp [c]; linarith
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbH : b ≤ H := le_of_lt (hbc.trans hcH)
  have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b H ha hbH
  have hRL : R < L := by dsimp [L]; linarith
  have hL : 0 < L := hR.trans hRL
  have hcψ : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro z hz
    have h := hψs hz
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by dsimp [c]; linarith [h.2.2,ht₂H]⟩
  obtain ⟨hpE,paths,v,V,hsol,hrep,hconv,hred⟩ :=
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p.val p.property L hL b c a
      hbc ha ψ hψc hcψ hsψ hψb
  obtain ⟨W,_hcont,_hweak,_hbounds,_hbottom,_hlat,_htrace,_hcontact,_hoff,_hweakmin,
    _hsuper,_hmin,_hfinite,hcontred,_hlarger⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source hn p R b t₁ t₂ H a
      hR hbt₁ ht₁t₂ ht₂H ψ hψc hψb hψs
  refine ⟨hpE,paths,v,hsol,hrep,?_⟩
  intro K hK hKT
  have hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
    intro z hz
    have h := hKT hz
    exact ⟨h.1,h.2.1⟩
  apply (hconv K hK hKΩ).congr_right
  intro z hz
  have hzT := hKT hz
  have hzH : z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H := ⟨hzT.1,hzT.2.1,hzT.2.2.le.trans hTH.le⟩
  have hzΩ := hKΩ hz
  have he := (hpin T).2 z hzT.2.2.le
  change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
    (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at he
  have hx : z.1 ∈ PParabolic.euclideanBall L := hzT.1
  rw [he]
  simp only [not_le.mpr hzT.2.1,if_false,Set.indicator_of_mem hx]
  change V z = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z).toReal
  have hVe : (V z : EReal) = (W z : EReal) := (hred z hzΩ).symm.trans (hcontred z hzH).2.1
  have hVW := EReal.coe_injective hVe
  rw [(hcontred z hzH).1]
  simp [hVW]

/-- One zero-extended sequence of actual penalizations works on every horizon
and converges locally uniformly to the global obstacle potential. -/
private theorem continuous_obstacle_whole_space_penalty_sequence_private {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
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
        TendstoUniformlyOn u U atTop K := by
  classical
  obtain ⟨U,hzero,hpin,hfixed⟩ := continuous_obstacle_fixed_ball_coherent_penalty_sequence_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  let H : ℝ → ℝ := fun T => max T t₂ + 1
  let L : ℝ → ℝ := fun T => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (H T) + 3
  have hht (T : ℝ) : T < H T := by dsimp [H]; linarith [le_max_left T t₂]
  have hht₂ (T : ℝ) : t₂ < H T := by dsimp [H]; linarith [le_max_right T t₂]
  have hbH (T : ℝ) : b < H T := hbt₁.trans (ht₁t₂.trans_lt (hht₂ T))
  have hL (T : ℝ) : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (H T) + 2 < L T := by dsimp [L]; linarith
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hHm : Monotone H := by intro s t hst; dsimp [H]; have hh := max_le_max hst (le_rfl : t₂ ≤ t₂); linarith
  have hLm : Monotone L := by intro s t hst; dsimp [L]; have hh := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property R a b ha (hHm hst); linarith
  dsimp only at hfixed
  choose hp paths v hsol hrep hconv using hfixed
  have hcross (S T : ℝ) (hST : S ≤ T) (j : ℕ) (t : ℝ) (ht : t ∈ Ioo b (H S)) :
      (PParabolic.euclideanBall (L S)).indicator (fun x => v S j (x,t)) =
        (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,t)) := by
    have hb := hbH S
    obtain ⟨hp0,P,Q,u0,v0,hP,hQ,hu0,hv0,heq⟩ :=
      continuous_obstacle_two_ball_penalty_sequences_agree_private hn p R (L S) (L T) a b t₁ t₂ (H S)
        hR hbt₁ ht₁t₂ (hht₂ S) (hL S) (hLm hST) ψ hψc hψb hψs
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (L S)) b (H S) ⊆
        closure (PParabolic.euclideanBall (L S)) ×ˢ Icc b (H S) := by
      intro z hz; exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hsub' : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (L T)) b (H S) ⊆
        closure (PParabolic.euclideanBall (L T)) ×ˢ Icc b (H S) := by
      intro z hz; exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hsame : EqOn (v S j) (u0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L S)) b (H S)) := by
      apply continuous_penalty_representatives_unique_private hn p.val hp0 (PParabolic.euclideanBall (L S))
        (PParabolic.Analysis.isOpen_euclideanBall (L S)) (PParabolic.Analysis.isBounded_euclideanBall (L S)) b (H S) a hb ha ψ hψc hψb (j+1)
        (paths S j (H S) hb) (P j (H S) hb) (v S j) (u0 j)
        (hsol S j (H S) hb) (hP j (H S) hb)
        ((hrep S j (H S) hb).1.mono hsub) ((hu0 j (H S) hb).1.mono hsub)
        (hrep S j (H S) hb).2 (hu0 j (H S) hb).2
    have hsame' : EqOn (v T j) (v0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L T)) b (H S)) := by
      apply continuous_penalty_representatives_unique_private hn p.val hp0 (PParabolic.euclideanBall (L T))
        (PParabolic.Analysis.isOpen_euclideanBall (L T)) (PParabolic.Analysis.isBounded_euclideanBall (L T)) b (H S) a hb ha ψ hψc hψb (j+1)
        (paths T j (H S) hb) (Q j (H S) hb) (v T j) (v0 j)
        (hsol T j (H S) hb) (hQ j (H S) hb)
        ((hrep T j (H S) hb).1.mono hsub') ((hv0 j (H S) hb).1.mono hsub')
        (hrep T j (H S) hb).2 (hv0 j (H S) hb).2
    have hi : (PParabolic.euclideanBall (L S)).indicator (fun x => v S j (x,t)) =
        (PParabolic.euclideanBall (L S)).indicator (fun x => u0 j (x,t)) := by
      apply Set.indicator_congr; intro x hx; exact hsame ⟨hx,ht⟩
    have hi' : (PParabolic.euclideanBall (L T)).indicator (fun x => v0 j (x,t)) =
        (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,t)) := by
      apply Set.indicator_congr; intro x hx; exact (hsame' ⟨hx,ht⟩).symm
    exact hi.trans ((heq j t ht).trans hi')
  let u : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => if z.2 ≤ b then 0 else
    (PParabolic.euclideanBall (L z.2)).indicator (fun x => v z.2 j (x,z.2)) z.1
  have hu (T : ℝ) (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Ioo b T) :
      u j z = (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,z.2)) z.1 := by
    have he := congrFun (hcross z.2 T hz.2.le j z.2 ⟨hz.1,hht z.2⟩) z.1
    simpa only [u,not_le.mpr hz.1,if_false] using he
  refine ⟨U,u,hzero,hpin,?_,?_,?_⟩
  · intro j z hz; simp [u,hz]
  · intro T
    dsimp only
    refine ⟨hp T,paths T,v T,hsol T,?_,hrep T,fun j z hz => hu T j z hz⟩
    intro j S₁ S₂ hS₁ hS₂ hST t
    have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b (H T) ha (hbH T).le
    have hLpos : 0 < L T := by dsimp [L]; linarith
    have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall (L T)) (b := b) (T := S₂)
      (j+1) a ha ψ hψc hψb
    have hfirst := hsol T j S₁ hS₁
    have hsecond := hsol T j S₂ hS₂
    apply PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible n hn p.val (hp T)
      (PParabolic.euclideanBall (L T)) (PParabolic.Analysis.isOpen_euclideanBall (L T)) (PParabolic.Analysis.isBounded_euclideanBall (L T))
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hLpos)
      b S₁ S₂ hS₁ hST (((j+1 : ℕ) : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) hg 0
      (paths T j S₁ hS₁) (paths T j S₂ hS₂) ?_ hsecond t
    exact hfirst
  · intro K hK hKb
    have hbdd : BddAbove (Prod.snd '' K) := (hK.image continuous_snd).bddAbove
    obtain ⟨B,hB⟩ := hbdd
    let T := B+1
    have hKT : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T := by
      intro z hz
      have hzB : z.2 ≤ B := hB ⟨z,hz,rfl⟩
      exact ⟨trivial,(hKb hz).2,by dsimp [T]; linarith⟩
    obtain ⟨hp0,P0,_Q0,v0,_v0,V0,_V0,hP0,_hQ0,hv0,_hv0,_hV0,_hV0',_hc,_hc',
      hg,_hg',hred,_hred',_hsp,_hsp',_heq,_heqU⟩ :=
      PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R (L T) (L T) a b t₁ t₂ (H T)
        hR hbt₁ ht₁t₂ (hht₂ T) (hL T) le_rfl ψ hψc hψb hψs
    have hKH : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (H T) := by
      intro z hz; have h := hKT hz; exact ⟨trivial,h.2.1,h.2.2.trans (hht T)⟩
    have hlim := hg K hK hKH
    have htarget : EqOn (fun z => (PParabolic.euclideanBall (L T)).indicator (fun x => V0 (x,z.2)) z.1) U K := by
      intro z hz
      have hzT := (hKT hz).2
      have hpz := (hpin T).2 z hzT.2.le
      change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall (L T)).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ (x,z.2)).toReal) z.1 at hpz
      rw [hpz]
      simp only [not_le.mpr hzT.1,if_false]
      by_cases hx : z.1 ∈ PParabolic.euclideanBall (L T)
      · simp only [Set.indicator_of_mem hx]
        change V0 z = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ z).toReal
        rw [(hred z ⟨hx,hzT.1,hzT.2.le.trans (hht T).le⟩).1]
        simp
      · simp [hx]
    apply (hlim.congr_right htarget).congr
    apply Eventually.of_forall
    intro j z hz
    have hzT := (hKT hz).2
    rw [hu T j z hzT]
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (L T)) b (H T) ⊆
        closure (PParabolic.euclideanBall (L T)) ×ˢ Icc b (H T) := by
      intro y hy; exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have heq : EqOn (v T j) (v0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L T)) b (H T)) := by
      apply continuous_penalty_representatives_unique_private hn p.val hp0 (PParabolic.euclideanBall (L T))
        (PParabolic.Analysis.isOpen_euclideanBall (L T)) (PParabolic.Analysis.isBounded_euclideanBall (L T)) b (H T) a (hbH T) ha ψ hψc hψb (j+1)
        (paths T j (H T) (hbH T)) (P0 j) (v T j) (v0 j)
        (hsol T j (H T) (hbH T)) (hP0 j)
        ((hrep T j (H T) (hbH T)).1.mono hsub) ((hv0 j).1.mono hsub)
        (hrep T j (H T) (hbH T)).2 (hv0 j).2
    have hi : (PParabolic.euclideanBall (L T)).indicator (fun x => v0 j (x,z.2)) =
        (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,z.2)) := by
      apply Set.indicator_congr
      intro x hx
      have hz' : (x,z.2) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L T)) b (H T) :=
        ⟨hx,hzT.1,hzT.2.trans (hht T)⟩
      exact (heq hz').symm
    exact congrFun hi z.1

theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_coherent_proof_step {n : ℕ} (hn : 2 ≤ n)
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
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH⟩ := Wiener.Necessity.continuous_obstacle_whole_space_horizon_composition hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  obtain ⟨V,u,_hzeroV,hpinV,huzero,hpaths,hconv⟩ := Wiener.Necessity.continuous_obstacle_whole_space_penalty_sequence_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have heq : U = V := by
    funext z
    exact ((hpin z.2).2 z le_rfl).trans (((hpinV z.2).2 z le_rfl).symm)
  subst V
  exact ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv⟩
end Wiener.Necessity
