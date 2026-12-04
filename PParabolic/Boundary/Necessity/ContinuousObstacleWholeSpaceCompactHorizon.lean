/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ContinuousObstacleGlobalGluing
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

/-- On every fixed horizon the actual penalty paths, zero-extended to whole
space, converge uniformly on every compact subset to the glued potential. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence {n : ℕ} (hn : 2 ≤ n)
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
end Wiener.Necessity
