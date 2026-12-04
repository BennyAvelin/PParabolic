/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ContinuousObstacleGlobalGluing
public import PParabolic.Boundary.Necessity.ContinuousObstacleCrossBallCompatibility
public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison
open Wiener.LocalEnergy.Degenerate

/-- The whole-space object obtained from a larger support ball is identical. -/
private theorem continuous_obstacle_global_support_radius_independent {n : ℕ} (hn : 2 ≤ n)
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
end Wiener.Necessity
