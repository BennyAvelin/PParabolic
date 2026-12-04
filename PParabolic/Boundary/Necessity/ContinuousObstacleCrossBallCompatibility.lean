/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceHorizonCompatibility
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison
open Wiener.LocalEnergy.Degenerate Wiener.Evolution
open scoped Topology ENNReal

/-- Stabilized continuous-obstacle limits on nested balls at increasing
horizons agree as zero-extended functions on the earlier horizon. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_cross_ball_horizons_agree {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L₁ L₂ a b t₁ t₂ T₁ T₂ : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T₁ : t₂ < T₁)
    (hTT : T₁ ≤ T₂)
    (hL₁ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T₁ + 2 < L₁)
    (hL₂ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T₂ + 2 < L₂)
    (hLL : L₁ ≤ L₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ U₁ U₂ : PParabolic.Space n × ℝ → ℝ,
      (∀ z ∈ PParabolic.euclideanBall L₁ ×ˢ Ioc b T₁,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b) ψ z = (U₁ z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L₂ ×ˢ Ioc b T₂,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b) ψ z = (U₂ z : EReal)) ∧
      ∀ t ∈ Ioo b T₁,
        (PParabolic.euclideanBall L₁).indicator (fun x => U₁ (x,t)) =
          (PParabolic.euclideanBall L₂).indicator (fun x => U₂ (x,t)) := by
  have hbT₂ : b < T₂ := (hbt₁.trans (ht₁t₂.trans_lt ht₂T₁)).trans_le hTT
  obtain ⟨_, _, _, _, _, U, V, _, _, _, _, _, _, _, _, _, _, hU, hV, _, _, _, hUV⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R L₁ L₂ a b t₁ t₂ T₁
      hR hbt₁ ht₁t₂ ht₂T₁ hL₁ hLL ψ hψc hψb hψs
  obtain ⟨_, _, W, _, _, _, hW⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_obstacle_horizon_compatibility_source hn p R L₂ a b t₁ t₂ T₂ T₂ T₂
      hR hbt₁ ht₁t₂ (ht₂T₁.trans_le hTT) hbT₂ le_rfl le_rfl hL₂ ψ hψc hψb hψs
  refine ⟨U, W, (fun z hz => (hU z hz).1), hW, ?_⟩
  intro t ht
  have ht₂ : t ∈ Ioc b T₂ := ⟨ht.1, ht.2.le.trans hTT⟩
  have hVW : ∀ x ∈ PParabolic.euclideanBall L₂, V (x,t) = W (x,t) := by
    intro x hx
    apply EReal.coe_injective
    exact ((hV (x,t) ⟨hx,ht.1,ht.2.le⟩).1).symm.trans (hW (x,t) ⟨hx,ht₂⟩)
  have heq : (PParabolic.euclideanBall L₂).indicator (fun x => V (x,t)) =
      (PParabolic.euclideanBall L₂).indicator (fun x => W (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    exact hVW x hx
  exact (hUV t ⟨ht.1.le,ht.2.le⟩).trans heq
end Wiener.Necessity
