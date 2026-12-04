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
private theorem continuous_obstacle_cross_ball_horizons_aux {n : ℕ} (hn : 2 ≤ n)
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

/-- A single whole-space function is identified with the stabilized
continuous-obstacle reductions on every finite horizon. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → U z = 0) ∧
      ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 := by
  classical
  let H : ℝ → ℝ := fun T => max T t₂ + 1
  let L : ℝ → ℝ := fun T => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (H T) + 3
  have hht (T : ℝ) : T < H T := by dsimp [H]; linarith [le_max_left T t₂]
  have hht₂ (T : ℝ) : t₂ < H T := by dsimp [H]; linarith [le_max_right T t₂]
  have hbH (T : ℝ) : b < H T := hbt₁.trans (ht₁t₂.trans_lt (hht₂ T))
  have hL (T : ℝ) : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (H T) + 2 < L T := by
    dsimp [L]; linarith
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hHmono : Monotone H := by
    intro s t hst
    dsimp [H]
    have hm := max_le_max hst (le_rfl : t₂ ≤ t₂)
    linarith
  have hLmono : Monotone L := by
    intro s t hst
    dsimp [L]
    have hm := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property R a b ha (hHmono hst)
    linarith
  have hex (T : ℝ) : ∃ W : PParabolic.Space n × ℝ → ℝ,
      ∀ z ∈ PParabolic.euclideanBall (L T) ×ˢ Ioc b (H T),
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ z = (W z : EReal) := by
    obtain ⟨_, _, W, _, _, _, hW⟩ :=
      PParabolic.Capacity.Internal.Necessity.whole_space_obstacle_horizon_compatibility_source hn p R (L T) a b t₁ t₂ (H T) (H T) (H T)
        hR hbt₁ ht₁t₂ (hht₂ T) (hbH T) le_rfl le_rfl (hL T) ψ hψc hψb hψs
    exact ⟨W,hW⟩
  let W : ℝ → PParabolic.Space n × ℝ → ℝ := fun T => Classical.choose (hex T)
  have hW (T : ℝ) := Classical.choose_spec (hex T)
  let P : ℝ → PParabolic.Space n × ℝ → ℝ := fun T z =>
    if z.2 ≤ b then 0 else (PParabolic.euclideanBall (L T)).indicator (fun x => W T (x,z.2)) z.1
  have hcomp (S T : ℝ) (hST : S ≤ T) (z : PParabolic.Space n × ℝ) (hz : z.2 ≤ S) :
      P S z = P T z := by
    by_cases hzb : z.2 ≤ b
    · simp [P,hzb]
    · have hbt : b < z.2 := lt_of_not_ge hzb
      have hzH : z.2 < H S := hz.trans_lt (hht S)
      have hzHT : z.2 < H T := hzH.trans_le (hHmono hST)
      obtain ⟨U₁,U₂,hU₁,hU₂,hUV⟩ :=
        Wiener.Necessity.continuous_obstacle_cross_ball_horizons_aux hn p R (L S) (L T) a b t₁ t₂ (H S) (H T)
          hR hbt₁ ht₁t₂ (hht₂ S) (hHmono hST) (hL S) (hL T) (hLmono hST) ψ hψc hψb hψs
      have he₁ : (PParabolic.euclideanBall (L S)).indicator (fun x => W S (x,z.2)) =
          (PParabolic.euclideanBall (L S)).indicator (fun x => U₁ (x,z.2)) := by
        apply Set.indicator_congr
        intro x hx
        apply EReal.coe_injective
        exact ((hW S (x,z.2) ⟨hx,hbt,hzH.le⟩).symm.trans (hU₁ (x,z.2) ⟨hx,hbt,hzH.le⟩))
      have he₂ : (PParabolic.euclideanBall (L T)).indicator (fun x => U₂ (x,z.2)) =
          (PParabolic.euclideanBall (L T)).indicator (fun x => W T (x,z.2)) := by
        apply Set.indicator_congr
        intro x hx
        apply EReal.coe_injective
        exact ((hU₂ (x,z.2) ⟨hx,hbt,hzHT.le⟩).symm.trans (hW T (x,z.2) ⟨hx,hbt,hzHT.le⟩))
      have he := (he₁.trans ((hUV z.2 ⟨hbt,hzH⟩).trans he₂))
      simpa [P,hzb] using congrFun he z.1
  let U : PParabolic.Space n × ℝ → ℝ := fun z => P z.2 z
  refine ⟨U, ?_, ?_⟩
  · intro z hz
    simp [U,P,hz]
  · intro T
    change PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (H T) + 2 < L T ∧ _
    refine ⟨hL T, ?_⟩
    intro z hz
    rw [show U z = P T z from hcomp z.2 T hz z le_rfl]
    by_cases hzb : z.2 ≤ b
    · simp [P,hzb]
    · have hbt : b < z.2 := lt_of_not_ge hzb
      have hzH : z.2 < H T := hz.trans_lt (hht T)
      have he : (PParabolic.euclideanBall (L T)).indicator (fun x => W T (x,z.2)) =
          (PParabolic.euclideanBall (L T)).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ (x,z.2)).toReal) := by
        apply Set.indicator_congr
        intro x hx
        change W T (x,z.2) = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ (x,z.2)).toReal
        have hh : PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ (x,z.2) =
            ((W T (x,z.2)) : EReal) := hW T (x,z.2) ⟨hx,hbt,hzH.le⟩
        rw [hh]
        simp
      simpa [P,hzb] using congrFun he z.1
end Wiener.Necessity
