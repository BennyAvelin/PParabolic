/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.CompactBadSet
public import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison
/-- The earliest robust cover of the literal bad set, from the original comparison premises. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_original_comparison_earliest_robust_cover {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (v w : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSuperparabolic p U v)
    (hw : PParabolic.IsSubparabolic p U w) (T : ℝ)
    (hboundary : ∀ ζ ∈ frontier U, ζ.2 < T →
      ⊥ < Filter.liminf v (𝓝[U] ζ) ∧
      Filter.limsup w (𝓝[U] ζ) < ⊤ ∧
      Filter.limsup w (𝓝[U] ζ) ≤ Filter.liminf v (𝓝[U] ζ))
    (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ U) (ht0 : z0.2 < T)
    (hbad : v z0 < w z0) :
    ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) < w z0-v z0 ∧ ε < T-z0.2 ∧
      UpperSemicontinuousOn (fun z => w z-v z) U ∧
      IsCompact {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z} ∧
      {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z} ⊆ U ∧
      z0 ∈ {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z} ∧
      (let F := {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z};
    ∃ t : ℝ, t ≤ z0.2 ∧ t < (T-ε) ∧ (∃ x, (x,t) ∈ F) ∧
      (∀ z ∈ F, t ≤ z.2) ∧
      IsCompact {x : PParabolic.Space n | (x,t) ∈ F} ∧
      ∃ (N : ℕ) (a b : Fin N → PParabolic.Space n) (δ : ℝ), 0 < N ∧ 0 < δ ∧
        (∀ j i, a j i < b j i) ∧
        (∀ i, Function.Injective (fun q : Fin N × Bool =>
          if q.2 then b q.1 i else a q.1 i)) ∧
        {x : PParabolic.Space n | (x,t) ∈ F} ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∧
        (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ {t} ⊆ U) ∧
        ∀ a' b' : Fin N → PParabolic.Space n,
          (∀ j i, |a' j i - a j i| < δ) →
          (∀ j i, |b' j i - b j i| < δ) →
          (∀ j i, a' j i < b' j i) ∧
          {x : PParabolic.Space n | (x,t) ∈ F} ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j) ∧
          (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j)) ×ˢ {t} ⊆ U) ) := by
  obtain ⟨ε, hε, hgap, htime, hus, hF, hFU, hzF⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_compact_bad_set p U hU hbU v w hv hw T hboundary z0 hz0 ht0 hbad
  refine ⟨ε, hε, hgap, htime, hus, hF, hFU, hzF, ?_⟩
  exact PParabolic.Supersolutions.Internal.Comparison.exists_earliest_robust_distinct_box_cover hn U _ hU hF hFU z0 hzF (T-ε)
    (by linarith only [htime])
end Wiener.Comparison
