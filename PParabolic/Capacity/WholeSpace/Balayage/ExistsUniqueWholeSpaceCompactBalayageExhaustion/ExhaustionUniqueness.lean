/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Continuation

import PParabolic.GeneralReference.WholeSpaceCompactBalayage
import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Capacity.WholeSpace.Balayage.ExistsCofinalCompactBallReferences
import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageEqZeroOfBefore
import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageTendsto

/-! Provider-specific uniqueness assembly for the whole-space compact balayage
exhaustion. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open PParabolic.GeneralReference
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD.ExistsUniqueWholeSpaceCompactBalayageExhaustion

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`sec:discussion`, `subsec:singular-source`, `subsec:whole-space-potentials`,
`subsec:singular-upper-proof`): The literal whole-space compact balayage is the unique function with
zero prehistory and the prescribed limits along every matching cofinal exhaustion. -/
theorem existsUnique_whole_space_exhaustion {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a) :
    ∃! u : Space n × ℝ → EReal,
      (∀ z : Space n × ℝ, (∀ y ∈ K, z.2 ≤ y.2) → u z = 0) ∧
      ∀ (z : Space n × ℝ) (b₀ : ℝ), (∀ y ∈ K, b₀ < y.2) → b₀ < z.2 →
      ∀ (D : ℕ → GeneralReference.CapacityDatum n),
        (∀ k, (D k).compactSet = K) → (∀ k, (D k).height = a) →
        ∀ (hzD : ∀ k, z ∈ GeneralReference.cylinder
          (D k).toReferenceCylinder),
        (∀ i j : ℕ, i ≤ j →
          GeneralReference.continuation (D i).domain (D i).bottom ⊆
            GeneralReference.continuation (D j).domain (D j).bottom) →
        (∀ R : ℝ, 0 < R → ∃ k,
          (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
            GeneralReference.continuation (D k).domain (D k).bottom) →
        Filter.Tendsto
          (fun k =>
            (GeneralReference.capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
          Filter.atTop (nhds (u z)) := by
  let V : Space n × ℝ → EReal := fun z =>
    GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z
  refine ⟨V, ?_, ?_⟩
  · constructor
    · intro z hz
      change GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z = 0
      exact GeneralReference.wholeSpaceCompactBalayage_eq_zero_of_before
        hn p hp hp₂ K hK a ha z hz
    · intro z b₀ hb₀ hbz D hKD haD hzD hnested hcofinal
      dsimp [V]
      exact GeneralReference.wholeSpaceCompactBalayage_tendsto
        hn p hp hp₂ K hK a ha z b₀ hb₀ hbz D
        hKD haD hzD hnested hcofinal
  · intro u hu
    funext z
    obtain ⟨_r₀, b₀, _tStar, _hr₀, henclose⟩ :=
      PParabolic.Analysis.Comparison.exists_spatial_and_time_bounds_of_isCompact K hK z
    have hb₀ : ∀ y ∈ K, b₀ < y.2 := by
      intro y hy
      exact (henclose y (Or.inl hy)).2.1
    have hbz : b₀ < z.2 := (henclose z (Or.inr rfl)).2.1
    obtain ⟨D₀, hKD₀, haD₀, _hbottom₀, hzD₀, hnested₀, hcofinal₀⟩ :=
      GeneralReference.exists_cofinal_compact_ball_references
        K hK a ha z b₀ hb₀ hbz
    let D : ℕ → GeneralReference.CapacityDatum n := fun k =>
      GeneralReference.ofBall (D₀ k)
    have hKD : ∀ k, (D k).compactSet = K := by
      intro k
      simpa [D, GeneralReference.ofBall] using hKD₀ k
    have haD : ∀ k, (D k).height = a := by
      intro k
      simpa [D, GeneralReference.ofBall] using haD₀ k
    have hzD : ∀ k, z ∈ GeneralReference.cylinder (D k).toReferenceCylinder := by
      intro k
      simpa [D, GeneralReference.ofBall] using hzD₀ k
    have hnested : ∀ i j : ℕ, i ≤ j →
        GeneralReference.continuation (D i).domain (D i).bottom ⊆
          GeneralReference.continuation (D j).domain (D j).bottom := by
      intro i j hij
      simpa [D, GeneralReference.ofBall] using hnested₀ i j hij
    have hcofinal : ∀ R : ℝ, 0 < R → ∃ k,
        (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
          GeneralReference.continuation (D k).domain (D k).bottom := by
      intro R hR
      simpa [D, GeneralReference.ofBall] using hcofinal₀ R hR
    have hcompeting :
        Filter.Tendsto
          (fun k =>
            (GeneralReference.capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
          Filter.atTop (nhds (u z)) :=
      hu.2 z b₀ hb₀ hbz D hKD haD hzD hnested hcofinal
    have hcanonical :
        Filter.Tendsto
          (fun k =>
            (GeneralReference.capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
          Filter.atTop (nhds (V z)) := by
      dsimp [V]
      exact GeneralReference.wholeSpaceCompactBalayage_tendsto
        hn p hp hp₂ K hK a ha z b₀ hb₀ hbz D
        hKD haD hzD hnested hcofinal
    exact tendsto_nhds_unique hcompeting hcanonical


end PParabolic.Internal.TierD.ExistsUniqueWholeSpaceCompactBalayageExhaustion

end
