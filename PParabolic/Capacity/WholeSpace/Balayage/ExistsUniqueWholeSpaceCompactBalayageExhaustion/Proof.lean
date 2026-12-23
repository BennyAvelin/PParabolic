/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Continuation
public import PParabolic.Capacity.WholeSpace.Balayage.ExistsUniqueWholeSpaceCompactBalayageExhaustion.ExhaustionUniqueness

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`sec:discussion`, `subsec:singular-source`, `subsec:whole-space-potentials`,
`subsec:singular-upper-proof`): the literal whole-space compact balayage is the unique function with
zero prehistory and the prescribed limits along every matching cofinal exhaustion. -/
theorem _root_.PParabolic.Internal.TierD.existsUnique_wholeSpaceCompactBalayage_exhaustion
    {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a) :
    ∃! u : Space n × ℝ → EReal,
      (∀ z : Space n × ℝ, (∀ y ∈ K, z.2 ≤ y.2) → u z = 0) ∧
      ∀ (z : Space n × ℝ) (b₀ : ℝ), (∀ y ∈ K, b₀ < y.2) → b₀ < z.2 →
      ∀ (D : ℕ → CapacityDatum n),
        (∀ k, (D k).compactSet = K) → (∀ k, (D k).height = a) →
        ∀ (hzD : ∀ k, z ∈ cylinder (D k).toReferenceCylinder),
        (∀ i j : ℕ, i ≤ j →
          continuation (D i).domain (D i).bottom ⊆ continuation (D j).domain (D j).bottom) →
        (∀ R : ℝ, 0 < R → ∃ k,
          (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
            continuation (D k).domain (D k).bottom) →
        Filter.Tendsto
          (fun k => (capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
          Filter.atTop (nhds (u z)) := by
  exact PParabolic.Internal.TierD.ExistsUniqueWholeSpaceCompactBalayageExhaustion.existsUnique_whole_space_exhaustion
    hn p hp hp₂ K hK a ha

end PParabolic.GeneralReference

end
