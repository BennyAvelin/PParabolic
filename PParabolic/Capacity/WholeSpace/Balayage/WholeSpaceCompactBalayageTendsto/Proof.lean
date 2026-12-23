/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Continuation

import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageTendsto.Limit

/-! Proof of `PParabolic.GeneralReference.wholeSpaceCompactBalayage_tendsto` (forthcoming revision
of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`, `sec:discussion`,
`subsec:singular-source`, `subsec:whole-space-potentials`, `subsec:singular-upper-proof`).

-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`sec:discussion`, `subsec:singular-source`, `subsec:whole-space-potentials`,
`subsec:singular-upper-proof`): the matching nested finite-reference values converge to the
whole-space compact balayage. -/
theorem _root_.PParabolic.Internal.TierD.wholeSpaceCompactBalayage_tendsto
    {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2)
    (D : ℕ → CapacityDatum n)
    (hKD : ∀ k, (D k).compactSet = K) (haD : ∀ k, (D k).height = a)
    (hzD : ∀ k, z ∈ cylinder (D k).toReferenceCylinder)
    (hnested : ∀ i j : ℕ, i ≤ j →
      continuation (D i).domain (D i).bottom ⊆ continuation (D j).domain (D j).bottom)
    (hcofinal : ∀ R : ℝ, 0 < R → ∃ k,
      (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
        continuation (D k).domain (D k).bottom) :
    Filter.Tendsto
      (fun k => (capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
      Filter.atTop (nhds (wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z)) := by
  exact PParabolic.Internal.TierD.WholeSpaceCompactBalayageTendsto.tendsto_capacitaryPotential_of_cofinal hn p hp hp₂ K hK a ha z
    b₀ hb₀ hbz D hKD haD hzD hnested hcofinal

end PParabolic.GeneralReference
