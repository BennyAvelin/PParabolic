/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.CapacityDomainMonotonicityParent

/-! Capacity comparison on nested reference cylinders. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Capacity decreases when the reference cylinder increases. -/
theorem _root_.PParabolic.parabolicCapacity_antitone_domain {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hR : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall R₁)
    (hb : b₁ < b₀) (hbc : b₀ < c₀) (hc : c₀ < c₁) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀) :
    let d₀ : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
    let d₁ : PParabolic.CapacityDatum n := ⟨R₁,b₁,c₁,a,K,hR₁,hb.trans (hbc.trans hc),ha,hK,
      fun _ hz => ⟨hR (subset_closure (hKQ hz).1),hb.trans (hKQ hz).2.1,(hKQ hz).2.2.trans hc⟩⟩
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal ∧
    ∀ hp2 : 2 < p.val,
      PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal :=
  PParabolic.Boundary.Internal.Legacy.Necessity.capacity_domain_monotonicity_parent_source hn p hp R₀ R₁ b₀ c₀ b₁ c₁ a hR₀ hR₁ hR hb hbc hc ha K hK hKQ
