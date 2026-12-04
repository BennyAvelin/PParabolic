/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.Supersolutions.CompactPotentialOrder
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener
namespace Wiener.Necessity

/-- The source compact potential for a retained set is ordered below that of
its union with the added set, and their difference is bounded by the height. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.removal_ball_compact_order_and_height {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) d.bottom d.top) :
    let dU : PParabolic.CapacityDatum n := { d with compactSet := (d.compactSet ∪ F), isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
    ∀ z ∈ PParabolic.Capacity.continuation d,
      let P := (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let V := (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
      0 ≤ P ∧ P ≤ V ∧ V ≤ d.height ∧ 0 ≤ V-P ∧ V-P ≤ d.height := by
  let dU : PParabolic.CapacityDatum n := { d with compactSet := (d.compactSet ∪ F), isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun j => if j = 0 then d.compactSet ∪ F else d.compactSet
  have hdec : Antitone K := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; exact Subset.rfl
      · simp only [K, if_neg hj, if_pos rfl]
        exact subset_union_left
    · have hj : j ≠ 0 := by omega
      simp only [K, if_neg hi, if_neg hj]
      exact Subset.rfl
  have hinter : (⋂ j, K j) = d.compactSet := by
    ext z
    constructor
    · intro hz
      have h := (mem_iInter.mp hz) 1
      simpa [K] using h
    · intro hz
      apply mem_iInter.mpr
      intro j
      by_cases hj : j = 0
      · simp [K,hj,hz]
      · simpa [K,hj] using hz
  have hmono (z : PParabolic.Space n × ℝ) :
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ≤
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z := by
    have h := (PParabolic.Supersolutions.Internal.Comparison.compact_potential_order p d.radius d.bottom d.height d.height_pos.le K hdec).2.1 0 z
    simpa only [hinter,K,if_pos,PParabolic.Capacity.obstacle,dU] using h
  dsimp only
  intro z hz
  have hboundP := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 z hz
  have hzU : z ∈ PParabolic.Capacity.continuation dU := hz
  have hboundV := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dU).2.1 z hzU
  have hreal (e : PParabolic.CapacityDatum n) (ze : z ∈ PParabolic.Capacity.continuation e) :
      (((PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal : ℝ) : EReal) =
        PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z := by
    have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p e).2.2.2.1 ⟨z,ze⟩
    exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hb.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1))
  have hord : (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ≤
      (PParabolic.balayage p dU.radius dU.bottom (PParabolic.Capacity.obstacle dU) z).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [hreal d hz, hreal dU hzU]
    exact hmono z
  exact ⟨hboundP.1,hord,hboundV.2,sub_nonneg.mpr hord,by linarith [hboundP.1,hboundV.2]⟩
end Wiener.Necessity
end
