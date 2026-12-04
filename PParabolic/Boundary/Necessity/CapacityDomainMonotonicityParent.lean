/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Boundary.Necessity.CapacityDomainMonotonicity
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Capacity Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Capacity decreases on nested finite reference cylinders and, for p > 2,
when the larger reference is the whole space. -/
theorem _root_.PParabolic.Boundary.Internal.Legacy.Necessity.capacity_domain_monotonicity_parent_source {n : ℕ} (hn : 2 ≤ n)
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
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal := by
  classical
  dsimp only
  let d₀ : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
  let d₁ : PParabolic.CapacityDatum n := ⟨R₁,b₁,c₁,a,K,hR₁,hb.trans (hbc.trans hc),ha,hK,
    fun _ hz => ⟨hR (subset_closure (hKQ hz).1),hb.trans (hKQ hz).2.1,(hKQ hz).2.2.trans hc⟩⟩
  have hfinite := PParabolic.Boundary.Internal.Necessity.capacity_domain_monotonicity_penalty_source hn p hp
    R₀ R₁ b₀ c₀ b₁ c₁ a hR₀ hR₁ hR hb hbc hc ha K hK hKQ
  obtain ⟨_Kj,_ψ,_u,_P,_F,_μ,_hKj,_hKjQ,_hnear,_hanti,_hinter,_hsmooth,_hsupp,
    _hψbounds,_hψnear,_hstep,_hevent,_hcont,_hu,_hreact,_hreactsupp,_hWS,
    _hP,_hμdata,_hNlim,_houter,_hcaplim,hmono,_hrest⟩ := hfinite
  have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₀).2.2.2.2.1
  refine ⟨hmono, ENNReal.toReal_mono hfin.ne hmono, ?_⟩
  intro hp2
  have hKbox : K ⊆ PParabolic.euclideanBall R₀ ×ˢ Icc b₀ c₀ := by
    intro z hz
    have h := hKQ hz
    exact ⟨h.1,h.2.1.le,h.2.2.le⟩
  obtain ⟨L₀,_hL₀,hstab⟩ := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn ⟨p,hp2⟩
    R₀ a (b₀-1) b₀ c₀ hR₀ ha (by linarith) hbc.le K hK hKbox
  let L := max L₀ (R₀+1)
  have hL₀ : L₀ ≤ L := le_max_left _ _
  have hRL : R₀ < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hL : 0 < L := hR₀.trans hRL
  have hRclosure : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall L := by
    have hlenc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hcl : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ {x | PParabolic.spatialLength x ≤ R₀} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength _ < R₀ from hx).le)
        (isClosed_Iic.preimage hlenc)
    intro x hx
    change PParabolic.spatialLength x < L
    exact lt_of_le_of_lt (hcl hx) hRL
  have hbig := PParabolic.Boundary.Internal.Necessity.capacity_domain_monotonicity_penalty_source hn p (Or.inr hp2)
    R₀ L b₀ c₀ (b₀-1) (c₀+1) a hR₀ hL hRclosure (by linarith) hbc (by linarith) ha K hK hKQ
  obtain ⟨_Kj,_ψ,_u,_P,_F,_μ,_hKj,_hKjQ,_hnear,_hanti,_hinter,_hsmooth,_hsupp,
    _hψbounds,_hψnear,_hstep,_hevent,_hcont,_hu,_hreact,_hreactsupp,_hWS,
    _hP,_hμdata,_hNlim,_houter,_hcaplim,hmonobig,_hrest⟩ := hbig
  let dL : PParabolic.CapacityDatum n := ⟨L,b₀-1,c₀+1,a,K,hL,by linarith,ha,hK,
    fun _ hz => ⟨hRclosure (subset_closure (hKQ hz).1),by linarith [(hKQ hz).2.1],by linarith [(hKQ hz).2.2]⟩⟩
  have hwhole := (hstab dL rfl rfl rfl hL₀ (by linarith)).1
  have hbound : PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ :=
    hwhole.trans_le hmonobig
  exact ⟨hbound, ENNReal.toReal_mono hfin.ne hbound⟩
/-- Apply the compact-continuity input at the nested ball-reference site. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_domain_capacity_compact_continuity_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hR : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall R₁)
    (hb : b₁ < b₀) (hbc : b₀ < c₀) (hc : c₀ < c₁) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀) :
    let d₀ : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
    let d₁ : PParabolic.CapacityDatum n := ⟨R₁,b₁,c₁,a,K,hR₁,hb.trans (hbc.trans hc),ha,hK,
      fun _ hz => ⟨hR (subset_closure (hKQ hz).1),hb.trans (hKQ hz).2.1,(hKQ hz).2.2.trans hc⟩⟩
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal := by
  have h := PParabolic.Boundary.Internal.Legacy.Necessity.capacity_domain_monotonicity_parent_source hn p hp R₀ R₁ b₀ c₀ b₁ c₁ a
    hR₀ hR₁ hR hb hbc hc ha K hK hKQ
  exact ⟨h.1,h.2.1⟩

end Wiener.Necessity
