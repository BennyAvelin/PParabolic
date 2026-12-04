/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.ContinuationPotential

import PParabolic.GeneralReference.Capacity.CapacitaryPotentialLeOfIsSuperparabolic.InternalBoundary
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageLateralLimit.Proof
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization

/-! Proof-specific outer-boundary limit estimates for
`capacitaryPotential_le_of_isSuperparabolic`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open PParabolic.GeneralReference
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic

private theorem frontier_sdiff_outside_closed {α : Type*} [TopologicalSpace α]
    {Q K : Set α} (hK : IsClosed K) {z : α}
    (hz : z ∈ frontier (Q \ K)) (hzK : z ∉ K) : z ∈ frontier Q := by
  rw [frontier_eq_closure_inter_closure] at hz ⊢
  refine ⟨closure_mono sdiff_subset hz.1, ?_⟩
  apply mem_closure_iff.mpr
  intro V hVopen hzV
  have hKopen : IsOpen Kᶜ := hK.isOpen_compl
  obtain ⟨y, hy⟩ := (mem_closure_iff.mp hz.2) (V ∩ Kᶜ)
    (hVopen.inter hKopen) ⟨hzV, hzK⟩
  refine ⟨y, ?_⟩
  refine ⟨hy.1.1, ?_⟩
  intro hyQ
  exact hy.2 ⟨hyQ, hy.1.2⟩

private theorem zero_strip_tendsto {n : ℕ} (D : GeneralReference.ReferenceDomain n)
    (b ε : ℝ) (hε : 0 < ε) (u : Space n × ℝ → ℝ)
    (hstrip : ∀ z ∈ PParabolic.spaceTimeCylinder D.carrier b (b + ε), u z = 0)
    {z : Space n × ℝ} (hzb : z.2 = b) :
    Tendsto u (𝓝[GeneralReference.continuation D b] z) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let V : Set (Space n × ℝ) := Prod.snd ⁻¹' Iio (b + ε)
  have hVopen : IsOpen V := isOpen_Iio.preimage continuous_snd
  have hzV : z ∈ V := by
    dsimp [V]
    change z.2 < b + ε
    rw [hzb]
    linarith
  have hVnhds : V ∈ 𝓝 z := hVopen.mem_nhds hzV
  have hVwithin : ∀ᶠ y in 𝓝[GeneralReference.continuation D b] z, y ∈ V :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hVnhds
  filter_upwards [hVwithin, self_mem_nhdsWithin] with y hyV hyU
  have hyStrip : y ∈ PParabolic.spaceTimeCylinder D.carrier b (b + ε) := by
    change y.1 ∈ D.carrier ∧ y.2 ∈ Ioo b (b + ε)
    refine ⟨hyU.1, ?_⟩
    exact ⟨hyU.2, by simpa [V] using hyV⟩
  rw [hstrip y hyStrip, Real.dist_eq, sub_zero, abs_zero]
  exact hδ

private theorem transfer_real_zero_limit {n : ℕ} {U V : Set (Space n × ℝ)}
    {z : Space n × ℝ} (hVU : V ⊆ U)
    (f g : Space n × ℝ → ℝ) (heq : ∀ y ∈ V, f y = g y)
    (hlim : Tendsto g (𝓝[U] z) (𝓝 0)) :
    Tendsto (fun y => (f y : EReal)) (𝓝[V] z) (𝓝 0) := by
  have hlim' : Tendsto (fun y => (g y : EReal)) (𝓝[V] z) (𝓝 0) := by
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hlim.mono_left (nhdsWithin_mono z hVU))
  have heq' : (fun y => (f y : EReal)) =ᶠ[𝓝[V] z]
      (fun y => (g y : EReal)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact congrArg (fun r : ℝ => (r : EReal)) (heq y hy)
  exact Filter.Tendsto.congr' heq'.symm hlim'

/-- For the same representative, prove the finite and ordered boundary limits on the full frontier below the top time. (manuscript, `lem:local-majorant-comparison`) -/
theorem outer_boundary_limits {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n)
    (w : Space n × ℝ → EReal)
    (hw : IsSuperparabolic p (GeneralReference.cylinder d.toReferenceCylinder) w)
    (hw0 : ∀ z ∈ GeneralReference.cylinder d.toReferenceCylinder, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∃ P : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
        P z.val = GeneralReference.capacitaryPotential hn p hp d z) ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        P z.val = GeneralReference.continuationPotential hn p hp d z) ∧
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        0 ≤ P z ∧ P z ≤ d.height) ∧
      IsPParabolic p (GeneralReference.continuation d.domain d.bottom \ d.compactSet) P ∧
      (∀ z ∈ frontier (GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet),
        z ∈ d.compactSet →
          Filter.limsup (fun y => (P y : EReal))
              (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z) ≤
            (d.height : EReal) ∧
          (d.height : EReal) ≤ w z ∧
          w z ≤ Filter.liminf w
            (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z)) ∧
      ∀ z ∈ frontier (GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet),
        z.2 < d.top →
          (0 : EReal) ≤ Filter.liminf w
              (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z) ∧
          Filter.limsup (fun y => (P y : EReal))
              (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z) < ⊤ ∧
          Filter.limsup (fun y => (P y : EReal))
              (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z) ≤
            Filter.liminf w
              (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z) := by
  obtain ⟨P, hcap, hcont, hbounds, hpara, hinner⟩ :=
    PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic.internal_boundary_limits hn p hp d w hw hw0 hwa
  let Q : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  let O : Set (Space n × ℝ) := Q \ d.compactSet
  have hOcont : O ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    rcases hz with ⟨hzQ, _hzK⟩
    change z ∈ d.domain.carrier ×ˢ Ioo d.bottom d.top at hzQ
    change z ∈ d.domain.carrier ×ˢ Ioi d.bottom
    exact ⟨hzQ.1, hzQ.2.1⟩
  have hRecipe (z : Q) :
      (GeneralReference.capacitaryPotential hn p hp d z : EReal) =
        GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩ := by
    exact (GeneralReference.capacitaryPotential_characterization hn p hp d
      (GeneralReference.capacitaryPotential hn p hp d)).mpr rfl z
  obtain ⟨u, hu, _hsuper, _hweak, _hnonneg, _hbound, _hzero,
      ⟨ε, hε, hstrip⟩, _hpara⟩ :=
    balayage_properties hn p hp d.domain d.bottom (GeneralReference.compactObstacle d)
  obtain ⟨uLat, huLat, hLat⟩ :=
    balayage_lateral_limit hn p hp d.domain d.bottom (GeneralReference.compactObstacle d)
  have hSame (z : GeneralReference.continuation d.domain d.bottom) : u z.val = uLat z.val := by
    apply EReal.coe_injective
    exact (hu z).trans (huLat z).symm
  have hP_eq_u (z : Space n × ℝ) (hz : z ∈ O) : P z = u z := by
    have hzQ : z ∈ Q := hz.1
    change z ∈ d.domain.carrier ×ˢ Ioo d.bottom d.top at hzQ
    let zQ : Q := ⟨z, hzQ⟩
    let zCont : GeneralReference.continuation d.domain d.bottom := ⟨z, ⟨hzQ.1, hzQ.2.1⟩⟩
    apply EReal.coe_injective
    calc
      (P z : EReal) = (GeneralReference.capacitaryPotential hn p hp d zQ : EReal) :=
        congrArg (fun r : ℝ => (r : EReal)) (hcap zQ)
      _ = GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d) zCont := by
        simpa [zQ, zCont, Q] using hRecipe zQ
      _ = (u z : EReal) := (hu zCont).symm
  have hInnerBoundary := hinner
  refine ⟨P, hcap, hcont, hbounds, hpara, hInnerBoundary, ?_⟩
  intro z hzFront hzTop
  by_cases hzK : z ∈ d.compactSet
  · rcases hInnerBoundary z hzFront hzK with ⟨hP, hW, hWlim⟩
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans (EReal.coe_le_coe_iff.mpr d.height_pos.le) (hW.trans hWlim)
    · exact lt_of_le_of_lt hP (EReal.coe_lt_top d.height)
    · exact hP.trans (hW.trans hWlim)
  · have hzQFront : z ∈ frontier Q := by
      apply frontier_sdiff_outside_closed d.isCompact.isClosed
      · simpa [Q, O] using hzFront
      · exact hzK
    have hQopen : IsOpen Q := by
      change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
      exact d.domain.geometry.1.prod isOpen_Ioo
    have hzQFrontierParts :
        z ∈ closure (d.domain.carrier ×ˢ Ioo d.bottom d.top) ∧
          z ∈ closure (d.domain.carrier ×ˢ Ioo d.bottom d.top)ᶜ := by
      rw [frontier_eq_closure_inter_closure] at hzQFront
      simpa only [Q, GeneralReference.cylinder, PParabolic.spaceTimeCylinder, mem_inter_iff] using hzQFront
    have hzProductClosure :
        z ∈ closure (d.domain.carrier ×ˢ Ioo d.bottom d.top) := by
      exact hzQFrontierParts.1
    rw [closure_prod_eq, closure_Ioo d.bottom_lt_top.ne] at hzProductClosure
    have hzNotQ : z ∉ d.domain.carrier ×ˢ Ioo d.bottom d.top := by
      intro hzQ
      obtain ⟨y, hy⟩ := (mem_closure_iff.mp hzQFrontierParts.2)
        (d.domain.carrier ×ˢ Ioo d.bottom d.top)
        (d.domain.geometry.1.prod isOpen_Ioo) hzQ
      exact hy.2 hy.1
    rcases hzProductClosure with ⟨hxClosure, ht⟩
    have hPzero : Tendsto (fun y => (P y : EReal)) (𝓝[O] z) (𝓝 0) := by
      by_cases hbt : d.bottom < z.2
      · have hxD : z.1 ∉ d.domain.carrier := by
          intro hzD
          exact hzNotQ ⟨hzD, ⟨hbt, hzTop⟩⟩
        have hxFront : z.1 ∈ frontier d.domain.carrier := by
          rw [frontier_eq_closure_inter_closure]
          exact ⟨hxClosure, subset_closure hxD⟩
        have hLat' : Tendsto uLat
              (𝓝[continuation d.domain d.bottom] z) (𝓝 0) :=
            hLat z.1 hxFront z.2 hbt
        exact transfer_real_zero_limit hOcont P uLat
          (fun y hy => by
            have hyQ : y ∈ Q := hy.1
            change y ∈ d.domain.carrier ×ˢ Ioo d.bottom d.top at hyQ
            exact (hP_eq_u y hy).trans
              (hSame ⟨y, ⟨hyQ.1, hyQ.2.1⟩⟩)) hLat'
      · have hzb : z.2 = d.bottom := le_antisymm (le_of_not_gt hbt) ht.1
        have hBottom := zero_strip_tendsto d.domain d.bottom ε hε u hstrip hzb
        exact transfer_real_zero_limit hOcont P u
          (fun y hy => hP_eq_u y hy) hBottom
    have hzOclosure : z ∈ closure O := frontier_subset_closure hzFront
    have hO_neBot : (𝓝[O] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hzOclosure
    have hlimsupP : Filter.limsup (fun y => (P y : EReal)) (𝓝[O] z) = 0 :=
      @Filter.Tendsto.limsup_eq EReal _ _ _ _ (𝓝[O] z)
        (fun y => (P y : EReal)) 0 hO_neBot hPzero
    have hWnonneg : ∀ᶠ y in 𝓝[O] z, (0 : EReal) ≤ w y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hw0 y hy.1
    have hliminfW : (0 : EReal) ≤ Filter.liminf w (𝓝[O] z) :=
      Filter.le_liminf_of_le (by isBoundedDefault) hWnonneg
    refine ⟨?_, ?_, ?_⟩
    · exact hliminfW
    · rw [hlimsupP]
      exact EReal.coe_lt_top 0
    · calc
        Filter.limsup (fun y => (P y : EReal)) (𝓝[O] z) = 0 := hlimsupP
        _ ≤ Filter.liminf w (𝓝[O] z) := hliminfW

end PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic

end
