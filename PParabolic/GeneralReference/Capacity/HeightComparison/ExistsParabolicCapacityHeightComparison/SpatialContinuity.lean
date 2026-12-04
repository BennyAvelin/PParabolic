/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.BoxContact
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.BalayageOrder

/-! Spatial continuity away from the finite family of source bottom times. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem c3_gend_continuous_at_height_contact {n : ℕ}
    (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ)
    (hsuper : IsSuperparabolic p (GeneralReference.continuation d.domain d.bottom)
      (fun z => (u z : EReal)))
    (hupper : ∀ z ∈ GeneralReference.continuation d.domain d.bottom, u z ≤ d.height)
    (z : Space n × ℝ) (hz : z ∈ GeneralReference.continuation d.domain d.bottom)
    (hcontact : u z = d.height) : ContinuousAt u z :=
  PParabolic.GeneralReference.continuousAt_of_eq_height p d u hsuper hupper z hz hcontact

/-- The fixed general-reference compact potential has a continuous spatial slice at every future time away from the
finite family of source bottom times. -/
theorem spatial_continuity_off_bottoms {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))) :
    ∃ P : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        (P z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z) ∧
      ∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) →
        ContinuousOn (fun x => P (x,t)) d.domain.carrier := by
  classical
  let U := GeneralReference.continuation d.domain d.bottom
  let ψ := GeneralReference.compactObstacle d
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have htsupport : tsupport ψ.function = d.compactSet := by
    have hfunctionSupport : Function.support ψ.function = d.compactSet := by
      ext z
      by_cases hz : z ∈ d.compactSet
      · simp [Function.support, ψ, GeneralReference.compactObstacle, hz, d.height_pos.ne']
      · simp [Function.support, ψ, GeneralReference.compactObstacle, hz]
    change closure (Function.support ψ.function) = _
    rw [hfunctionSupport]
    exact closure_eq_iff_isClosed.mpr d.isCompact.isClosed
  obtain ⟨u, hu, hsuper, _hweak, _hnonneg, hbound, _hzero, _hstrip, hpara⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp) d.domain
      d.bottom ψ
  have hψbound : ∀ z, ψ.function z ≤ d.height := by
    intro z
    by_cases hz : z ∈ d.compactSet
    · simp [ψ, GeneralReference.compactObstacle, hz]
    · simp [ψ, GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hupper : ∀ z ∈ U, u z ≤ d.height := hbound d.height hψbound
  have hsubset : U \ d.compactSet ⊆ U \ tsupport ψ.function := by
    intro z hz
    exact ⟨hz.1, by simpa [htsupport] using hz.2⟩
  have hoffOpen : IsOpen (U \ d.compactSet) := hU.sdiff d.isCompact.isClosed
  have hoff : ContinuousOn u (U \ d.compactSet) := hpara.1.mono hsubset
  obtain ⟨hcontact, _htube, _hslice⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.box_contact hn p hp d lo hi s T
      hInterior hst hK
  have hsub (j : Fin N) :
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))
        ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact Set.mem_iUnion.mpr ⟨j, hz⟩
  refine ⟨u, hu, ?_⟩
  intro t ht hnot
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hzU : (x,t) ∈ U := ⟨hx, ht⟩
  have hAt : ContinuousAt u (x,t) := by
    by_cases hzK : (x,t) ∈ d.compactSet
    · have hzK' : (x,t) ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)) := by
        simpa only [← hK] using hzK
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzK'
      have htime : t ∈ Ioc (s j) (T j) :=
        ⟨lt_of_le_of_ne hj.2.1 (Ne.symm (hnot j)), hj.2.2⟩
      have hval := hcontact j ⟨(x,t), hzU⟩ ⟨hj.1, htime⟩
      have hreal : u (x,t) = d.height := EReal.coe_injective ((hu ⟨(x,t), hzU⟩).trans hval)
      exact c3_gend_continuous_at_height_contact p d u hsuper hupper
        (x,t) hzU hreal
    · exact (hoff (x,t) ⟨hzU, hzK⟩).continuousAt (hoffOpen.mem_nhds ⟨hzU, hzK⟩)
  exact hAt.comp (x := x) (continuous_id.prodMk continuous_const).continuousAt

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
