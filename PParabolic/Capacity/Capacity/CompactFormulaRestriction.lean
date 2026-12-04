/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation

import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.Supersolutions.ConstantFutureExtension

/-! Restriction formulas for compact obstacles and their continuations. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped Topology

namespace PParabolic.GeneralReference

/-- On the finite reference cylinder, the capacitary and continuation potentials are
the same fixed real-valued function. -/
theorem capacitaryPotential_eq_continuationPotential_on_cylinder
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    ∀ z : PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
      PParabolic.GeneralReference.capacitaryPotential hn p hp d z =
        PParabolic.GeneralReference.continuationPotential hn p hp d
          ⟨z.val, z.property.1, z.property.2.1⟩ := by
  have hcont :=
    (PParabolic.GeneralReference.continuationPotential_characterization
      hn p hp d (PParabolic.GeneralReference.continuationPotential hn p hp d)).mpr
      rfl
  let v : PParabolic.GeneralReference.cylinder d.toReferenceCylinder → ℝ :=
    fun z => PParabolic.GeneralReference.continuationPotential hn p hp d
      ⟨z.val, z.property.1, z.property.2.1⟩
  have hv : ∀ z : PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
      (v z : EReal) =
        PParabolic.GeneralReference.balayage p d.domain d.bottom
          (PParabolic.GeneralReference.compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩ := by
    intro z
    exact hcont ⟨z.val, z.property.1, z.property.2.1⟩
  have hEq :=
    (PParabolic.GeneralReference.capacitaryPotential_characterization
      hn p hp d v).mp hv
  intro z
  simpa [v] using (congrFun hEq z).symm

/-- The compact set is the topological support of the obstacle, the part of the
cylinder above `d.top` lies in its complement within the continuation, and the
same `balayage_properties` witness is p-parabolic on both regions. -/
theorem compactObstacle_support_and_continuation_tail {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    tsupport (PParabolic.GeneralReference.compactObstacle d).function = d.compactSet ∧
    (d.domain.carrier ×ˢ Ioi d.top) ⊆
      PParabolic.GeneralReference.continuation d.domain d.bottom \ d.compactSet ∧
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation d.domain d.bottom,
        (u z.val : EReal) =
          PParabolic.GeneralReference.balayage p d.domain d.bottom
            (PParabolic.GeneralReference.compactObstacle d) z) ∧
      PParabolic.IsSuperparabolic p
        (PParabolic.GeneralReference.continuation d.domain d.bottom)
        (fun z => (u z : EReal)) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.GeneralReference.continuation d.domain d.bottom) u ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation d.domain d.bottom, 0 ≤ u z) ∧
      (∀ a : ℝ,
        (∀ z : PParabolic.Space n × ℝ,
          (PParabolic.GeneralReference.compactObstacle d).function z ≤ a) →
        ∀ z ∈ PParabolic.GeneralReference.continuation d.domain d.bottom, u z ≤ a) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p d.domain d.bottom u ∧
      (∃ ε : ℝ, 0 < ε ∧
        ∀ z ∈ PParabolic.spaceTimeCylinder d.domain.carrier d.bottom (d.bottom + ε),
          u z = 0) ∧
      PParabolic.IsPParabolic p
        (PParabolic.GeneralReference.continuation d.domain d.bottom \
          tsupport (PParabolic.GeneralReference.compactObstacle d).function) u ∧
      PParabolic.IsPParabolic p
        (PParabolic.GeneralReference.continuation d.domain d.bottom \ d.compactSet) u ∧
      PParabolic.IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) u := by
  have hfunctionSupport :
      Function.support (PParabolic.GeneralReference.compactObstacle d).function = d.compactSet := by
    ext z
    by_cases hz : z ∈ d.compactSet
    · simp [Function.support, PParabolic.GeneralReference.compactObstacle,
        hz, d.height_pos.ne']
    · simp [Function.support, PParabolic.GeneralReference.compactObstacle,
        hz]
  have htsupport :
      tsupport (PParabolic.GeneralReference.compactObstacle d).function = d.compactSet := by
    change closure (Function.support (PParabolic.GeneralReference.compactObstacle d).function) = _
    rw [hfunctionSupport]
    exact closure_eq_iff_isClosed.mpr d.isCompact.isClosed
  have htailSubset :
      (d.domain.carrier ×ˢ Ioi d.top) ⊆
        PParabolic.GeneralReference.continuation d.domain d.bottom \ d.compactSet := by
    rintro ⟨x, t⟩ ⟨hx, htop⟩
    refine ⟨⟨hx, d.bottom_lt_top.trans htop⟩, ?_⟩
    intro hK
    have hbox := d.subset hK
    change x ∈ d.domain.carrier ∧ d.bottom < t ∧ t < d.top at hbox
    exact (not_lt_of_ge htop.le) hbox.2.2
  refine ⟨htsupport, htailSubset, ?_⟩
  obtain ⟨u, hu, hsuper, hweak, hnonnegSubtype, hbound, hzero, hstrip, hoff⟩ :=
    PParabolic.GeneralReference.balayage_properties hn p hp d.domain d.bottom
      (PParabolic.GeneralReference.compactObstacle d)
  have hoffK :
      PParabolic.IsPParabolic p
        (PParabolic.GeneralReference.continuation d.domain d.bottom \ d.compactSet) u := by
    apply PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open
      p (PParabolic.GeneralReference.continuation d.domain d.bottom \
        tsupport (PParabolic.GeneralReference.compactObstacle d).function)
      (PParabolic.GeneralReference.continuation d.domain d.bottom \ d.compactSet)
      ?_ u hoff
    intro z hz
    exact ⟨hz.1, fun hzK => hz.2 (htsupport.symm ▸ hzK)⟩
  have htail :
      PParabolic.IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) u := by
    apply PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open
      p (PParabolic.GeneralReference.continuation d.domain d.bottom \ d.compactSet)
      (d.domain.carrier ×ˢ Ioi d.top) htailSubset u hoffK
  exact ⟨u, hu, hsuper, hweak, hnonnegSubtype, hbound, hzero,
    hstrip, hoff, hoffK, htail⟩

end PParabolic.GeneralReference

end
