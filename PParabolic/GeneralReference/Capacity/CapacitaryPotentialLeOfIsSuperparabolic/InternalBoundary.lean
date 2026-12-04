/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
public import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof

/-! Proof-specific internal-boundary limit estimates for
`capacitaryPotential_le_of_isSuperparabolic`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic

/-- (manuscript, `lem:local-majorant-comparison`):
choose one real representative of the finite-reference capacitary potential,
retain its continuation identity, bounds, and off-obstacle parabolicity, and
prove the internal-boundary limit chain for every admissible majorant. -/
theorem internal_boundary_limits {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n)
    (w : Space n × ℝ → EReal)
    (hw : IsSuperparabolic p (GeneralReference.cylinder d.toReferenceCylinder) w)
    (_hw0 : ∀ z ∈ GeneralReference.cylinder d.toReferenceCylinder,
      (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∃ P : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
        P z.val = GeneralReference.capacitaryPotential hn p hp d z) ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        P z.val = GeneralReference.continuationPotential hn p hp d z) ∧
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        0 ≤ P z ∧ P z ≤ d.height) ∧
      IsPParabolic p (GeneralReference.continuation d.domain d.bottom \ d.compactSet) P ∧
      ∀ z ∈ frontier (GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet),
        z ∈ d.compactSet →
          Filter.limsup (fun y => (P y : EReal))
              (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z) ≤
            (d.height : EReal) ∧
          (d.height : EReal) ≤ w z ∧
          w z ≤ Filter.liminf w
            (𝓝[GeneralReference.cylinder d.toReferenceCylinder \ d.compactSet] z) := by
  obtain ⟨hcap, P, hcont, _hzero, hbounds, hoff, _htop⟩ :=
    PParabolic.Internal.TierC.capacitaryPotential_restriction_and_continuation hn p hp d
  let Q : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  let O : Set (Space n × ℝ) := Q \ d.compactSet
  have hOcont : O ⊆ GeneralReference.continuation d.domain d.bottom \ d.compactSet := by
    intro z hz
    change z ∈ Q ∧ z ∉ d.compactSet at hz
    rcases hz with ⟨hzQ, hzK⟩
    refine ⟨?_, hzK⟩
    change z ∈ d.domain.carrier ×ˢ Set.Ioi d.bottom
    change z ∈ d.domain.carrier ×ˢ Set.Ioo d.bottom d.top at hzQ
    exact ⟨hzQ.1, hzQ.2.1⟩
  have hboundary : ∀ z ∈ frontier O, z ∈ d.compactSet →
      Filter.limsup (fun y => (P y : EReal)) (𝓝[O] z) ≤ (d.height : EReal) ∧
        (d.height : EReal) ≤ w z ∧ w z ≤ Filter.liminf w (𝓝[O] z) := by
    intro z _hzfront hzK
    have hzQ : z ∈ Q := d.subset hzK
    have hWlsc : LowerSemicontinuousWithinAt w O z :=
      (hw.1 z hzQ).mono (show O ⊆ Q from sdiff_subset)
    have hPupper : ∀ᶠ y in 𝓝[O] z, (P y : EReal) ≤ (d.height : EReal) := by
      filter_upwards [eventually_mem_nhdsWithin] with y hy
      exact EReal.coe_le_coe_iff.mpr (hbounds y (hOcont hy).1).2
    have hlimP : Filter.limsup (fun y => (P y : EReal)) (𝓝[O] z) ≤
        (d.height : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hPupper
    exact ⟨hlimP, hwa z hzK,
      lowerSemicontinuousWithinAt_iff_le_liminf.mp hWlsc⟩
  refine ⟨P, ?_, ?_, hbounds, hoff, ?_⟩
  · intro z
    exact (hcont ⟨z.val, by
      have hzQ : z.val ∈ Q := z.property
      change z.val ∈ d.domain.carrier ×ˢ Set.Ioo d.bottom d.top at hzQ
      change z.val ∈ d.domain.carrier ×ˢ Set.Ioi d.bottom
      exact ⟨hzQ.1, hzQ.2.1⟩⟩).trans (hcap z).symm
  · exact hcont
  · simpa only [Q, O] using hboundary

end PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic

end
