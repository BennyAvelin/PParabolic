/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CapacitaryPotential
import PParabolic.GeneralReference.ContinuationPotential
public import Mathlib.Data.EReal.Basic

import PParabolic.Capacity.Capacity.CompactFormulaRestriction
import PParabolic.GeneralReference.Continuation.ContinuationPotentialMonoReference

/-! Monotonicity of capacitary potentials under reference restriction. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped ENNReal Topology

namespace PParabolic.GeneralReference

/-- Matching finite reference potentials are
ordered at every common cylinder point when their open continuations are nested. -/
theorem capacitaryPotential_mono_reference {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (hU : continuation d.domain d.bottom ⊆ continuation e.domain e.bottom)
    (z : Space n × ℝ)
    (hzD : z ∈ cylinder d.toReferenceCylinder)
    (hzE : z ∈ cylinder e.toReferenceCylinder) :
    (↑(capacitaryPotential hn p hp d ⟨z, hzD⟩) : EReal) ≤
      (↑(capacitaryPotential hn p hp e ⟨z, hzE⟩) : EReal) := by
  change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2 ∧ z.2 < d.top at hzD
  change z.1 ∈ e.domain.carrier ∧ e.bottom < z.2 ∧ z.2 < e.top at hzE
  have hzDcont : z ∈ continuation d.domain d.bottom := by
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioi d.bottom
    exact ⟨hzD.1, hzD.2.1⟩
  have hzEcont : z ∈ continuation e.domain e.bottom := by
    change z.1 ∈ e.domain.carrier ∧ z.2 ∈ Ioi e.bottom
    exact ⟨hzE.1, hzE.2.1⟩
  let zD : continuation d.domain d.bottom := ⟨z, hzDcont⟩
  let zE : continuation e.domain e.bottom := ⟨z, hzEcont⟩
  have hmono :=
    continuationPotential_mono_reference hn p hp d e hK ha hU zD
  have hzEeq :
      (⟨zD.val, hU zD.property⟩ : continuation e.domain e.bottom) = zE := by
    apply Subtype.ext
    rfl
  have hmono' :
      continuationPotential hn p hp d zD ≤ continuationPotential hn p hp e zE := by
    simpa only [hzEeq] using hmono
  have hrestrictD := capacitaryPotential_eq_continuationPotential_on_cylinder hn p hp d
  have hcapD :
      capacitaryPotential hn p hp d ⟨z, hzD⟩ = continuationPotential hn p hp d zD := by
    simpa only [zD] using hrestrictD ⟨z, hzD⟩
  have hrestrictE := capacitaryPotential_eq_continuationPotential_on_cylinder hn p hp e
  have hcapE :
      capacitaryPotential hn p hp e ⟨z, hzE⟩ = continuationPotential hn p hp e zE := by
    simpa only [zE] using hrestrictE ⟨z, hzE⟩
  rw [hcapD, hcapE]
  exact EReal.coe_le_coe_iff.mpr hmono'

end PParabolic.GeneralReference

end
