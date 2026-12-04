/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.Continuation

/-! Basic geometric properties of reference-domain continuations. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace PParabolic.GeneralReference

/-- A compact subset of a reference continuation lies in a finite cylinder with the same base. -/
theorem exists_subset_spaceTimeCylinder_of_isCompact {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKU : K ⊆ PParabolic.GeneralReference.continuation D b) :
    ∃ top : ℝ, b < top ∧ K ⊆ PParabolic.spaceTimeCylinder D.carrier b top := by
  let times := Prod.snd '' K
  have htimes : IsCompact times := hK.image continuous_snd
  obtain ⟨M, hM⟩ := htimes.bddAbove
  let top := max M (b + 1) + 1
  have hbtop : b < top := by
    dsimp [top]
    have hle := le_max_right M (b + 1)
    linarith
  refine ⟨top, hbtop, ?_⟩
  intro z hz
  have hzU := hKU hz
  have hzM : z.2 ≤ M := hM ⟨z, hz, rfl⟩
  have hzTop : z.2 < top := by
    dsimp [top]
    have hle := le_max_left M (b + 1)
    linarith
  exact ⟨hzU.1, ⟨hzU.2, hzTop⟩⟩

/-- The continuation of any reference domain is open. -/
theorem isOpen_continuation {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b : ℝ) : IsOpen (PParabolic.GeneralReference.continuation D b) := by
  change IsOpen (D.carrier ×ˢ Ioi b)
  exact D.geometry.1.prod isOpen_Ioi

end PParabolic.GeneralReference
