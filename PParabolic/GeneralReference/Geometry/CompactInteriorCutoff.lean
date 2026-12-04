/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Analysis.SmoothCompactCutoff

/-! # Compact interior cutoffs

This file constructs a compact interior region and a smooth cutoff from a
uniform boundary collar estimate.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped Topology

namespace PParabolic.GeneralReference

/-- Use the time-uniform boundary collar to separate a compact interior region from the boundary,
then put a smooth plateau around that region. -/
theorem exists_compact_interior_cutoff_of_uniform_collar
    {n : ℕ} (D : ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ)
    (hcollar : ∀ η : ℝ, 0 < η → ∃ N : Set (Space n),
      IsOpen N ∧ frontier D.carrier ⊆ N ∧
        ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t → u (x, t) ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (X V : Set (Space n)) (η : Space n → ℝ),
      IsCompact X ∧ IsOpen V ∧ X ⊆ V ∧ IsCompact (closure V) ∧
      closure V ⊆ D.carrier ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧ tsupport η ⊆ D.carrier ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ closure V, η x = 1) ∧
      ∀ x ∈ D.carrier, x ∉ X → ∀ t, b < t → u (x, t) ≤ ε / 2 := by
  obtain ⟨N, hNopen, hfrontier, hsmall⟩ := hcollar (ε / 2) (half_pos hε)
  let X : Set (Space n) := closure D.carrier \ N
  have hclosureCompact : IsCompact (closure D.carrier) :=
    D.geometry.2.2.1.isCompact_closure
  have hXcompact : IsCompact X := hclosureCompact.diff hNopen
  have hXD : X ⊆ D.carrier := by
    intro x hx
    change x ∈ closure D.carrier ∧ x ∉ N at hx
    have hx' : x ∈ D.carrier ∪ frontier D.carrier := by
      rw [← closure_eq_self_union_frontier D.carrier]
      exact hx.1
    rcases hx' with hxD | hxF
    · exact hxD
    · exact False.elim (hx.2 (hfrontier hxF))
  obtain ⟨V, hVopen, hXV, hVclosureD, hVcompact⟩ :=
    exists_open_between_and_isCompact_closure hXcompact D.geometry.1 hXD
  obtain ⟨η, hηsmooth, hηcompact, hηsupport, hηrange, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hVcompact D.geometry.1 hVclosureD
  refine ⟨X, V, η, hXcompact, hVopen, hXV, hVcompact, hVclosureD,
    hηsmooth, hηcompact, hηsupport, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(hηrange x).1, (hηrange x).2⟩
  · intro x hx
    exact hηone.self_of_nhdsSet x hx
  · intro x hxD hxnotX t ht
    have hxclosure : x ∈ closure D.carrier := subset_closure hxD
    have hxN : x ∈ N := by
      by_contra hxN
      change x ∉ closure D.carrier \ N at hxnotX
      exact hxnotX ⟨hxclosure, hxN⟩
    exact hsmall x hxD hxN t ht

end PParabolic.GeneralReference
