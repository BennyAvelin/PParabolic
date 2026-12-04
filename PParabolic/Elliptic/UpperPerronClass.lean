/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsPSuperharmonic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic.Elliptic

/-- The upper elliptic Perron class on a bounded open set for extended-real
boundary data.

Source (manuscript, `sec:g-rough-sec`), using Kilpeläinen–Malý, §5.3
(p. 156), and Heinonen–Kilpeläinen–Martio, Chapter 9. -/
def upperPerronClass {n : ℕ} (p : Exponent) (D : Set (Space n)) (hD : IsOpen D)
    (_hDb : Bornology.IsBounded D) (f : frontier D → EReal) : Set (Space n → EReal) :=
  {v | IsPSuperharmonic p D hD v ∧ (∃ c : ℝ, ∀ x ∈ D, (c : EReal) ≤ v x) ∧
    ∀ y : frontier D, f y ≤ liminf v (𝓝[D] (y : Space n))}

end PParabolic.Elliptic
