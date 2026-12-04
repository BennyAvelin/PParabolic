/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsPHarmonic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic.Elliptic

/-- Elliptic `p`-superharmonicity by comparison on relatively compact open sets.

Source (manuscript, `sec:g-rough-sec`), using Kilpeläinen–Malý, §2, and
Heinonen–Kilpeläinen–Martio, Chapter 7. -/
def IsPSuperharmonic {n : ℕ} (p : Exponent) (D : Set (Space n)) (_hD : IsOpen D)
    (v : Space n → EReal) : Prop :=
  LowerSemicontinuousOn v D ∧
    (∀ x ∈ D, v x ≠ ⊥) ∧
    (∀ x ∈ D, ∃ y ∈ connectedComponentIn D x, v y < ⊤) ∧
    ∀ (V : Set (Space n)) (hV : IsOpen V), IsCompact (closure V) → closure V ⊆ D →
      ∀ u : Space n → ℝ, ContinuousOn u (closure V) → IsPHarmonic p V hV u →
        (∀ x ∈ frontier V, (u x : EReal) ≤ v x) →
        ∀ x ∈ V, (u x : EReal) ≤ v x

end PParabolic.Elliptic
