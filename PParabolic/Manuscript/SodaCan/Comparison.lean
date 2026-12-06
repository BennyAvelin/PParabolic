-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
import PParabolic.Manuscript.SodaCan.Provider.Comparison

/-! The parabolic comparison principle in arXiv:2610.06497v1. -/

public section

open Set
open scoped Topology

namespace PParabolic.Manuscript.SodaCan

/-- Proposition 2.4 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `prop:comparison`, main.tex:498-509. -/
theorem comparison_before {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : Set (Space n × ℝ)) (hΘopen : IsOpen Θ) (hΘnonempty : Θ.Nonempty)
    (hΘbounded : Bornology.IsBounded Θ) (T : ℝ)
    (u v : Space n × ℝ → EReal)
    (hu : IsSuperparabolic p Θ u) (hv : IsSubparabolic p Θ v)
    (hboundary : ∀ ξ ∈ frontier Θ, ξ.2 < T →
      Filter.limsup v (𝓝[Θ] ξ) ≠ ⊤ ∧
        Filter.limsup v (𝓝[Θ] ξ) ≤ Filter.liminf u (𝓝[Θ] ξ) ∧
        Filter.liminf u (𝓝[Θ] ξ) ≠ ⊥) :
    ∀ z ∈ Θ, z.2 < T → v z ≤ u z :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.SodaCan.comparison_before (hn := hn) (p := p) (Θ := Θ) (hΘopen := hΘopen) (hΘnonempty := hΘnonempty) (hΘbounded := hΘbounded) (T := T) (u := u) (v := v) (hu := hu) (hv := hv) (hboundary := hboundary)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Manuscript.SodaCan
-- FROZEN_ANCHOR_SUFFIX_END
