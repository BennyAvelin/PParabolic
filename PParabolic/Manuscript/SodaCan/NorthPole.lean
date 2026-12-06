-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IsTraditionalBarrier
public import PParabolic.Perron.API.IsRegularBoundaryPoint
import PParabolic.Manuscript.SodaCan.Provider.NorthPole

/-! An irregular north pole of an exterior Euclidean space-time ball. -/

public section

open Set

namespace PParabolic.Manuscript.SodaCan

/-- Corollary 1.4 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `cor:north-pole`, main.tex:293-298. -/
theorem exists_irregular_northPole {n : ℕ} (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ (Θ : Set (Space n × ℝ)) (ζ : frontier Θ),
      IsOpen Θ ∧ IsConnected Θ ∧ Bornology.IsBounded Θ ∧
      ¬ IsRegularBoundaryPoint p Θ ζ ∧
      (∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ζ w) ∧
      ∃ (c : Space n × ℝ) (r : ℝ),
        0 < r ∧ (ζ : Space n × ℝ) = (c.1, c.2 + r) ∧
        {z : Space n × ℝ | spatialLength (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ r ^ 2}
          ⊆ Θᶜ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.SodaCan.exists_irregular_northPole (hpn := hpn) (hp := hp) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Manuscript.SodaCan
-- FROZEN_ANCHOR_SUFFIX_END
