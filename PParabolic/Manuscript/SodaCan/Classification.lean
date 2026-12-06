-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.SodaCan.Irregular
public import PParabolic.Perron.API.IsRegularBoundaryPoint
import PParabolic.Manuscript.SodaCan.Provider.Classification

/-! The soda-can regularity classification in arXiv:2610.06497v1. -/

public section

open Set

namespace PParabolic.Manuscript.SodaCan

/-- Theorem 1.1 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `thm:classification`, main.tex:253-263. -/
theorem classification {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    let pStar : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ↔
        (p.val < pStar ∧ p.val < l) ∨
        (pStar ≤ p.val ∧ p.val < (n : ℝ) ∧ p.val ≤ l) ∨
        (n : ℝ) ≤ p.val :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.SodaCan.classification (hθ := hθ) (hl := hl) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Manuscript.SodaCan
-- FROZEN_ANCHOR_SUFFIX_END
