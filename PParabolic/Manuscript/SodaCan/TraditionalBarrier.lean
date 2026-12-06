-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IsTraditionalBarrier
public import PParabolic.Examples.SodaCan.Irregular
import PParabolic.Manuscript.SodaCan.Provider.TraditionalBarrier

/-! Traditional barriers for soda-can domains in arXiv:2610.06497v1. -/

public section

open Set

namespace PParabolic.Manuscript.SodaCan

/-- Theorem 1.2 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `thm:traditional-barrier`, main.tex:273-276. -/
theorem exists_traditionalBarrier {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      ∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ⟨0, h0⟩ w :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.SodaCan.exists_traditionalBarrier (hθ := hθ) (hl := hl) (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Manuscript.SodaCan
-- FROZEN_ANCHOR_SUFFIX_END
