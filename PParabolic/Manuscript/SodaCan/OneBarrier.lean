-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IsTraditionalBarrier
public import PParabolic.Examples.SodaCan.Irregular
public import PParabolic.Perron.API.IsRegularBoundaryPoint
import PParabolic.Manuscript.SodaCan.Provider.OneBarrier

/-! A traditional barrier at an irregular soda-can vertex. -/

public section

open Set

namespace PParabolic.Manuscript.SodaCan

/-- Corollary 1.3 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `cor:one-barrier`, main.tex:280-289. -/
theorem irregular_and_has_traditionalBarrier {n : ℕ} (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) (l θ : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      ¬ IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ∧
        ∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ⟨0, h0⟩ w :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.SodaCan.irregular_and_has_traditionalBarrier (hθ := hθ) (hlp := hlp) (hl := hl) (hpn := hpn) (hp := hp) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Manuscript.SodaCan
-- FROZEN_ANCHOR_SUFFIX_END
