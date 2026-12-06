/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.SodaCan.Irregular
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Comparator challenge declarations for SodaCanClassification. -/

@[expose] public section

namespace PParabolic.Comparator.SodaCanClassification
end PParabolic.Comparator.SodaCanClassification

namespace PParabolic.Manuscript.SodaCan

section challenge_001

open Set

open PParabolic.Manuscript.SodaCan

theorem _root_.PParabolic.Comparator.SodaCanClassification.classification {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    let pStar : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ↔
        (p.val < pStar ∧ p.val < l) ∨
        (pStar ≤ p.val ∧ p.val < (n : ℝ) ∧ p.val ≤ l) ∨
        (n : ℝ) ≤ p.val := by sorry

end challenge_001

end PParabolic.Manuscript.SodaCan

namespace PParabolic.Comparator.SodaCanClassification

end PParabolic.Comparator.SodaCanClassification
