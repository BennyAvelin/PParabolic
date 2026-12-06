/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.API.IsTraditionalBarrier
public import PParabolic.Examples.SodaCan.Irregular
public import PParabolic.Manuscript.SodaCan.NorthPole
public import PParabolic.Manuscript.SodaCan.OneBarrier
public import PParabolic.Manuscript.SodaCan.TraditionalBarrier
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Comparator solution declarations for SodaCanBarriers. -/

@[expose] public section

namespace PParabolic.Comparator.SodaCanBarriers
end PParabolic.Comparator.SodaCanBarriers

namespace PParabolic.Manuscript.SodaCan

section solution_001

open Set

open PParabolic.Manuscript.SodaCan

theorem _root_.PParabolic.Comparator.SodaCanBarriers.exists_traditionalBarrier {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      ∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ⟨0, h0⟩ w := by
  first | exact PParabolic.Manuscript.SodaCan.exists_traditionalBarrier | (apply PParabolic.Manuscript.SodaCan.exists_traditionalBarrier; all_goals assumption)

end solution_001

end PParabolic.Manuscript.SodaCan

namespace PParabolic.Comparator.SodaCanBarriers

end PParabolic.Comparator.SodaCanBarriers

namespace PParabolic.Manuscript.SodaCan

section solution_002

open Set

open PParabolic.Manuscript.SodaCan

theorem _root_.PParabolic.Comparator.SodaCanBarriers.irregular_and_has_traditionalBarrier {n : ℕ} (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) (l θ : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      ¬ IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ∧
        ∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ⟨0, h0⟩ w := by
  first | exact PParabolic.Manuscript.SodaCan.irregular_and_has_traditionalBarrier | (apply PParabolic.Manuscript.SodaCan.irregular_and_has_traditionalBarrier; all_goals assumption)

end solution_002

end PParabolic.Manuscript.SodaCan

namespace PParabolic.Comparator.SodaCanBarriers

end PParabolic.Comparator.SodaCanBarriers

namespace PParabolic.Manuscript.SodaCan

section solution_003

open Set

open PParabolic.Manuscript.SodaCan

theorem _root_.PParabolic.Comparator.SodaCanBarriers.exists_irregular_northPole {n : ℕ} (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ (Θ : Set (Space n × ℝ)) (ζ : frontier Θ),
      IsOpen Θ ∧ IsConnected Θ ∧ Bornology.IsBounded Θ ∧
      ¬ IsRegularBoundaryPoint p Θ ζ ∧
      (∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ζ w) ∧
      ∃ (c : Space n × ℝ) (r : ℝ),
        0 < r ∧ (ζ : Space n × ℝ) = (c.1, c.2 + r) ∧
        {z : Space n × ℝ | spatialLength (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ r ^ 2}
          ⊆ Θᶜ := by
  first | exact PParabolic.Manuscript.SodaCan.exists_irregular_northPole | (apply PParabolic.Manuscript.SodaCan.exists_irregular_northPole; all_goals assumption)

end solution_003

end PParabolic.Manuscript.SodaCan

namespace PParabolic.Comparator.SodaCanBarriers

end PParabolic.Comparator.SodaCanBarriers
