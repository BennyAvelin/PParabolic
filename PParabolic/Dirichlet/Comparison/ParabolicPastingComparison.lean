/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.Pasting
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison

/-- Assuming `hv` and `hw` are superparabolic, `hV` gives lower
semicontinuity of their pasted minimum, and `hbd` orders the continuous
p-parabolic function on the box boundary, that function is below `w` on the
intersection of the box with `G`. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.pasting_e1_use_site_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U G : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hG : IsOpen G) (hGU : G ⊆ U)
    (v w : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSuperparabolic p U v)
    (hw : PParabolic.IsSuperparabolic p G w)
    (hV : LowerSemicontinuousOn (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w) U)
    (lo hi : PParabolic.Space n) (s t : ℝ) (hlohi : ∀ i, lo i < hi i) (hst : s < t)
    (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)))
    (hpara : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
      (h z : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z) :
    ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G, (h z : EReal) ≤ w z := by
  have hstep := PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step hn p hp U G hU hG hGU v w hv hw hV
  exact (hstep.2.2.2.2 lo hi s t hlohi hst hbox h hcont hpara hbd).2

end Wiener.Comparison
