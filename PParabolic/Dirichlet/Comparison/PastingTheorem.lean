/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.PastingParentComposition
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Wiener

/-- The source pasting proposition for the literal pasted minimum. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_superparabolic_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U G : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hG : IsOpen G) (hGU : G ⊆ U)
    (v w : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSuperparabolic p U v)
    (hw : PParabolic.IsSuperparabolic p G w)
    (hV : LowerSemicontinuousOn (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w) U) :
    PParabolic.IsSuperparabolic p U (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w) := by
  have hstep := PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step hn p hp U G hU hG hGU v w hv hw hV
  have hparent := (PParabolic.Dirichlet.Internal.Comparison.pasting_parent_comparison_source hn p hp U G hU hG hGU).1 v w hv hw hV
  refine ⟨hV, hstep.1, hstep.2.2.2.1, ?_⟩
  intro lo hi s t hlohi hst hbox h hcont hpara hbd z hz
  exact (hparent lo hi s t hlohi hst hbox h hcont hpara hbd).2.2.2 z hz

end Wiener.Comparison
