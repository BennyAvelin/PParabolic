/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
namespace Wiener.Necessity

/-- The literal source beta lies strictly between zero and one, so the
principal weight is negative and the positive regularization controls it. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_flux_beta_range (p : PParabolic.Exponent) (hp : 2 < p.val) :
    0 < (p.val-2)/(2*(p.val-1)) ∧ (p.val-2)/(2*(p.val-1)) < 1 ∧
      0 < 1/(2*(p.val-1)) ∧
      (p.val-2)/(2*(p.val-1))-1 = -p.val/(2*(p.val-1)) := by
  have hd : 0 < 2*(p.val-1) := by linarith
  refine ⟨div_pos (by linarith) hd,?_,div_pos zero_lt_one hd,?_⟩
  · apply (div_lt_one hd).mpr
    linarith only [p.pos]
  · have hp1 : p.val-1 ≠ 0 := by linarith
    field_simp [hp1]
    ring
end Wiener.Necessity
