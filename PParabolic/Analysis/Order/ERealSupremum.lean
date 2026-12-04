/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Data.EReal.Basic

/-! A bounded real sequence has the same supremum after coercion to `EReal`. -/

public section
open Set

namespace PParabolic.Analysis

/-- The supremum of a bounded real sequence commutes with coercion to `EReal`. -/
theorem coe_sSup_range_eq_iSup {f : ℕ → ℝ}
    (hb : BddAbove (range f)) :
    ((sSup (range f) : ℝ) : EReal) = ⨆ j, (f j : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (range f) ≤ c := by
      apply csSup_le (range_nonempty f)
      rintro y ⟨j, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun j => (f j : EReal)) j).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun j => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨j, rfl⟩)

end PParabolic.Analysis
