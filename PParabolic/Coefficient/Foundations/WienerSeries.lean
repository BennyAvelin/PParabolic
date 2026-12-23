/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries

/-! The positive-index convention for the three coefficient Wiener criteria. -/

public section
set_option autoImplicit false

open Filter

namespace PParabolic.Coefficient.Internal

/-- Positive paper indices enumerate the tail of a prototype sequence with index zero
removed. The equivalence allows arbitrary signs and a finite initial term. -/
theorem divergesWienerSeries_iff_tendsto_prototype
    {f : {j : ℕ // 0 < j} → ℝ} {g : ℕ → ℝ}
    (hfg : ∀ j, f j = g j.val) :
    DivergesWienerSeries f ↔
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, g j) atTop atTop := by
  have hsum (N : ℕ) :
      (∑ j ∈ Finset.range (N + 1), g j) =
        (∑ j ∈ Finset.range N, f ⟨j + 1, Nat.succ_pos j⟩) + g 0 := by
    simp only [hfg]
    exact Finset.sum_range_succ' g N
  unfold DivergesWienerSeries
  rw [← Filter.tendsto_add_atTop_iff_nat
    (f := fun N : ℕ => ∑ j ∈ Finset.range N, g j) 1]
  simp only [hsum]
  constructor
  · exact tendsto_atTop_add_const_right atTop (g 0)
  · intro h
    simpa only [add_neg_cancel_right] using tendsto_atTop_add_const_right atTop (-g 0) h

/-- The nonnegative prototype terms satisfy the original nonsummability criterion
exactly when the corresponding positive-index series diverges. -/
theorem divergesWienerSeries_iff_not_summable_prototype
    {f : {j : ℕ // 0 < j} → ℝ} {g : ℕ → ℝ}
    (hg : ∀ j, 0 ≤ g j) (hfg : ∀ j, f j = g j.val) :
    DivergesWienerSeries f ↔ ¬ Summable g :=
  (divergesWienerSeries_iff_tendsto_prototype hfg).trans
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hg).symm

end PParabolic.Coefficient.Internal
