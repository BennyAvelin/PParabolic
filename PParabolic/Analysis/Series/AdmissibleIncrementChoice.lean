/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Series.SeriesDivergence
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection

public section
noncomputable section
open Set
open scoped BigOperators
namespace Wiener.Selection
/-- A j is the defining admissible-increment set before adjoining zero.
Only its literal domain (0,a] is used; no monotonicity in q is assumed. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.admissible_increment_selection (a : ℝ) (ha : 0 < a)
    (A : ℕ → Set ℝ) (hA : ∀ j, A j ⊆ Ioc 0 a) :
    let ω := fun j => sSup (A j ∪ {0})
    (∀ j, 0 < ω j → ∃ q ∈ A j, ω j/2 < q ∧ q ≤ ω j ∧ ω j ≤ a) ∧
    ∃ q : ℕ → ℝ,
      (∀ j, 0 < ω j → q j ∈ A j ∧ ω j/2 < q j ∧ q j ≤ ω j ∧ ω j ≤ a) ∧
      (∀ j, ω j ≤ 0 → q j = 0) ∧ (∀ j, 0 ≤ q j) ∧
      (∀ N : ℕ, (∑ j ∈ Finset.Icc 1 N, ω j) ≤ 2*∑ j ∈ Finset.Icc 1 N, q j) ∧
      (PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries ω → PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q) := by
  classical
  let ω := fun j => sSup (A j ∪ {0})
  have hb (j) : BddAbove (A j ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · exact (hA j hx).2
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hz (j) : 0 ≤ ω j := le_csSup (hb j) (Or.inr (Set.mem_singleton 0))
  have hu (j) : ω j ≤ a := by
    apply csSup_le (s := A j ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    rintro x (hx | hx)
    · exact (hA j hx).2
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hex (j) (hj : 0 < ω j) : ∃ q ∈ A j, ω j/2 < q ∧ q ≤ ω j ∧ ω j ≤ a := by
    have hhalf : ω j/2 < ω j := by linarith
    obtain ⟨q, hq, hqhalf⟩ := exists_lt_of_lt_csSup (s := A j ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩ hhalf
    have hmem : q ∈ A j := by
      rcases hq with hq | hq
      · exact hq
      · have heq : q = 0 := Set.mem_singleton_iff.mp hq
        exfalso
        linarith
    exact ⟨q, hmem, hqhalf, le_csSup (hb j) (Or.inl hmem), hu j⟩
  let q := fun j => if hj : 0 < ω j then Classical.choose (hex j hj) else 0
  have hq (j) (hj : 0 < ω j) : q j ∈ A j ∧ ω j/2 < q j ∧ q j ≤ ω j ∧ ω j ≤ a := by
    dsimp only [q]
    rw [dif_pos hj]
    exact Classical.choose_spec (hex j hj)
  have hzero (j) (hj : ω j ≤ 0) : q j = 0 := by
    exact dif_neg (not_lt.mpr hj)
  have hnonneg (j) : 0 ≤ q j := by
    by_cases hj : 0 < ω j
    · exact (hA j (hq j hj).1).1.le
    · rw [hzero j (le_of_not_gt hj)]
  have hpoint (j) : ω j ≤ 2*q j := by
    by_cases hj : 0 < ω j
    · have hh := (hq j hj).2.1
      linarith
    · rw [hzero j (le_of_not_gt hj)]
      linarith [hz j]
  have hsum (N : ℕ) : (∑ j ∈ Finset.Icc 1 N, ω j) ≤ 2*∑ j ∈ Finset.Icc 1 N, q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hpoint j)
  refine ⟨hex, q, hq, hzero, hnonneg, hsum, ?_⟩
  intro hd hbounded
  apply hd
  obtain ⟨B, hB⟩ := hbounded
  refine ⟨2*B, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact (hsum N).trans (mul_le_mul_of_nonneg_left (hB ⟨N, rfl⟩) (by norm_num))
end Wiener.Selection
