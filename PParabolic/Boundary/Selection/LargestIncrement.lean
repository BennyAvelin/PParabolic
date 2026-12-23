/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! Largest-increment greedy selection on finite index sets and the charging of discarded indices (proof of `lem:selection`). -/

public section
namespace Wiener.Selection

/-- In the proof of `lem:selection`, pick a largest remaining increment and discard its related
indices. Each earlier pick leaves the later picks available, and each original index is covered
by a selected index with at least its increment. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.largest_increment_greedy
    (F : Finset ℕ) (q : ℕ → ℝ) (D : ℕ → ℕ → Prop) (hD : ∀ j, D j j) :
    ∃ S : Finset ℕ, S ⊆ F ∧
      (∀ j ∈ S, ∀ i ∈ S, i ≠ j → (¬ D j i ∧ q i ≤ q j) ∨ (¬ D i j ∧ q j ≤ q i)) ∧
      (∀ k ∈ F, ∃ j ∈ S, D j k ∧ q k ≤ q j) := by
  classical
  revert F
  apply Finset.strongInduction
  intro R ih
  by_cases hR : R.Nonempty
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image R q hR
    let remaining := R.filter (fun i => ¬ D j i)
    have hproper : remaining ⊂ R :=
      Finset.filter_ssubset.mpr ⟨j, hj, fun h => h (hD j)⟩
    obtain ⟨T, hT, hpair, hcover⟩ := ih remaining hproper
    have hretained : ∀ i ∈ T, ¬ D j i ∧ q i ≤ q j := by
      intro i hi
      obtain ⟨hiR, hiD⟩ := Finset.mem_filter.mp (hT hi)
      exact ⟨hiD, hmax i hiR⟩
    refine ⟨insert j T, Finset.insert_subset_iff.mpr ⟨hj, hT.trans hproper.subset⟩, ?_, ?_⟩
    · intro a ha b hb hba
      rcases Finset.mem_insert.mp ha with haj | haT
      · subst a
        rcases Finset.mem_insert.mp hb with hbj | hbT
        · exact (hba hbj).elim
        · exact Or.inl (hretained b hbT)
      · rcases Finset.mem_insert.mp hb with hbj | hbT
        · subst b
          exact Or.inr (hretained a haT)
        · exact hpair a haT b hbT hba
    · intro k hk
      by_cases hdiscard : D j k
      · exact ⟨j, Finset.mem_insert_self _ _, hdiscard, hmax k hk⟩
      · obtain ⟨i, hi, hiD, hiq⟩ := hcover k (Finset.mem_filter.mpr ⟨hk, hdiscard⟩)
        exact ⟨i, Finset.mem_insert_of_mem hi, hiD, hiq⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
    exact ⟨∅, Finset.empty_subset _, fun _ hj => (Finset.notMem_empty _ hj).elim,
      fun _ hk => (Finset.notMem_empty _ hk).elim⟩

open scoped BigOperators

/-- The at most `2m - 1` indices within distance `m` of `j`, each with increment at most `w`, carry at most
`(2m - 1) w` (proof of `lem:selection`). -/
theorem _root_.PParabolic.Boundary.Internal.Selection.near_index_sum_le (D : Finset ℕ) (q : ℕ → ℝ) (j m : ℕ)
    (hm : 0 < m) (w : ℝ) (hnear : ∀ k ∈ D, k < j + m ∧ j < k + m) (hq : ∀ k ∈ D, q k ≤ w) (hw : 0 ≤ w) :
    (∑ k ∈ D, q k) ≤ (2 * (m : ℝ) - 1) * w := by
  have hsubset : D ⊆ Finset.Ico (j + 1 - m) (j + m) := by
    intro k hk
    obtain ⟨hupper, hlower⟩ := hnear k hk
    exact Finset.mem_Ico.mpr ⟨by omega, hupper⟩
  have hcard : D.card ≤ 2 * m - 1 := by
    calc
      D.card ≤ (Finset.Ico (j + 1 - m) (j + m)).card := Finset.card_le_card hsubset
      _ = j + m - (j + 1 - m) := Nat.card_Ico _ _
      _ ≤ 2 * m - 1 := by omega
  have hcard_real : (D.card : ℝ) ≤ 2 * (m : ℝ) - 1 := by
    have hmul : 1 ≤ 2 * m := by omega
    simpa only [Nat.cast_sub hmul, Nat.cast_mul, Nat.cast_two, Nat.cast_one] using
      (Nat.cast_le.mpr hcard : (D.card : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ))
  calc
    (∑ k ∈ D, q k) ≤ (D.card : ℝ) * w := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul D q w hq
    _ ≤ (2 * (m : ℝ) - 1) * w := mul_le_mul_of_nonneg_right hcard_real hw

/-- If every index is covered by a selected index and every block charged to a selected `j` carries at most
`c q_j`, then the total is at most `c` times the selected total (proof of `lem:selection`). -/
theorem _root_.PParabolic.Boundary.Internal.Selection.block_charging (F S : Finset ℕ) (q : ℕ → ℝ)
    (P : ℕ → ℕ → Prop) (c : ℝ)
    (hcover : ∀ k ∈ F, ∃ j ∈ S, P j k)
    (hblock : ∀ j ∈ S, ∀ D ⊆ F, (∀ k ∈ D, P j k) → (∑ k ∈ D, q k) ≤ c * q j) :
    (∑ k ∈ F, q k) ≤ c * ∑ j ∈ S, q j := by
  classical
  let A (k : ℕ) : ℕ := if hk : k ∈ F then (hcover k hk).choose else 0
  have hA (k : ℕ) (hk : k ∈ F) : A k ∈ S ∧ P (A k) k := by
    simpa only [A, dif_pos hk] using (hcover k hk).choose_spec
  calc
    (∑ k ∈ F, q k) = ∑ j ∈ S, ∑ k ∈ F with A k = j, q k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (hA k hk).1) q).symm
    _ ≤ ∑ j ∈ S, c * q j := by
      apply Finset.sum_le_sum
      intro j hj
      apply hblock j hj _ (Finset.filter_subset _ _)
      intro k hk
      obtain ⟨hkF, hkj⟩ := Finset.mem_filter.mp hk
      exact hkj ▸ (hA k hkF).2
    _ = c * ∑ j ∈ S, q j := (Finset.mul_sum _ _ _).symm

end Wiener.Selection
