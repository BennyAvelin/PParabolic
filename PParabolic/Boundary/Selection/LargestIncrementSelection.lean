/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Selection.LargestIncrement
public import PParabolic.Analysis.Series.DyadicTail
public import PParabolic.Analysis.Series.IntrinsicPower

/-! Largest-increment selection of separated, nested indices with a uniform gain, for both exponent ranges (proof of `lem:selection`). -/

public section
namespace Wiener.Selection

open scoped BigOperators

/-- For `p > 2`, the indices discarded with a selected `j` (nearby, or earlier with `r < Λ r_j`) carry at most
`2m q_j` (proof of `lem:selection`). -/
private theorem degenerate_block_bound (p Λ : ℝ) (hp : 2 < p) (hΛ : 1 < Λ)
    (m : ℕ) (hm : 0 < m)
    (htail : Λ ^ (p / (p - 2)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (p - 2))) ≤ 1)
    (I : Finset ℕ) (q r : ℕ → ℝ) (hq : ∀ j ∈ I, 0 < q j) (hr : ∀ j ∈ I, 0 < r j)
    (hint : ∀ j ∈ I, (q j) ^ (2 - p) * (r j) ^ p = (2 : ℝ) ^ (-(j : ℝ)))
    (j : ℕ) (hj : j ∈ I) (D : Finset ℕ) (hDI : D ⊆ I)
    (hD : ∀ k ∈ D, ((k < j + m ∧ j < k + m) ∨ (k < j ∧ r k < Λ * r j)) ∧ q k ≤ q j) :
    (∑ k ∈ D, q k) ≤ 2 * (m : ℝ) * q j := by
  classical
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  have hqj := (hq j hj).le
  let near (k : ℕ) : Prop := k < j + m ∧ j < k + m
  have hnear : (∑ k ∈ D.filter near, q k) ≤ (2 * (m : ℝ) - 1) * q j :=
    PParabolic.Boundary.Internal.Selection.near_index_sum_le (D.filter near) q j m hm (q j)
      (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun k hk => (hD k (Finset.mem_filter.mp hk).1).2) hqj
  let far := D.filter (fun k => ¬ near k)
  have hfar_data (k : ℕ) (hk : k ∈ far) : k < j ∧ m ≤ j - k ∧ r k < Λ * r j := by
    obtain ⟨hkD, hkfar⟩ := Finset.mem_filter.mp hk
    rcases (hD k hkD).1 with hknear | ⟨hkj, hrad⟩
    · exact (hkfar hknear).elim
    · change ¬ (k < j + m ∧ j < k + m) at hkfar
      exact ⟨hkj, by omega, hrad⟩
  have hinj : Set.InjOn (fun k : ℕ => j - k) (↑far : Set ℕ) := by
    intro k hk l hl hkl
    have hkj := (hfar_data k hk).1
    have hlj := (hfar_data l hl).1
    change j - k = j - l at hkl
    omega
  have hfar : (∑ k ∈ far, q k) ≤ q j := by
    calc
      (∑ k ∈ far, q k) ≤
          Λ ^ (p / (p - 2)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (p - 2))) * q j := by
        apply PParabolic.Analysis.Internal.Selection.distance_tail_majorant far (fun k => j - k) m hm
          (fun k hk => (hfar_data k hk).2.1) hinj q (p - 2) (Λ ^ (p / (p - 2))) (q j)
          (sub_pos.mpr hp) (Real.rpow_nonneg hΛpos.le _) hqj
        intro k hk
        have hkI := hDI (Finset.mem_filter.mp hk).1
        obtain ⟨hkj, _, hrad⟩ := hfar_data k hk
        exact (PParabolic.Analysis.Internal.Selection.degenerate_assignment_weight p Λ
          (q k) (q j) (r k) (r j) k j hp hΛpos (hq k hkI) (hq j hj) (hr k hkI) (hr j hj)
          hkj (hint k hkI) (hint j hj) hrad).le
      _ ≤ q j := by simpa only [one_mul] using mul_le_mul_of_nonneg_right htail hqj
  calc
    (∑ k ∈ D, q k) = (∑ k ∈ D.filter near, q k) + ∑ k ∈ far, q k :=
      (Finset.sum_filter_add_sum_filter_not D near q).symm
    _ ≤ (2 * (m : ℝ) - 1) * q j + q j := add_le_add hnear hfar
    _ = 2 * (m : ℝ) * q j := by rw [sub_mul, one_mul, sub_add_cancel]

/-- `lem:selection` for `p > 2`: a selection with gaps at least `m`, radius ratio at most `Λ⁻¹` between selected
indices, and total at most `2m` times the selected total. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.degenerate_largest_selection (p Λ : ℝ) (hp : 2 < p) (hΛ : 1 < Λ)
    (m : ℕ) (hm : 0 < m)
    (htail : Λ ^ (p / (p - 2)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (p - 2))) ≤ 1)
    (hspace : Λ ^ p ≤ (2 : ℝ) ^ (m : ℝ))
    (I : Finset ℕ) (q r : ℕ → ℝ) (hq : ∀ j ∈ I, 0 < q j) (hr : ∀ j ∈ I, 0 < r j)
    (hint : ∀ j ∈ I, (q j) ^ (2 - p) * (r j) ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    ∃ S : Finset ℕ, S ⊆ I ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → m ≤ j - i ∧ r j ≤ Λ⁻¹ * r i) ∧
      (∑ j ∈ I, q j) ≤ 2 * (m : ℝ) * ∑ j ∈ S, q j := by
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  let D (j i : ℕ) : Prop := (i < j + m ∧ j < i + m) ∨ (i < j ∧ r i < Λ * r j)
  obtain ⟨S, hSI, hpair, hcover⟩ :=
    PParabolic.Boundary.Internal.Selection.largest_increment_greedy I q D
      (fun j => Or.inl ⟨by omega, by omega⟩)
  refine ⟨S, hSI, ?_, ?_⟩
  · intro a ha b hb hab
    rcases hpair a ha b hb hab.ne' with ⟨hkeep, hqba⟩ | ⟨hkeep, _⟩
    · have hgap : a + m ≤ b := by
        by_contra! hnear
        exact hkeep (Or.inl ⟨hnear, by omega⟩)
      have haI := hSI ha
      have hbI := hSI hb
      exact ⟨by omega,
        PParabolic.Analysis.Internal.Selection.degenerate_later_radius p Λ
          (q b) (q a) (r b) (r a) b a m hp hΛpos (hq b hbI) (hq a haI) (hr b hbI) (hr a haI)
          hgap hqba hspace (hint b hbI) (hint a haI)⟩
    · have hgap : a + m ≤ b := by
        by_contra! hnear
        exact hkeep (Or.inl ⟨by omega, hnear⟩)
      have hrad : Λ * r b ≤ r a := le_of_not_gt (fun h => hkeep (Or.inr ⟨hab, h⟩))
      exact ⟨by omega, (le_inv_mul_iff₀ hΛpos).2 hrad⟩
  · exact PParabolic.Boundary.Internal.Selection.block_charging I S q
      (fun j k => D j k ∧ q k ≤ q j) (2 * (m : ℝ)) hcover
      (fun j hj E hEI hE => degenerate_block_bound p Λ hp hΛ m hm htail
        I q r hq hr hint j (hSI hj) E hEI hE)

/-- For `1 < p < 2`, the indices discarded with a selected `j` (nearby, or later with `r > Λ⁻¹ r_j`) carry at most
`2m q_j` (proof of `lem:selection`). -/
private theorem singular_block_bound (p Λ : ℝ) (hp : 1 < p) (hp2 : p < 2) (hΛ : 1 < Λ)
    (m : ℕ) (hm : 0 < m)
    (htail : Λ ^ (p / (2 - p)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (2 - p))) ≤ 1)
    (I : Finset ℕ) (q r : ℕ → ℝ) (hq : ∀ j ∈ I, 0 < q j) (hr : ∀ j ∈ I, 0 < r j)
    (hint : ∀ j ∈ I, (q j) ^ (2 - p) * (r j) ^ p = (2 : ℝ) ^ (-(j : ℝ)))
    (j : ℕ) (hj : j ∈ I) (D : Finset ℕ) (hDI : D ⊆ I)
    (hD : ∀ k ∈ D, ((k < j + m ∧ j < k + m) ∨ (j < k ∧ Λ⁻¹ * r j < r k)) ∧ q k ≤ q j) :
    (∑ k ∈ D, q k) ≤ 2 * (m : ℝ) * q j := by
  classical
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  have hqj := (hq j hj).le
  let near (k : ℕ) : Prop := k < j + m ∧ j < k + m
  have hnear : (∑ k ∈ D.filter near, q k) ≤ (2 * (m : ℝ) - 1) * q j :=
    PParabolic.Boundary.Internal.Selection.near_index_sum_le (D.filter near) q j m hm (q j)
      (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun k hk => (hD k (Finset.mem_filter.mp hk).1).2) hqj
  let far := D.filter (fun k => ¬ near k)
  have hfar_data (k : ℕ) (hk : k ∈ far) : j < k ∧ m ≤ k - j ∧ Λ⁻¹ * r j < r k := by
    obtain ⟨hkD, hkfar⟩ := Finset.mem_filter.mp hk
    rcases (hD k hkD).1 with hknear | ⟨hjk, hrad⟩
    · exact (hkfar hknear).elim
    · change ¬ (k < j + m ∧ j < k + m) at hkfar
      exact ⟨hjk, by omega, hrad⟩
  have hinj : Set.InjOn (fun k : ℕ => k - j) (↑far : Set ℕ) := by
    intro k hk l hl hkl
    have hjk := (hfar_data k hk).1
    have hjl := (hfar_data l hl).1
    change k - j = l - j at hkl
    omega
  have hfar : (∑ k ∈ far, q k) ≤ q j := by
    calc
      (∑ k ∈ far, q k) ≤
          Λ ^ (p / (2 - p)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (2 - p))) * q j := by
        apply PParabolic.Analysis.Internal.Selection.distance_tail_majorant far (fun k => k - j) m hm
          (fun k hk => (hfar_data k hk).2.1) hinj q (2 - p) (Λ ^ (p / (2 - p))) (q j)
          (sub_pos.mpr hp2) (Real.rpow_nonneg hΛpos.le _) hqj
        intro k hk
        have hkI := hDI (Finset.mem_filter.mp hk).1
        obtain ⟨hjk, _, hrad⟩ := hfar_data k hk
        exact (PParabolic.Analysis.Internal.Selection.singular_assignment_weight p Λ
          (q k) (q j) (r k) (r j) k j hp hp2 hΛpos (hq k hkI) (hq j hj) (hr k hkI) (hr j hj)
          hjk (hint k hkI) (hint j hj) hrad).le
      _ ≤ q j := by simpa only [one_mul] using mul_le_mul_of_nonneg_right htail hqj
  calc
    (∑ k ∈ D, q k) = (∑ k ∈ D.filter near, q k) + ∑ k ∈ far, q k :=
      (Finset.sum_filter_add_sum_filter_not D near q).symm
    _ ≤ (2 * (m : ℝ) - 1) * q j + q j := add_le_add hnear hfar
    _ = 2 * (m : ℝ) * q j := by rw [sub_mul, one_mul, sub_add_cancel]

/-- `lem:selection` for `1 < p < 2`: a selection with gaps at least `m`, radius ratio at most `Λ⁻¹` between
selected indices, and total at most `2m` times the selected total. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.singular_largest_selection (p Λ : ℝ) (hp : 1 < p) (hp2 : p < 2) (hΛ : 1 < Λ)
    (m : ℕ) (hm : 0 < m)
    (htail : Λ ^ (p / (2 - p)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (2 - p))) ≤ 1)
    (hspace : Λ ^ p ≤ (2 : ℝ) ^ (m : ℝ))
    (I : Finset ℕ) (q r : ℕ → ℝ) (hq : ∀ j ∈ I, 0 < q j) (hr : ∀ j ∈ I, 0 < r j)
    (hint : ∀ j ∈ I, (q j) ^ (2 - p) * (r j) ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    ∃ S : Finset ℕ, S ⊆ I ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → m ≤ j - i ∧ r j ≤ Λ⁻¹ * r i) ∧
      (∑ j ∈ I, q j) ≤ 2 * (m : ℝ) * ∑ j ∈ S, q j := by
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  let D (j i : ℕ) : Prop := (i < j + m ∧ j < i + m) ∨ (j < i ∧ Λ⁻¹ * r j < r i)
  obtain ⟨S, hSI, hpair, hcover⟩ :=
    PParabolic.Boundary.Internal.Selection.largest_increment_greedy I q D
      (fun j => Or.inl ⟨by omega, by omega⟩)
  refine ⟨S, hSI, ?_, ?_⟩
  · intro a ha b hb hab
    rcases hpair a ha b hb hab.ne' with ⟨hkeep, _⟩ | ⟨hkeep, hqab⟩
    · have hgap : a + m ≤ b := by
        by_contra! hnear
        exact hkeep (Or.inl ⟨hnear, by omega⟩)
      exact ⟨by omega, le_of_not_gt (fun h => hkeep (Or.inr ⟨hab, h⟩))⟩
    · have hgap : a + m ≤ b := by
        by_contra! hnear
        exact hkeep (Or.inl ⟨by omega, hnear⟩)
      have haI := hSI ha
      have hbI := hSI hb
      exact ⟨by omega,
        PParabolic.Analysis.Internal.Selection.singular_earlier_radius p Λ
          (q a) (q b) (r a) (r b) a b m hp hp2 hΛpos (hq a haI) (hq b hbI) (hr a haI) (hr b hbI)
          hgap hqab hspace (hint a haI) (hint b hbI)⟩
  · exact PParabolic.Boundary.Internal.Selection.block_charging I S q
      (fun j k => D j k ∧ q k ≤ q j) (2 * (m : ℝ)) hcover
      (fun j hj E hEI hE => singular_block_bound p Λ hp hp2 hΛ m hm htail
        I q r hq hr hint j (hSI hj) E hEI hE)

end Wiener.Selection
