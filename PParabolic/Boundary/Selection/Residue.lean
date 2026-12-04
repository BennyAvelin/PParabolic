/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection


/-! Residue thinning and the increasing finite enumeration used in cylinder selection. -/
public section
open scoped BigOperators
namespace Wiener.Selection

/-- Weighted pigeonhole with the exact factor `1/m`, including empty input. -/
private theorem residue_pigeonhole (m : ℕ) (hm : 0 < m) (I : Finset ℕ) (q : ℕ → ℝ) :
    ∃ ρ ∈ Finset.range m,
      (1 / (m : ℝ)) * (∑ j ∈ I, q j) ≤ ∑ j ∈ I with j % m = ρ, q j := by
  apply Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))
    (Finset.nonempty_range_iff.mpr hm.ne')
  simp only [Finset.card_range, nsmul_eq_mul]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  exact le_rfl

/-- For nonempty positive input the weighted residue class is nonempty. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.nonempty_residue_pigeonhole (m : ℕ) (hm : 0 < m) (I : Finset ℕ)
    (hI : I.Nonempty) (q : ℕ → ℝ) (hq : ∀ j ∈ I, 0 < q j) :
    ∃ ρ ∈ Finset.range m, (I.filter (fun j => j % m = ρ)).Nonempty ∧
      (1 / (m : ℝ)) * (∑ j ∈ I, q j) ≤ ∑ j ∈ I with j % m = ρ, q j := by
  obtain ⟨ρ, hρ, hweight⟩ := Wiener.Selection.residue_pigeonhole m hm I q
  have htotal : 0 < ∑ j ∈ I, q j := Finset.sum_pos hq hI
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < ∑ j ∈ I with j % m = ρ, q j :=
    lt_of_lt_of_le (mul_pos (one_div_pos.mpr hmR) htotal) hweight
  exact ⟨ρ, hρ, Finset.nonempty_of_sum_ne_zero hpos.ne', hweight⟩

/-- Equal residues give a positive integral gap, with no loss in the spacing. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.residue_gap (m i j : ℕ) (_hm : 0 < m) (hij : i < j)
    (hmod : i % m = j % m) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ j - i = m * ℓ := by
  have hdvd : m ∣ j - i := (Nat.modEq_iff_dvd' hij.le).mp hmod
  obtain ⟨ℓ, hℓ⟩ := hdvd
  refine ⟨ℓ, ?_, hℓ⟩
  have : 0 < j - i := Nat.sub_pos_of_lt hij
  rw [hℓ] at this
  by_contra h
  have : ℓ = 0 := by omega
  subst ℓ
  simp at hℓ
  omega

/-- The quotient gap is injective when one endpoint is fixed. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.forward_gap_injective (m i : ℕ) (hm : 0 < m) :
    Set.InjOn (fun j : ℕ => (j - i) / m) {j | i < j ∧ j % m = i % m} := by
  intro j hj k hk heq
  change i < j ∧ j % m = i % m at hj
  change i < k ∧ k % m = i % m at hk
  obtain ⟨a, _, ha⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m i j hm hj.1 hj.2.symm
  obtain ⟨b, _, hb⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m i k hm hk.1 hk.2.symm
  have hab : a = b := by simpa only [ha, hb, Nat.mul_div_cancel_left _ hm] using heq
  have hdiff : j - i = k - i := ha.trans (by rw [hab, hb])
  omega

/-- The backward quotient gaps are likewise injective. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.backward_gap_injective (m j : ℕ) (hm : 0 < m) :
    Set.InjOn (fun i : ℕ => (j - i) / m) {i | i < j ∧ i % m = j % m} := by
  intro i hi k hk heq
  change i < j ∧ i % m = j % m at hi
  change k < j ∧ k % m = j % m at hk
  obtain ⟨a, _, ha⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m i j hm hi.1 hi.2
  obtain ⟨b, _, hb⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m k j hm hk.1 hk.2
  have hab : a = b := by simpa only [ha, hb, Nat.mul_div_cancel_left _ hm] using heq
  have hdiff : j - i = j - k := ha.trans (by rw [hab, hb])
  omega

/-- Enumerate any selected finite set in strict increasing order, preserving its full sum. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.enumerate_selection (S : Finset ℕ) (q : ℕ → ℝ) :
    ∃ (N : ℕ) (indices : Fin N → ℕ), StrictMono indices ∧
      (∀ k, indices k ∈ S) ∧ (∑ k : Fin N, q (indices k)) = ∑ j ∈ S, q j := by
  refine ⟨S.card, S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).strictMono,
    S.orderEmbOfFin_mem rfl, ?_⟩
  have hsum := Finset.sum_image (f := q) (s := Finset.univ)
    (S.orderEmbOfFin rfl).injective.injOn
  rw [S.image_orderEmbOfFin_univ rfl] at hsum
  exact hsum.symm

end Wiener.Selection
