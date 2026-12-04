/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency


/-!
Arithmetic finite first-crossing result. The increment at `i : Fin N` is the
source increment with index `i.val + 1`.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace Wiener.Sufficiency

/-- The sum of the first `n` increments. For `n ≥ N` this is the full sum. -/
@[expose] def _root_.PParabolic.Boundary.Internal.Sufficiency.prefixSum {N : ℕ} (δ : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin N with i.val < n, δ i

/-- The equivalence from `Fin N` to the indices `1,…,N`. -/
@[expose] def _root_.PParabolic.Boundary.Internal.Sufficiency.oneBasedIndex (N : ℕ) :
    Fin N ≃ {ν : ℕ // ν ∈ Finset.Icc 1 N} where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun ν := ⟨ν.val - 1, by
    have hν := Finset.mem_Icc.mp ν.property
    omega⟩
  left_inv i := by apply Fin.ext; dsimp only; omega
  right_inv ν := by
    apply Subtype.ext
    have hν := Finset.mem_Icc.mp ν.property
    dsimp only
    omega

/-- The source index corresponding to the increment `δ i` is `i + 1`. -/
private theorem oneBasedIndex_val (N : ℕ) (i : Fin N) :
    (PParabolic.Boundary.Internal.Sufficiency.oneBasedIndex N i).val = i.val + 1 := rfl

/-- The inverse equivalence sends each index to its value minus one. -/
private theorem oneBasedIndex_symm_val (N : ℕ) (ν : {ν : ℕ // ν ∈ Finset.Icc 1 N}) :
    ((PParabolic.Boundary.Internal.Sufficiency.oneBasedIndex N).symm ν).val = ν.val - 1 := rfl

/-- Every prefix is the finite sum over indices `1 ≤ ν ≤ n` inside `1,…,N`,
under the stated equivalence. -/
private theorem prefixSum_eq_oneBased_sum {N : ℕ} (δ : Fin N → ℝ) (n : ℕ) :
    PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n =
      ∑ ν : {ν : ℕ // ν ∈ Finset.Icc 1 N} with ν.val ≤ n,
        δ ((PParabolic.Boundary.Internal.Sufficiency.oneBasedIndex N).symm ν) := by
  classical
  rw [PParabolic.Boundary.Internal.Sufficiency.prefixSum, Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp (PParabolic.Boundary.Internal.Sufficiency.oneBasedIndex N)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply, oneBasedIndex_val]
  have hiff : i.val + 1 ≤ n ↔ i.val < n := by omega
  simp only [hiff]

/-- The empty prefix is zero, including when `N = 0`. -/
@[simp] theorem _root_.PParabolic.Boundary.Internal.Sufficiency.prefixSum_zero {N : ℕ} (δ : Fin N → ℝ) : PParabolic.Boundary.Internal.Sufficiency.prefixSum δ 0 = 0 := by
  simp only [PParabolic.Boundary.Internal.Sufficiency.prefixSum, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]

/-- The last prefix is the total sum over the original finite data. -/
private theorem prefixSum_total {N : ℕ} (δ : Fin N → ℝ) :
    PParabolic.Boundary.Internal.Sufficiency.prefixSum δ N = ∑ i : Fin N, δ i := by
  simp only [PParabolic.Boundary.Internal.Sufficiency.prefixSum, Fin.is_lt, Finset.filter_true]

/-- Adding the next available increment advances the prefix by exactly that increment. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.prefixSum_succ {N : ℕ} (δ : Fin N → ℝ) (n : ℕ) (hn : n < N) :
    PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (n + 1) = PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n + δ ⟨n, hn⟩ := by
  classical
  have hset :
      (Finset.univ.filter fun i : Fin N => i.val < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter fun i : Fin N => i.val < n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases h : i.val = n
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega)
    · rintro (hi | hi)
      · subst i; exact Nat.lt_succ_self n
      · omega
  have hnot : (⟨n, hn⟩ : Fin N) ∉ (Finset.univ.filter fun i : Fin N => i.val < n) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_irrefl, not_false_eq_true]
  rw [PParabolic.Boundary.Internal.Sufficiency.prefixSum, hset, Finset.sum_insert hnot, add_comm]
  rfl

/-- In particular, the first prefix contains exactly the source's first increment. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.prefixSum_one {N : ℕ} (δ : Fin N → ℝ) (hN : 1 ≤ N) :
    PParabolic.Boundary.Internal.Sufficiency.prefixSum δ 1 = δ ⟨0, by omega⟩ := by
  simpa only [zero_add, PParabolic.Boundary.Internal.Sufficiency.prefixSum_zero] using PParabolic.Boundary.Internal.Sufficiency.prefixSum_succ δ 0 (by omega)

/-- The least prefix above `H-a`, all preceding bounds, the exact overshoot bound,
minimality among crossing prefixes, and uniqueness of a first crossing.
This is only the arithmetic step of the source finite-accumulation lemma. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.finite_first_crossing
    (a H : ℝ) (N : ℕ) (δ : Fin N → ℝ)
    (_ha : 0 < a) (hH : a < H) (_hN : 1 ≤ N)
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ a)
    (htotal : H - a < ∑ i : Fin N, δ i) :
    ∃ nstar : ℕ,
      1 ≤ nstar ∧ nstar ≤ N ∧
      (∀ n : ℕ, n < nstar → PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n ≤ H - a) ∧
      H - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar ∧
      PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (nstar - 1) ≤ H - a ∧
      PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar ≤ H ∧
      (∀ n : ℕ, n ≤ N → H - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n → nstar ≤ n) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ N →
        H - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ m →
        (∀ n : ℕ, n < m → PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n ≤ H - a) → m = nstar) := by
  classical
  -- The source premises `0 < a` and `1 ≤ N` are retained; this arithmetic
  -- subargument already follows from `a < H` and the strictly crossing total.
  have hthreshold : 0 ≤ H - a := (sub_pos.mpr hH).le
  have hex : ∃ n : ℕ, n ≤ N ∧ H - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n :=
    ⟨N, le_rfl, by rwa [Wiener.Sufficiency.prefixSum_total]⟩
  let nstar := Nat.find hex
  have hspec : nstar ≤ N ∧ H - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar := Nat.find_spec hex
  have hpos : 1 ≤ nstar := by
    by_contra h
    have hz : nstar = 0 := by omega
    have hcross := hspec.2
    rw [hz, PParabolic.Boundary.Internal.Sufficiency.prefixSum_zero] at hcross
    exact (not_lt_of_ge hthreshold) hcross
  have hbefore : ∀ n : ℕ, n < nstar → PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n ≤ H - a := by
    intro n hn
    apply le_of_not_gt
    intro hc
    exact Nat.find_min hex hn ⟨by omega, hc⟩
  have hprev : PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (nstar - 1) ≤ H - a := hbefore _ (by omega)
  have hupper : PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar ≤ H := by
    have hindex : nstar - 1 < N := by omega
    have hsucc : nstar - 1 + 1 = nstar := by omega
    have hstep := PParabolic.Boundary.Internal.Sufficiency.prefixSum_succ δ (nstar - 1) hindex
    rw [hsucc] at hstep
    calc
      PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar = PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (nstar - 1) + δ ⟨nstar - 1, hindex⟩ := hstep
      _ ≤ (H - a) + a := add_le_add hprev (hδ _).2
      _ = H := sub_add_cancel H a
  have hminimal : ∀ n : ℕ, n ≤ N → H - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ n → nstar ≤ n := by
    intro n hn hc
    exact Nat.find_min' hex ⟨hn, hc⟩
  refine ⟨nstar, hpos, hspec.1, hbefore, hspec.2, hprev, hupper, hminimal, ?_⟩
  intro m _ hm hcross hmbefore
  apply Nat.le_antisymm
  · by_contra h
    exact (not_lt_of_ge (hmbefore nstar (by omega))) hspec.2
  · exact hminimal m hm hcross

end Wiener.Sufficiency
