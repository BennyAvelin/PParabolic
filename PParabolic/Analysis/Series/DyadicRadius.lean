/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring

/-! The fixed dyadic radius sequence and its half-open partition of `(0, 1]`. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace PParabolic.Analysis

/-- The fixed sequence of inverse powers of two. -/
def dyadicRadius (k : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ k


/-- Every radius in `(0,1]` belongs to
exactly one half-open interval `(R_{k+1}, R_k]`. -/
theorem dyadic_radius_exists_unique_bin (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃! k : ℕ, dyadicRadius (k + 1) < r ∧ r ≤ dyadicRadius k := by
  classical
  let R : ℕ → ℝ := dyadicRadius
  have hRstep (k : ℕ) : R (k + 1) ≤ R k := by
    dsimp [R, dyadicRadius]
    rw [pow_succ]
    have hb : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
    have hpw : 0 ≤ ((2 : ℝ)⁻¹) ^ k := by positivity
    calc
      ((2 : ℝ)⁻¹) ^ k * (2 : ℝ)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ k * 1 :=
        mul_le_mul_of_nonneg_left hb hpw
      _ = ((2 : ℝ)⁻¹) ^ k := by simp
  have hRmono {k l : ℕ} (hkl : k ≤ l) : R l ≤ R k := by
    induction l generalizing k with
    | zero =>
        have hk : k = 0 := Nat.eq_zero_of_le_zero hkl
        subst k
        rfl
    | succ l ih =>
        by_cases hk : k ≤ l
        · exact (hRstep l).trans (ih hk)
        · have hkeq : k = l + 1 := by omega
          subst k
          rfl
  have hlim : Filter.Tendsto R Filter.atTop (nhds 0) := by
    dsimp [R, dyadicRadius]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, R n < r := by
    have hev := hlim.eventually (Iio_mem_nhds hr)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    exact ⟨N, hN N le_rfl⟩
  let N := Nat.find hex
  have hN : R N < r := Nat.find_spec hex
  have hNpos : 0 < N := by
    by_contra h
    have hzero : N = 0 := Nat.eq_zero_of_not_pos h
    subst N
    have hR0 : R 0 = 1 := by simp [R, dyadicRadius]
    change Nat.find hex = 0 at hzero
    rw [hzero, hR0] at hN
    linarith
  let k := N - 1
  have hk1 : k + 1 = N := by
    dsimp [k]
    exact Nat.sub_add_cancel hNpos
  have hprev : r ≤ R k := by
    have hnot : ¬ R (N - 1) < r := Nat.find_min hex (by omega)
    exact le_of_not_gt hnot
  have hbinLow : R (k + 1) < r := by simpa [hk1] using hN
  have hbinUp : r ≤ R k := hprev
  refine ⟨k, ?_, ?_⟩
  · exact ⟨by simpa [R] using hbinLow, by simpa [R] using hbinUp⟩
  · intro l hl
    rcases hl with ⟨hlower, hupper⟩
    change R (l + 1) < r at hlower
    change r ≤ R l at hupper
    have hkl : k ≤ l := by
      by_contra h
      have hlk : l < k := Nat.lt_of_not_ge h
      have hmono := hRmono (Nat.succ_le_of_lt hlk)
      exact (not_lt_of_ge (le_trans hbinUp hmono)) hlower
    have hlk : l ≤ k := by
      by_contra h
      have hkl' : k < l := Nat.lt_of_not_ge h
      have hmono := hRmono (Nat.succ_le_of_lt hkl')
      exact (not_lt_of_ge (le_trans hupper hmono)) hbinLow
    exact Nat.le_antisymm hlk hkl

end PParabolic.Analysis

end
