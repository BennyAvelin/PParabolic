/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


/-! The finite intrinsic recurrence, including its zero initial value. -/
public section
namespace Wiener.Necessity

@[expose] noncomputable def _root_.PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) : ℝ := (2 : ℝ) ^ (-(j : ℝ))

@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.sourceIndex (N k : ℕ) : ℤ := (N : ℤ) - 1 + k

@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.sourceCount (N : ℕ) (J : ℤ) : ℕ :=
  (J - ((N : ℤ) - 1) + 1).toNat

/-- The datum used at each level; the initial position has no preceding datum. -/
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.preceding {K : ℕ} (b : Fin K → ℝ) (m : Fin (K + 1)) : ℝ :=
  if h : 0 < m.val then b ⟨m.val - 1, by omega⟩ else 0

@[expose] noncomputable def _root_.PParabolic.Capacity.Internal.Necessity.previousMass {K : ℕ} (n C0 : ℝ) (b r : Fin K → ℝ)
    (i : Fin K) : ℝ := PParabolic.Capacity.Internal.Necessity.preceding (fun k => C0 * b k * r k ^ n) i.castSucc

/-- Each level is defined from the preceding level and the given data. -/
@[expose] noncomputable def _root_.PParabolic.Capacity.Internal.Necessity.intrinsicLevels {K : ℕ} (n p C0 Cθ : ℝ) (a : ℤ)
    (b r : Fin K → ℝ) : Fin (K + 1) → ℝ :=
  Fin.induction 0 fun i c => c + Cθ *
    ((PParabolic.Capacity.Internal.Necessity.previousMass n C0 b r i) ^ (p / (p + n * (p - 2))) *
      (2 * PParabolic.Capacity.Necessity.dyadicTime (a + i.val)) ^ (-n / (p + n * (p - 2))) +
    (2 * PParabolic.Capacity.Necessity.dyadicTime (a + i.val) / r i ^ p) ^ (1 / (2 - p)))

theorem _root_.PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j : ℤ) : 0 < PParabolic.Capacity.Necessity.dyadicTime j :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The intrinsic radius defined as the positive real root of the scale identity. -/
@[expose] noncomputable def _root_.PParabolic.Capacity.Necessity.intrinsicRadius (p b : ℝ) (j : ℤ) : ℝ :=
  (b ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j) ^ (1 / p)

theorem _root_.PParabolic.Capacity.Necessity.intrinsicRadius_pos (p b : ℝ) (j : ℤ) (hb : 0 < b) :
    0 < PParabolic.Capacity.Necessity.intrinsicRadius p b j := by
  unfold PParabolic.Capacity.Necessity.intrinsicRadius
  exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hb _) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)) _

theorem _root_.PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power (p b : ℝ) (j : ℤ) (hp0 : 0 < p) (hb : 0 < b) :
    PParabolic.Capacity.Necessity.intrinsicRadius p b j ^ p = b ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j := by
  unfold PParabolic.Capacity.Necessity.intrinsicRadius
  rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hb.le _) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j).le),
    one_div_mul_cancel hp0.ne', Real.rpow_one]

theorem _root_.PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (j : ℤ) : 2 * PParabolic.Capacity.Necessity.dyadicTime j = PParabolic.Capacity.Necessity.dyadicTime (j - 1) := by
  unfold PParabolic.Capacity.Necessity.dyadicTime
  rw [show -((j - 1 : ℤ) : ℝ) = 1 + -(j : ℝ) by push_cast; ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

theorem _root_.PParabolic.Capacity.Internal.Necessity.lambda_pos (n : ℕ) (p : ℝ) (_hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p) :
    0 < p + n * (p - 2) := by
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have h := (div_lt_iff₀ hd).mp hpc
  nlinarith only [h]

theorem _root_.PParabolic.Capacity.Internal.Necessity.source_exponent_pos (n : ℕ) (p : ℝ) (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p) : 0 < p := by
  have hnum : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  exact lt_trans (div_pos hnum (by positivity)) hpc

/-- The mass terms cancel when the preceding mass is positive. -/
private theorem mass_scale_cancel (n p C0 b r s : ℝ)
    (hlam : 0 < p + n * (p - 2)) (hC0 : 0 < C0)
    (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hintr : r ^ p = b ^ (p - 2) * s) :
    (C0 * b * r ^ n) ^ (p / (p + n * (p - 2))) *
        s ^ (-n / (p + n * (p - 2))) =
      C0 ^ (p / (p + n * (p - 2))) * b := by
  have hlog := congrArg Real.log hintr
  rw [Real.log_rpow hr, Real.log_mul (by positivity) hs.ne', Real.log_rpow hb] at hlog
  have hL : 0 < (C0 * b * r ^ n) ^ (p / (p + n * (p - 2))) *
      s ^ (-n / (p + n * (p - 2))) := by positivity
  have hR : 0 < C0 ^ (p / (p + n * (p - 2))) * b := by positivity
  apply Real.log_injOn_pos hL hR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC0.ne' hb.ne', Real.log_rpow hr,
    Real.log_rpow hs, Real.log_mul (by positivity) hb.ne', Real.log_rpow hC0]
  calc
    _ = p / (p + n * (p - 2)) * Real.log C0 +
        p / (p + n * (p - 2)) * Real.log b +
        n / (p + n * (p - 2)) * (p * Real.log r) -
        n / (p + n * (p - 2)) * Real.log s := by ring
    _ = _ := by rw [hlog]; field_simp [hlam.ne']; ring

/-- The level terms cancel, including at the initial index. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.intrinsic_level_cancel (p b r s : ℝ) (hp : p < 2)
    (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hintr : r ^ p = b ^ (p - 2) * s) :
    (2 * s / r ^ p) ^ (1 / (2 - p)) = (2 : ℝ) ^ (1 / (2 - p)) * b := by
  have hlog := congrArg Real.log hintr
  rw [Real.log_rpow hr, Real.log_mul (by positivity) hs.ne', Real.log_rpow hb] at hlog
  have hL : 0 < (2 * s / r ^ p) ^ (1 / (2 - p)) := by positivity
  have hR : 0 < (2 : ℝ) ^ (1 / (2 - p)) * b := by positivity
  apply Real.log_injOn_pos hL hR
  rw [Real.log_rpow (by positivity), Real.log_div (by positivity : 2 * s ≠ 0) (by positivity : r ^ p ≠ 0),
    Real.log_mul (by norm_num) hs.ne', Real.log_rpow hr,
    Real.log_mul (by positivity) hb.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2), hlog]
  field_simp [sub_ne_zero.mpr (ne_of_gt hp)]
  ring

private theorem preceding_zero {K : ℕ} (b : Fin K → ℝ) : PParabolic.Capacity.Internal.Necessity.preceding b 0 = 0 := by
  rw [PParabolic.Capacity.Internal.Necessity.preceding, dif_neg (by change ¬ (0 : ℕ) < 0; omega)]

private theorem preceding_succ {K : ℕ} (b : Fin K → ℝ) (i : Fin K) :
    PParabolic.Capacity.Internal.Necessity.preceding b i.succ = b i := by
  simp only [PParabolic.Capacity.Internal.Necessity.preceding, Fin.val_succ, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]

theorem _root_.PParabolic.Capacity.Internal.Necessity.intrinsicLevels_zero {K : ℕ} (n p C0 Cθ : ℝ) (a : ℤ) (b r : Fin K → ℝ) :
    PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p C0 Cθ a b r 0 = 0 := rfl

theorem _root_.PParabolic.Capacity.Internal.Necessity.intrinsicLevels_succ {K : ℕ} (n p C0 Cθ : ℝ) (a : ℤ)
    (b r : Fin K → ℝ) (i : Fin K) :
    PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p C0 Cθ a b r i.succ =
      PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p C0 Cθ a b r i.castSucc + Cθ *
      ((PParabolic.Capacity.Internal.Necessity.previousMass n C0 b r i) ^ (p / (p + n * (p - 2))) *
        (2 * PParabolic.Capacity.Necessity.dyadicTime (a + i.val)) ^ (-n / (p + n * (p - 2))) +
      (2 * PParabolic.Capacity.Necessity.dyadicTime (a + i.val) / r i ^ p) ^ (1 / (2 - p))) := rfl

private theorem preceding_nonneg {K : ℕ} (b : Fin K → ℝ) (hb : ∀ i, 0 ≤ b i)
    (m : Fin (K + 1)) : 0 ≤ PParabolic.Capacity.Internal.Necessity.preceding b m := by
  unfold PParabolic.Capacity.Internal.Necessity.preceding
  split
  · exact hb _
  · exact le_rfl

/-- This cancellation explicitly splits off the absent first mass. -/
private theorem previous_mass_cancel {K : ℕ} (n p C0 : ℝ) (a : ℤ) (b r : Fin K → ℝ)
    (hp0 : 0 < p) (hlam : 0 < p + n * (p - 2)) (hC0 : 0 < C0)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i)
    (hintr : ∀ i, r i ^ p = b i ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime (a + i.val)) (i : Fin K) :
    (PParabolic.Capacity.Internal.Necessity.previousMass n C0 b r i) ^ (p / (p + n * (p - 2))) *
        (2 * PParabolic.Capacity.Necessity.dyadicTime (a + i.val)) ^ (-n / (p + n * (p - 2))) =
      C0 ^ (p / (p + n * (p - 2))) * PParabolic.Capacity.Internal.Necessity.preceding b i.castSucc := by
  by_cases hi : 0 < i.val
  · let k : Fin K := ⟨i.val - 1, by omega⟩
    have he : a + (k.val : ℤ) = a + (i.val : ℤ) - 1 := by dsimp [k]; omega
    have hk : r k ^ p = b k ^ (p - 2) * (2 * PParabolic.Capacity.Necessity.dyadicTime (a + i.val)) := by
      rw [PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor, ← he]
      exact hintr k
    change (PParabolic.Capacity.Internal.Necessity.preceding (fun k => C0 * b k * r k ^ n) i.castSucc) ^ _ * _ = _
    simp only [PParabolic.Capacity.Internal.Necessity.preceding, Fin.val_castSucc, dif_pos hi]
    exact mass_scale_cancel n p C0 (b k) (r k) (2 * PParabolic.Capacity.Necessity.dyadicTime (a + i.val))
      hlam hC0 (hb k) (hr k) (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _)) hk
  · change (PParabolic.Capacity.Internal.Necessity.preceding (fun k => C0 * b k * r k ^ n) i.castSucc) ^ _ * _ = _
    simp only [PParabolic.Capacity.Internal.Necessity.preceding, Fin.val_castSucc, dif_neg hi,
      Real.zero_rpow (ne_of_gt (div_pos hp0 hlam)), zero_mul, mul_zero]

/-- The telescoping sum of preceding masses ends one term before the current sum. -/
private theorem intrinsicLevels_telescope {K : ℕ} (n p C0 Cθ : ℝ) (a : ℤ)
    (b r : Fin K → ℝ) (hp0 : 0 < p) (hp : p < 2)
    (hlam : 0 < p + n * (p - 2)) (hC0 : 0 < C0)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i)
    (hintr : ∀ i, r i ^ p = b i ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime (a + i.val))
    (m : Fin (K + 1)) :
    PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p C0 Cθ a b r m =
      Cθ * (C0 ^ (p / (p + n * (p - 2))) *
        (Fin.partialSum b m - PParabolic.Capacity.Internal.Necessity.preceding b m) +
        (2 : ℝ) ^ (1 / (2 - p)) * Fin.partialSum b m) := by
  induction m using Fin.induction with
  | zero => rw [PParabolic.Capacity.Internal.Necessity.intrinsicLevels_zero, Fin.partialSum_zero, preceding_zero]; ring
  | succ i ih =>
    rw [PParabolic.Capacity.Internal.Necessity.intrinsicLevels_succ, ih,
      previous_mass_cancel n p C0 a b r hp0 hlam hC0 hb hr hintr,
      PParabolic.Capacity.Internal.Necessity.intrinsic_level_cancel p (b i) (r i) (PParabolic.Capacity.Necessity.dyadicTime (a + i.val)) hp
        (hb i) (hr i) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _) (hintr i),
      Fin.partialSum_succ, preceding_succ]
    ring

private theorem intrinsicLevels_monotone {K : ℕ} (n p C0 Cθ : ℝ) (a : ℤ)
    (b r : Fin K → ℝ) (hC0 : 0 < C0) (hCθ : 0 < Cθ)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i) :
    Monotone (PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p C0 Cθ a b r) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [PParabolic.Capacity.Internal.Necessity.intrinsicLevels_succ]
  apply le_add_of_nonneg_right
  have hM : 0 ≤ PParabolic.Capacity.Internal.Necessity.previousMass n C0 b r i :=
    preceding_nonneg _ (fun k => by have := hb k; have := hr k; positivity) _
  have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (a + i.val)
  have hri := hr i
  positivity

private theorem intrinsicLevels_bound {K : ℕ} (n p C0 Cθ : ℝ) (a : ℤ)
    (b r : Fin K → ℝ) (hp0 : 0 < p) (hp : p < 2)
    (hlam : 0 < p + n * (p - 2)) (hC0 : 0 < C0) (hCθ : 0 < Cθ)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i)
    (hintr : ∀ i, r i ^ p = b i ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime (a + i.val))
    (m : Fin (K + 1)) :
    PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p C0 Cθ a b r m ≤
      Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
        Fin.partialSum b m := by
  rw [intrinsicLevels_telescope n p C0 Cθ a b r hp0 hp hlam hC0 hb hr hintr]
  have hprev := preceding_nonneg b (fun i => (hb i).le) m
  have hA : 0 ≤ C0 ^ (p / (p + n * (p - 2))) := Real.rpow_nonneg hC0.le _
  nlinarith only [mul_nonneg hCθ.le (mul_nonneg hA hprev)]

/-- Prefix sums on the finite index type equal the corresponding integer-index sums. -/
private theorem partialSum_integer {K : ℕ} (a : ℤ) (b : ℤ → ℝ) (m : Fin (K + 1)) :
    Fin.partialSum (fun i : Fin K => b (a + i.val)) m =
      ∑ j ∈ Finset.Ico a (a + m.val), b j := by
  induction m using Fin.induction with
  | zero =>
    rw [Fin.partialSum_zero]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty]
  | succ i ih =>
    rw [Fin.partialSum_succ, ih]
    change (∑ j ∈ Finset.Ico a (a + (i.val : ℤ)), b j) + b (a + i.val) =
      ∑ j ∈ Finset.Ico a (a + ((i.val + 1 : ℕ) : ℤ)), b j
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact Finset.sum_Ico_add_eq_sum_Ico_add_one (by omega) b

theorem _root_.PParabolic.Capacity.Internal.Necessity.partialSum_integer_succ {K : ℕ} (a : ℤ) (b : ℤ → ℝ) (i : Fin K) :
    Fin.partialSum (fun k : Fin K => b (a + k.val)) i.succ =
      ∑ j ∈ Finset.Icc a (a + i.val), b j := by
  rw [Wiener.Necessity.partialSum_integer]
  congr 1
  ext j
  simp only [Finset.mem_Ico, Finset.mem_Icc, Fin.val_succ]
  omega

private theorem source_count_cast (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J) :
    (PParabolic.Capacity.Internal.Necessity.sourceCount N J : ℤ) = J - ((N : ℤ) - 1) + 1 := by
  unfold PParabolic.Capacity.Internal.Necessity.sourceCount
  exact Int.toNat_of_nonneg (by omega)

private theorem source_count_pos (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J) :
    0 < PParabolic.Capacity.Internal.Necessity.sourceCount N J := by
  have h := source_count_cast N J hJ
  omega

theorem _root_.PParabolic.Capacity.Internal.Necessity.source_index_mem (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J)
    (i : Fin (PParabolic.Capacity.Internal.Necessity.sourceCount N J)) :
    (N : ℤ) - 1 ≤ PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val ∧ PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val ≤ J := by
  have h := Wiener.Necessity.source_count_cast N J hJ
  unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
  omega

theorem _root_.PParabolic.Capacity.Internal.Necessity.source_index_bijective (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J)
    (j : ℤ) (hj0 : (N : ℤ) - 1 ≤ j) (hj1 : j ≤ J) :
    ∃! i : Fin (PParabolic.Capacity.Internal.Necessity.sourceCount N J), PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val = j := by
  have hK := Wiener.Necessity.source_count_cast N J hJ
  have hj : ((j - ((N : ℤ) - 1)).toNat : ℤ) = j - ((N : ℤ) - 1) :=
    Int.toNat_of_nonneg (by omega)
  refine ⟨⟨(j - ((N : ℤ) - 1)).toNat, by omega⟩, ?_, ?_⟩
  · dsimp [PParabolic.Capacity.Internal.Necessity.sourceIndex]
    omega
  · intro i hi
    apply Fin.ext
    dsimp [PParabolic.Capacity.Internal.Necessity.sourceIndex] at hi
    dsimp
    omega

/-- Position zero corresponds to the integer `N-2`, and the remaining positions
correspond in order to the subsequent integer indices. -/
private theorem original_level_indices (N K : ℕ) (i : Fin K) :
    (N : ℤ) - 2 + (0 : Fin (K + 1)).val = (N : ℤ) - 2 ∧
    (N : ℤ) - 2 + (i.succ.val : ℤ) = PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val ∧
    (N : ℤ) - 2 + (i.castSucc.val : ℤ) = PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val - 1 := by
  constructor
  · change (N : ℤ) - 2 + 0 = (N : ℤ) - 2
    exact add_zero _
  constructor <;>
    simp only [Fin.val_succ, Fin.val_castSucc, PParabolic.Capacity.Internal.Necessity.sourceIndex, Nat.cast_add, Nat.cast_one] <;>
    ring

private theorem source_count_endpoint (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J) :
    (N : ℤ) - 2 + (Fin.last (PParabolic.Capacity.Internal.Necessity.sourceCount N J)).val = J := by
  have h := source_count_cast N J hJ
  simp only [Fin.val_last]
  omega

/-- The finite recurrence and its bound hold at every prefix of the integer interval. -/
private theorem finite_intrinsic_recurrence
    (n N : ℕ) (J : ℤ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp : p < 2) (hJ : (N : ℤ) - 1 ≤ J)
    (hC0 : 0 < C0) (hCθ : 0 < Cθ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → j ≤ J → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → j ≤ J → 0 < r j)
    (hintr : ∀ j, (N : ℤ) - 1 ≤ j → j ≤ J →
      r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j) :
    let K := PParabolic.Capacity.Internal.Necessity.sourceCount N J
    let B : Fin K → ℝ := fun i => b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
    let R : Fin K → ℝ := fun i => r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
    let c := PParabolic.Capacity.Internal.Necessity.intrinsicLevels (n : ℝ) p C0 Cθ ((N : ℤ) - 1) B R
    c 0 = 0 ∧ Monotone c ∧
      (∀ i : Fin K, c i.succ = c i.castSucc + Cθ *
        ((PParabolic.Capacity.Internal.Necessity.previousMass (n : ℝ) C0 B R i) ^ (p / (p + n * (p - 2))) *
          (2 * PParabolic.Capacity.Necessity.dyadicTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)) ^
            (-(n : ℝ) / (p + n * (p - 2))) +
        (2 * PParabolic.Capacity.Necessity.dyadicTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val) / R i ^ p) ^ (1 / (2 - p)))) ∧
      (∀ i : Fin K, c i.succ ≤
        Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
          ∑ j ∈ Finset.Icc ((N : ℤ) - 1) (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val), b j) ∧
      (∀ j, (N : ℤ) - 1 ≤ j → j ≤ J →
        ∃! i : Fin K, PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val = j) ∧ 0 < K := by
  let K := PParabolic.Capacity.Internal.Necessity.sourceCount N J
  let B : Fin K → ℝ := fun i => b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  let R : Fin K → ℝ := fun i => r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  have hB : ∀ i, 0 < B i := fun i =>
    hb _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).1 (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).2
  have hR : ∀ i, 0 < R i := fun i =>
    hr _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).1 (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).2
  have hBR : ∀ i, R i ^ p = B i ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime ((N : ℤ) - 1 + i.val) :=
    fun i => hintr _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).1 (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).2
  refine ⟨rfl, intrinsicLevels_monotone _ _ _ _ _ B R hC0 hCθ hB hR,
    fun i => PParabolic.Capacity.Internal.Necessity.intrinsicLevels_succ _ _ _ _ _ B R i, ?_,
    PParabolic.Capacity.Internal.Necessity.source_index_bijective N J hJ, source_count_pos N J hJ⟩
  intro i
  have h := intrinsicLevels_bound (n : ℝ) p C0 Cθ ((N : ℤ) - 1) B R
    (PParabolic.Capacity.Internal.Necessity.source_exponent_pos n p hn hpc) hp (PParabolic.Capacity.Internal.Necessity.lambda_pos n p hn hpc) hC0 hCθ hB hR hBR i.succ
  rw [show Fin.partialSum B i.succ =
    ∑ j ∈ Finset.Icc ((N : ℤ) - 1) (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val), b j from
      PParabolic.Capacity.Internal.Necessity.partialSum_integer_succ ((N : ℤ) - 1) b i] at h
  exact h

/-- The finite index corresponding to an integer level, including the initial
integer `N-2`. -/
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.originalPosition (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J)
    (j : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J}) : Fin (PParabolic.Capacity.Internal.Necessity.sourceCount N J + 1) :=
  ⟨(j.val - ((N : ℤ) - 2)).toNat, by
    have hK := Wiener.Necessity.source_count_cast N J hJ
    have hj := j.property
    have hc : ((j.val - ((N : ℤ) - 2)).toNat : ℤ) = j.val - ((N : ℤ) - 2) :=
      Int.toNat_of_nonneg (by omega)
    omega⟩

theorem _root_.PParabolic.Capacity.Internal.Necessity.originalPosition_cast (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J)
    (j : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J}) :
    ((PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ j).val : ℤ) = j.val - ((N : ℤ) - 2) := by
  exact Int.toNat_of_nonneg (by have := j.property; omega)

theorem _root_.PParabolic.Capacity.Internal.Necessity.originalPosition_monotone (N : ℕ) (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J) :
    Monotone (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ) := by
  intro j k hjk
  have hj := PParabolic.Capacity.Internal.Necessity.originalPosition_cast N J hJ j
  have hk := PParabolic.Capacity.Internal.Necessity.originalPosition_cast N J hJ k
  change (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ j).val ≤ (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ k).val
  change j.val ≤ k.val at hjk
  omega

/-- The finite recurrence expressed on the integer interval from `N-2` to `J`. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_intrinsic_recurrence_original
    (n N : ℕ) (J : ℤ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp : p < 2) (hJ : (N : ℤ) - 1 ≤ J)
    (hC0 : 0 < C0) (hCθ : 0 < Cθ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → j ≤ J → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → j ≤ J → 0 < r j)
    (hintr : ∀ j, (N : ℤ) - 1 ≤ j → j ≤ J →
      r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j) :
    ∃ c : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} → ℝ,
      c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧ Monotone c ∧
      ∀ (j : ℤ) (hj0 : (N : ℤ) - 1 ≤ j) (hj1 : j ≤ J),
        c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Cθ *
          ((if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
            (p / (p + n * (p - 2))) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / (p + n * (p - 2))) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p) ^ (1 / (2 - p))) ∧
        c ⟨j, by omega⟩ ≤
          Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k := by
  let K := PParabolic.Capacity.Internal.Necessity.sourceCount N J
  let B : Fin K → ℝ := fun i => b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  let R : Fin K → ℝ := fun i => r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  let cf := PParabolic.Capacity.Internal.Necessity.intrinsicLevels (n : ℝ) p C0 Cθ ((N : ℤ) - 1) B R
  obtain ⟨hc0, hmono, hrec, hbound, hbij, _⟩ :=
    Wiener.Necessity.finite_intrinsic_recurrence n N J p C0 Cθ b r hn hpc hp hJ hC0 hCθ hb hr hintr
  let c : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} → ℝ :=
    fun j => cf (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ j)
  refine ⟨c, ?_, hmono.comp (PParabolic.Capacity.Internal.Necessity.originalPosition_monotone N J hJ), ?_⟩
  · have hz : PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ ⟨(N : ℤ) - 2, by omega⟩ = 0 := by
      apply Fin.ext
      have h := PParabolic.Capacity.Internal.Necessity.originalPosition_cast N J hJ ⟨(N : ℤ) - 2, by omega⟩
      dsimp only at h
      change (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ ⟨(N : ℤ) - 2, by omega⟩).val = 0
      omega
    change cf _ = 0
    rw [hz]
    exact hc0
  intro j hj0 hj1
  obtain ⟨i, hi, _⟩ := hbij j hj0 hj1
  have hip : (N : ℤ) - 1 + i.val = j := hi
  have hcur : PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ ⟨j, by omega⟩ = i.succ := by
    apply Fin.ext
    have h := PParabolic.Capacity.Internal.Necessity.originalPosition_cast N J hJ ⟨j, by omega⟩
    dsimp only at h
    simp only [Fin.val_succ]
    omega
  have hprev : PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ ⟨j - 1, by omega⟩ = i.castSucc := by
    apply Fin.ext
    have h := PParabolic.Capacity.Internal.Necessity.originalPosition_cast N J hJ ⟨j - 1, by omega⟩
    dsimp only at h
    simp only [Fin.val_castSucc]
    omega
  have hM : PParabolic.Capacity.Internal.Necessity.previousMass (n : ℝ) C0 B R i =
      if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ) := by
    by_cases hi0 : i.val = 0
    · have hj : j = (N : ℤ) - 1 := by omega
      rw [if_pos hj]
      unfold PParabolic.Capacity.Internal.Necessity.previousMass PParabolic.Capacity.Internal.Necessity.preceding
      rw [dif_neg (by simpa only [Fin.val_castSucc, hi0] using Nat.not_lt_zero 0)]
    · have hipos : 0 < i.val := by omega
      have hj : j ≠ (N : ℤ) - 1 := by omega
      rw [if_neg hj]
      unfold PParabolic.Capacity.Internal.Necessity.previousMass PParabolic.Capacity.Internal.Necessity.preceding
      rw [dif_pos (by exact hipos)]
      have he : PParabolic.Capacity.Internal.Necessity.sourceIndex N (i.castSucc.val - 1) = j - 1 := by
        unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
        simp only [Fin.val_castSucc]
        omega
      change C0 * b (PParabolic.Capacity.Internal.Necessity.sourceIndex N (i.castSucc.val - 1)) *
        r (PParabolic.Capacity.Internal.Necessity.sourceIndex N (i.castSucc.val - 1)) ^ (n : ℝ) = _
      rw [he]
  change cf _ = cf _ + _ ∧ cf _ ≤ _
  rw [hcur, hprev]
  constructor
  · have h := hrec i
    rw [hM, hi] at h
    simpa only [cf, B, R, hi] using h
  · have h := hbound i
    rw [hi] at h
    exact h

/-- Positive values of `b` determine the intrinsic radii and the corresponding
finite sequence of levels. -/
private theorem finite_intrinsic_recurrence_from_b
    (n N : ℕ) (J : ℤ) (p C0 Cθ : ℝ) (b : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp : p < 2) (hJ : (N : ℤ) - 1 ≤ J)
    (hC0 : 0 < C0) (hCθ : 0 < Cθ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → j ≤ J → 0 < b j) :
    let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j
    (∀ j, (N : ℤ) - 1 ≤ j → j ≤ J →
      0 < r j ∧ r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j) ∧
    ∃ c : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} → ℝ,
      c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧ Monotone c ∧
      ∀ (j : ℤ) (hj0 : (N : ℤ) - 1 ≤ j) (hj1 : j ≤ J),
        c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Cθ *
          ((if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
            (p / (p + n * (p - 2))) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / (p + n * (p - 2))) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p) ^ (1 / (2 - p))) ∧
        c ⟨j, by omega⟩ ≤
          Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k := by
  have hp0 := PParabolic.Capacity.Internal.Necessity.source_exponent_pos n p hn hpc
  refine ⟨fun j hj0 hj1 => ⟨PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b j) j (hb j hj0 hj1),
    PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p (b j) j hp0 (hb j hj0 hj1)⟩, ?_⟩
  exact PParabolic.Capacity.Internal.Necessity.finite_intrinsic_recurrence_original n N J p C0 Cθ b
    (fun j => PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j) hn hpc hp hJ hC0 hCθ hb
    (fun j hj0 hj1 => PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b j) j (hb j hj0 hj1))
    (fun j hj0 hj1 => PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p (b j) j hp0 (hb j hj0 hj1))

end Wiener.Necessity
