/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Analysis.Series.DyadicRadius

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Signed dyadic clocks and the intrinsic radius bin for the forward Wiener proof. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

/-- (manuscript, `sec:g-rough-sec`): The real clock
`p k + (p - 2) log₂(q)`, retaining its signed meaning for every real `q`. -/
def logClock (p : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  p * (k : ℝ) + (p - 2) * Real.logb 2 q

/-- (manuscript, `sec:g-rough-sec`): The signed floor
of `logClock`. -/
def signedClock (p : ℝ) (k : ℕ) (q : ℝ) : ℤ :=
  ⌊logClock p k q⌋

/-- (manuscript, `sec:g-rough-sec`): Retain exactly
positive increments whose signed clock is at least three. -/
def is_retained_clock_index (p : ℝ) (q : ℕ → ℝ) (k : ℕ) : Prop :=
  0 < q k ∧ 3 ≤ signedClock p k (q k)

/-- (manuscript, `sec:g-rough-sec`):
the natural clock on the retained subtype, obtained from its nonnegative signed floor. -/
def retainedClock (p : ℝ) (q : ℕ → ℝ)
    (k : {k : ℕ // is_retained_clock_index p q k}) : ℕ :=
  (signedClock p k.1 (q k.1)).toNat

/-- (manuscript, `sec:g-rough-sec`): The fiber of the
retained natural clock for the same fixed increment sequence `q`. -/
def clockFiber (p : ℝ) (q : ℕ → ℝ) (j : ℕ) :
    Set {k : ℕ // is_retained_clock_index p q k} :=
  {k | retainedClock p q k = j}

/-- (manuscript, `sec:g-rough-sec`): The floor bounds
and their positive-base logarithmic inversions at a positive increment. -/
theorem signed_clock_bounds (p : ℝ) (hp : 2 < p) (k : ℕ) (q : ℝ)
    (hq : 0 < q) :
    let J := signedClock p k q
    let θ := logClock p k q
    (J : ℝ) ≤ θ ∧ θ < (J : ℝ) + 1 ∧
      (2 : ℝ) ^ (((J : ℝ) - p * (k : ℝ)) / (p - 2)) ≤ q ∧
      q < (2 : ℝ) ^ (((J : ℝ) + 1 - p * (k : ℝ)) / (p - 2)) := by
  let θ : ℝ := logClock p k q
  let J : ℤ := signedClock p k q
  have hfloor_lo : (J : ℝ) ≤ θ := by
    dsimp [J, θ, signedClock]
    exact Int.floor_le _
  have hfloor_hi : θ < (J : ℝ) + 1 := by
    dsimp [J, θ, signedClock]
    exact Int.lt_floor_add_one _
  have hden : 0 < p - 2 := by linarith
  have hlog_lo : ((J : ℝ) - p * (k : ℝ)) / (p - 2) ≤ Real.logb 2 q := by
    apply (div_le_iff₀ hden).2
    dsimp [J, θ, signedClock, logClock] at hfloor_lo ⊢
    linarith
  have hlog_hi : Real.logb 2 q < ((J : ℝ) + 1 - p * (k : ℝ)) / (p - 2) := by
    apply (lt_div_iff₀ hden).2
    dsimp [J, θ, signedClock, logClock] at hfloor_hi ⊢
    linarith
  have hq_lo :
      (2 : ℝ) ^ (((J : ℝ) - p * (k : ℝ)) / (p - 2)) ≤ q :=
    (Real.le_logb_iff_rpow_le (by norm_num : 1 < (2 : ℝ)) hq).1 hlog_lo
  have hq_hi :
      q < (2 : ℝ) ^ (((J : ℝ) + 1 - p * (k : ℝ)) / (p - 2)) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : 1 < (2 : ℝ)) hq).1 hlog_hi
  exact ⟨hfloor_lo, hfloor_hi, hq_lo, hq_hi⟩

/-- (manuscript, `sec:g-rough-sec`):
for one fixed sequence, give the signed floor bounds at every positive term and the
natural-clock and cast identities at every retained index. -/
theorem retained_clock_spec (p : ℝ) (q : ℕ → ℝ) (hp : 2 < p) :
    (∀ k : ℕ, ∀ _hq : 0 < q k,
      let J := signedClock p k (q k)
      let θ := logClock p k (q k)
      (J : ℝ) ≤ θ ∧ θ < (J : ℝ) + 1 ∧
        (2 : ℝ) ^ (((J : ℝ) - p * (k : ℝ)) / (p - 2)) ≤ q k ∧
        q k < (2 : ℝ) ^ (((J : ℝ) + 1 - p * (k : ℝ)) / (p - 2))) ∧
    (∀ k : {k : ℕ // is_retained_clock_index p q k},
      3 ≤ retainedClock p q k ∧
        (retainedClock p q k : ℤ) = signedClock p k.1 (q k.1)) := by
  constructor
  · intro k hq
    exact signed_clock_bounds p hp k (q k) hq
  · intro k
    rcases k.property with ⟨_, hJ⟩
    let J : ℤ := signedClock p k.1 (q k.1)
    change 3 ≤ J.toNat ∧ (J.toNat : ℤ) = J
    have hJ_nonneg : 0 ≤ J := le_trans (by norm_num : (0 : ℤ) ≤ 3) hJ
    have hJ_cast : (J.toNat : ℤ) = J := Int.toNat_of_nonneg hJ_nonneg
    refine ⟨?_, hJ_cast⟩
    have hthree : (3 : ℤ) ≤ (J.toNat : ℤ) := by
      rw [hJ_cast]
      exact hJ
    exact Int.ofNat_le.mp hthree


/-- (manuscript, `sec:g-rough-sec`). At a retained signed clock, the exact
intrinsic radius lies in its dyadic bin, with a strict upper endpoint. -/
theorem intrinsic_radius_mem_signed_clock_bin (p : PParabolic.Exponent) (hp : 2 < p.val)
    (k : ℕ) (q : ℝ) (hq : 0 < q)
    (hJ : 3 ≤ signedClock p.val k q) :
    let J := signedClock p.val k q
    let θ := logClock p.val k q
    let j := J.toNat
    PParabolic.intrinsicRadius p j q hq =
        PParabolic.Analysis.dyadicRadius k * (2 : ℝ) ^ ((θ - (J : ℝ)) / p.val) ∧
      PParabolic.Analysis.dyadicRadius k ≤ PParabolic.intrinsicRadius p j q hq ∧
      PParabolic.intrinsicRadius p j q hq <
        (2 : ℝ) ^ (1 / p.val) * PParabolic.Analysis.dyadicRadius k := by
  dsimp only
  let J : ℤ := signedClock p.val k q
  let θ : ℝ := logClock p.val k q
  let j : ℕ := J.toNat
  have hp0 : 0 < p.val := lt_trans (by norm_num) hp
  have hJnonneg : 0 ≤ J := by
    dsimp [J]
    exact le_trans (by norm_num : (0 : ℤ) ≤ 3) hJ
  have hcast : (j : ℤ) = J := by
    dsimp [j]
    exact Int.toNat_of_nonneg hJnonneg
  have hcastR : (j : ℝ) = (J : ℝ) := by
    calc
      (j : ℝ) = ((j : ℤ) : ℝ) := by simp
      _ = (J : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hfloor := signed_clock_bounds p.val hp k q hq
  have hfloor_lo : (J : ℝ) ≤ θ := by
    simpa only [J, θ] using hfloor.1
  have hfloor_hi : θ < (J : ℝ) + 1 := by
    simpa only [J, θ] using hfloor.2.1
  have hdiff : 0 ≤ θ - (J : ℝ) ∧ θ - (J : ℝ) < 1 := by
    constructor <;> linarith
  let e : ℝ := (θ - (J : ℝ)) / p.val
  have he0 : 0 ≤ e := div_nonneg hdiff.1 hp0.le
  have he1 : e < 1 / p.val := by
    dsimp [e]
    have hinv : (1 / p.val) * p.val = 1 := by
      field_simp [hp0.ne']
    apply (div_lt_iff₀ hp0).2
    simpa only [hinv] using hdiff.2
  have hqlog : (2 : ℝ) ^ Real.logb 2 q = q := by
    exact Real.rpow_logb (by norm_num) (by norm_num) hq
  have htime : PParabolic.intrinsicTime j = (2 : ℝ) ^ (-(J : ℝ)) := by
    rw [PParabolic.intrinsicTime]
    calc
      ((2 : ℝ)⁻¹) ^ j = ((2 : ℝ) ^ j)⁻¹ := by rw [inv_pow]
      _ = ((2 : ℝ) ^ (j : ℝ))⁻¹ := by rw [← Real.rpow_natCast]
      _ = (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
      _ = (2 : ℝ) ^ (-(J : ℝ)) := by rw [hcastR]
  have hbase : q ^ (p.val - 2) * PParabolic.intrinsicTime j =
      (2 : ℝ) ^ (θ - p.val * (k : ℝ) - (J : ℝ)) := by
    rw [← hqlog, htime, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < (2 : ℝ))]
    congr 1
    dsimp [θ, logClock]
    ring
  have hR : PParabolic.Analysis.dyadicRadius k = (2 : ℝ) ^ (-(k : ℝ)) := by
    change ((2 : ℝ)⁻¹) ^ k = (2 : ℝ) ^ (-(k : ℝ))
    calc
      ((2 : ℝ)⁻¹) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [inv_pow]
      _ = ((2 : ℝ) ^ (k : ℝ))⁻¹ := by rw [← Real.rpow_natCast]
      _ = (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
  have hRpos : 0 < PParabolic.Analysis.dyadicRadius k := by
    rw [PParabolic.Analysis.dyadicRadius]
    exact pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) k
  have hrad : PParabolic.intrinsicRadius p j q hq =
      PParabolic.Analysis.dyadicRadius k * (2 : ℝ) ^ e := by
    calc
      PParabolic.intrinsicRadius p j q hq =
          (q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) := rfl
      _ = (2 : ℝ) ^ ((θ - p.val * (k : ℝ) - (J : ℝ)) / p.val) := by
        rw [hbase, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
        congr 1
        field_simp [hp0.ne']
      _ = PParabolic.Analysis.dyadicRadius k * (2 : ℝ) ^ e := by
        rw [hR, ← Real.rpow_add (by norm_num : (0 : ℝ) < (2 : ℝ))]
        congr 1
        dsimp [e]
        field_simp [hp0.ne']
        ring
  have hfactor_lo : 1 ≤ (2 : ℝ) ^ e :=
    Real.one_le_rpow (by norm_num) he0
  have hfactor_hi : (2 : ℝ) ^ e < (2 : ℝ) ^ (1 / p.val) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) he1
  refine ⟨hrad, ?_, ?_⟩
  · calc
      PParabolic.Analysis.dyadicRadius k = PParabolic.Analysis.dyadicRadius k * 1 := by simp
      _ ≤ PParabolic.Analysis.dyadicRadius k * (2 : ℝ) ^ e :=
        mul_le_mul_of_nonneg_left hfactor_lo hRpos.le
      _ = PParabolic.intrinsicRadius p j q hq := hrad.symm
  · calc
      PParabolic.intrinsicRadius p j q hq =
          PParabolic.Analysis.dyadicRadius k * (2 : ℝ) ^ e := hrad
      _ < PParabolic.Analysis.dyadicRadius k * (2 : ℝ) ^ (1 / p.val) :=
        mul_lt_mul_of_pos_left hfactor_hi hRpos
      _ = (2 : ℝ) ^ (1 / p.val) * PParabolic.Analysis.dyadicRadius k := mul_comm _ _


end PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence
