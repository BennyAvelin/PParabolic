/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import PParabolic.Boundary.API.IntrinsicCriterion
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.IncrementScale
public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.SignedClock

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.Admissibility

/-! Summability of the retained and discarded increments by signed clock fibers. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped ENNReal

namespace PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

/-- (manuscript, `sec:g-rough-sec`): Remove retained terms from the fixed sequence. -/
noncomputable def discardedIncrement (p : ℝ) (q : ℕ → ℝ) (k : ℕ) : ℝ := by
  letI discardedIncrementDecidable : Decidable (is_retained_clock_index p q k) :=
    Classical.propDecidable _
  exact if is_retained_clock_index p q k then 0 else q k

private theorem discarded_geometric_identity (p : ℝ) (hp : 2 < p) (k : ℕ) :
    (2 : ℝ) ^ ((3 - p * (k : ℝ)) / (p - 2)) =
      (2 : ℝ) ^ (3 / (p - 2)) * ((2 : ℝ) ^ (-p / (p - 2))) ^ k := by
  have hden : p - 2 ≠ 0 := ne_of_gt (by linarith)
  have hexp : (3 - p * (k : ℝ)) / (p - 2) =
      3 / (p - 2) + (-p / (p - 2)) * (k : ℝ) := by
    field_simp
    ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

private theorem discarded_value_bound (p : ℝ) (hp : 2 < p)
    (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) (k : ℕ) :
    discardedIncrement p q k ≤
      (2 : ℝ) ^ (3 / (p - 2)) * ((2 : ℝ) ^ (-p / (p - 2))) ^ k := by
  by_cases hret : is_retained_clock_index p q k
  · simp [discardedIncrement, hret]
    positivity
  · by_cases hqpos : 0 < q k
    · let J : ℤ := signedClock p k (q k)
      have hJnot : ¬ 3 ≤ J := by
        intro hJ
        exact hret ⟨hqpos, by simpa [J] using hJ⟩
      have hJlt : J < 3 := lt_of_not_ge hJnot
      have hJplus : J + 1 ≤ 3 := Int.lt_iff_add_one_le.1 hJlt
      have hJle : J ≤ 2 := by linarith
      have hJleR : (J : ℝ) ≤ 2 := by exact_mod_cast hJle
      have hclock := signed_clock_bounds p hp k (q k) hqpos
      have hupper : q k < (2 : ℝ) ^ ((J + 1 - p * (k : ℝ)) / (p - 2)) := by
        simpa [J] using hclock.2.2.2
      have hden : 0 < p - 2 := by linarith
      have hexp : (J + 1 - p * (k : ℝ)) / (p - 2) ≤
          (3 - p * (k : ℝ)) / (p - 2) := by
        have hJplus : (J : ℝ) + 1 ≤ 3 := by linarith
        apply div_le_div_of_nonneg_right _ hden.le
        linarith
      have hpow := Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) hexp
      have hmajor : q k ≤ (2 : ℝ) ^ ((3 - p * (k : ℝ)) / (p - 2)) :=
        hupper.le.trans hpow
      have hmajor' := hmajor.trans_eq (discarded_geometric_identity p hp k)
      simpa [discardedIncrement, hret] using hmajor'
    · have hqzero : q k = 0 := le_antisymm (le_of_not_gt hqpos) (hq k)
      simp [discardedIncrement, hret, hqzero]
      positivity

/-- (manuscript, `sec:g-rough-sec`): The discarded part of any fixed nonnegative
increment sequence has the stated geometric majorant and is summable. -/
theorem summable_discarded_increments (p : ℝ) (hp : 2 < p) (q : ℕ → ℝ)
    (hq : ∀ k, 0 ≤ q k) :
    (∀ k : ℕ,
      discardedIncrement p q k ≤
        (2 : ℝ) ^ (3 / (p - 2)) * ((2 : ℝ) ^ (-p / (p - 2))) ^ k) ∧
      Summable (discardedIncrement p q) := by
  constructor
  · intro k
    exact discarded_value_bound p hp q hq k
  · have hden : 0 < p - 2 := by linarith
    have hexp : -p / (p - 2) < 0 := by
      apply div_neg_of_neg_of_pos
      · linarith
      · exact hden
    have hrho0 : 0 ≤ (2 : ℝ) ^ (-p / (p - 2)) := by positivity
    have hrho1 : (2 : ℝ) ^ (-p / (p - 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
    have hmajor : Summable fun k : ℕ =>
        (2 : ℝ) ^ (3 / (p - 2)) * ((2 : ℝ) ^ (-p / (p - 2))) ^ k := by
      exact (summable_geometric_of_lt_one hrho0 hrho1).mul_left _
    have hnonneg : ∀ k : ℕ, 0 ≤ discardedIncrement p q k := by
      intro k
      by_cases hret : is_retained_clock_index p q k
      · simp [discardedIncrement, hret]
      · simp only [discardedIncrement, if_neg hret]
        exact hq k
    exact Summable.of_nonneg_of_le hnonneg
      (discarded_value_bound p hp q hq) hmajor

/-- (manuscript, `sec:g-rough-sec`):
the geometric decay ratio for increments sharing one signed-clock fiber. -/
def clockFiberRatio (p : ℝ) : ℝ := (2 : ℝ) ^ (-p / (p - 2))

section
local instance instDecidablePredClassical (P : ℕ → Prop) : DecidablePred P :=
  fun k => Classical.propDecidable (P k)

/-- (manuscript, `sec:g-rough-sec`): In every nonempty retained fiber, choose one
least index and bound all increments in that fiber by its geometric tail. -/
theorem exists_least_clock_fiber_index (p : ℝ) (hp : 2 < p) (q : ℕ → ℝ) (j : ℕ)
    (hnonempty : (clockFiber p q j).Nonempty) :
    0 < clockFiberRatio p ∧ clockFiberRatio p < 1 ∧
      ∃ k_j : {k : ℕ // is_retained_clock_index p q k},
        k_j ∈ clockFiber p q j ∧
          (∀ k : {k : ℕ // is_retained_clock_index p q k},
            k ∈ clockFiber p q j → k_j.1 ≤ k.1) ∧
          (∀ k : {k : ℕ // is_retained_clock_index p q k},
            k ∈ clockFiber p q j →
              q k.1 ≤ (2 : ℝ) ^ (1 / (p - 2)) *
                clockFiberRatio p ^ (k.1 - k_j.1) * q k_j.1) := by
  let Fiber := clockFiber p q j
  let Pred : ℕ → Prop := fun m => ∃ k : {k : ℕ // is_retained_clock_index p q k},
    k ∈ Fiber ∧ k.1 = m
  have hPred : ∃ m, Pred m := by
    rcases hnonempty with ⟨k, hk⟩
    exact ⟨k.1, k, hk, rfl⟩
  let m := Nat.find hPred
  have hm : Pred m := Nat.find_spec hPred
  rcases hm with ⟨k_j, hk_j, hkm⟩
  have hrho_pos : 0 < clockFiberRatio p := by
    dsimp [clockFiberRatio]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hden : 0 < p - 2 := by linarith
  have hrho_lt : clockFiberRatio p < 1 := by
    dsimp [clockFiberRatio]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ))
    exact div_neg_of_neg_of_pos (by linarith) hden
  refine ⟨hrho_pos, hrho_lt, k_j, hk_j, ?_, ?_⟩
  · intro k hk
    have hkPred : Pred k.1 := ⟨k, hk, rfl⟩
    have hmin : m ≤ k.1 := Nat.find_min' hPred hkPred
    rw [← hkm] at hmin
    exact hmin
  · intro k hk
    have hclock := (retained_clock_spec p q hp).1 k.1 k.2.1
    have hclock_cast := (retained_clock_spec p q hp).2 k
    have hfiber : retainedClock p q k = j := hk
    have hJ :
        (signedClock p k.1 (q k.1) : ℝ) = (j : ℝ) := by
      rw [← hclock_cast.2, hfiber]
      simp
    have hqlo :
        (2 : ℝ) ^ (((j : ℝ) - p * (k.1 : ℝ)) / (p - 2)) ≤ q k.1 := by
      simpa only [hJ] using hclock.2.2.1
    have hqhi :
        q k.1 < (2 : ℝ) ^ (((j : ℝ) + 1 - p * (k.1 : ℝ)) / (p - 2)) := by
      simpa only [hJ] using hclock.2.2.2
    have hclock0 := (retained_clock_spec p q hp).1 k_j.1 k_j.2.1
    have hclock_cast0 := (retained_clock_spec p q hp).2 k_j
    have hfiber0 : retainedClock p q k_j = j := hk_j
    have hJ0 :
        (signedClock p k_j.1 (q k_j.1) : ℝ) = (j : ℝ) := by
      rw [← hclock_cast0.2, hfiber0]
      simp
    have hqlo0 :
        (2 : ℝ) ^ (((j : ℝ) - p * (k_j.1 : ℝ)) / (p - 2)) ≤ q k_j.1 := by
      simpa only [hJ0] using hclock0.2.2.1
    have hmin : k_j.1 ≤ k.1 := by
      have hkPred : Pred k.1 := ⟨k, hk, rfl⟩
      have hmle : m ≤ k.1 := Nat.find_min' hPred hkPred
      rw [← hkm] at hmle
      exact hmle
    let d : ℕ := k.1 - k_j.1
    have hdiff : (d : ℝ) = (k.1 : ℝ) - (k_j.1 : ℝ) := by
      dsimp [d]
      rw [Nat.cast_sub hmin]
    have hkcast : (k.1 : ℝ) = (k_j.1 : ℝ) + (d : ℝ) := by
      rw [hdiff]
      ring
    let α : ℝ := 1 / (p - 2)
    let β : ℝ := -p / (p - 2)
    have hexp :
        ((j : ℝ) + 1 - p * (k.1 : ℝ)) / (p - 2) =
          α + β * (d : ℝ) + ((j : ℝ) - p * (k_j.1 : ℝ)) / (p - 2) := by
      rw [hkcast]
      dsimp [α, β]
      ring
    have hpowd : clockFiberRatio p ^ d = (2 : ℝ) ^ (β * (d : ℝ)) := by
      dsimp [clockFiberRatio, β]
      calc
        ((2 : ℝ) ^ (-p / (p - 2))) ^ d =
            ((2 : ℝ) ^ (-p / (p - 2))) ^ (d : ℝ) := by
              rw [← Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((-p / (p - 2)) * (d : ℝ)) := by
              rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    have hgeom :
        (2 : ℝ) ^ (((j : ℝ) + 1 - p * (k.1 : ℝ)) / (p - 2)) =
          (2 : ℝ) ^ α * clockFiberRatio p ^ d *
            (2 : ℝ) ^ (((j : ℝ) - p * (k_j.1 : ℝ)) / (p - 2)) := by
      calc
        _ = (2 : ℝ) ^ (α + β * (d : ℝ) +
            ((j : ℝ) - p * (k_j.1 : ℝ)) / (p - 2)) := by rw [hexp]
        _ = (2 : ℝ) ^ (α + β * (d : ℝ)) *
            (2 : ℝ) ^ (((j : ℝ) - p * (k_j.1 : ℝ)) / (p - 2)) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = ((2 : ℝ) ^ α * (2 : ℝ) ^ (β * (d : ℝ))) *
            (2 : ℝ) ^ (((j : ℝ) - p * (k_j.1 : ℝ)) / (p - 2)) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = _ := by rw [← hpowd]
    have hfactor : 0 ≤ (2 : ℝ) ^ α * clockFiberRatio p ^ d :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg hrho_pos.le _)
    calc
      q k.1 ≤ (2 : ℝ) ^ (((j : ℝ) + 1 - p * (k.1 : ℝ)) / (p - 2)) := hqhi.le
      _ = (2 : ℝ) ^ α * clockFiberRatio p ^ d *
          (2 : ℝ) ^ (((j : ℝ) - p * (k_j.1 : ℝ)) / (p - 2)) := hgeom
      _ ≤ (2 : ℝ) ^ α * clockFiberRatio p ^ d * q k_j.1 :=
            mul_le_mul_of_nonneg_left hqlo0 hfactor
      _ = (2 : ℝ) ^ (1 / (p - 2)) * clockFiberRatio p ^
            (k.1 - k_j.1) * q k_j.1 := by
              simp only [α, d]
end

/-- (manuscript, `sec:g-rough-sec`): The ENNReal sum of the fixed forward increments
in a retained clock fiber is bounded by the geometric multiple of the literal
intrinsic Wiener supremum. -/
theorem tsum_clock_fiber_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a) (j : ℕ) :
    let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
    let q := scaledWienerDensity
      (incrementScale hn p hp hpn Cstar) a p hp D hD
    (∑' k : {k : {k : ℕ // is_retained_clock_index p.val q k} //
        k ∈ clockFiber p.val q j}, ENNReal.ofReal (q k.val.val)) ≤
      ENNReal.ofReal
        ((2 : ℝ) ^ (1 / (p.val - 2)) *
          PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j /
            (1 - clockFiberRatio p.val)) := by
  dsimp only
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
  let q : ℕ → ℝ := scaledWienerDensity
    (incrementScale hn p hp hpn Cstar) a p hp D hD
  let Fiber := clockFiber p.val q j
  let alpha : ℝ := (2 : ℝ) ^ (1 / (p.val - 2))
  let rho : ℝ := clockFiberRatio p.val
  let omega : ℝ := PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j
  have hfiber : Fiber.Nonempty ∨ Fiber = ∅ := by
    by_cases h : Fiber.Nonempty
    · exact Or.inl h
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp h)
  rcases hfiber with hnonempty | hempty
  · obtain ⟨hrho_pos, hrho_lt, kj, hkj_mem, hmin, hpoint⟩ :=
      exists_least_clock_fiber_index p.val hp q j hnonempty
    have hkj_clock : retainedClock p.val q kj = j := by
      change retainedClock p.val q kj = j at hkj_mem
      exact hkj_mem
    have hadmissible := increment_le_intrinsic_wiener_term hn p hp hpn L Cstar hL hC
      D hD hDb h0 a ha
    dsimp only at hadmissible
    have hqkj_le_omega : q kj.val ≤ omega := by
      simpa only [T, q, omega, hkj_clock] using (hadmissible kj).2
    have hp2 : 0 < p.val - 2 := by
      linarith
    have halpha : 0 < alpha := by
      dsimp [alpha]
      exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
    have hden : 0 < 1 - rho := by
      dsimp [rho]
      linarith [hrho_lt]
    let F := {k : {k : ℕ // is_retained_clock_index p.val q k} //
      k ∈ Fiber}
    let offset : F → ℕ := fun k => k.val.val - kj.val
    have hinj : Function.Injective offset := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      dsimp [offset] at hxy
      have hx := hmin x.val x.property
      have hy := hmin y.val y.property
      omega
    let g : ℕ → ℝ := fun m => alpha * rho ^ m * q kj.val
    have hgeom_summable : Summable (fun m : ℕ => rho ^ m) :=
      summable_geometric_of_lt_one hrho_pos.le hrho_lt
    have hg_summable : Summable g := by
      have hs := hgeom_summable.mul_left (alpha * q kj.val)
      apply hs.congr
      intro m
      dsimp [g]
      ring
    have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := by
      intro m
      dsimp [g]
      exact mul_nonneg (mul_nonneg halpha.le (pow_nonneg hrho_pos.le _))
        (le_of_lt kj.property.1)
    have hgeom_real : (∑' m : ℕ, g m) = alpha * q kj.val / (1 - rho) := by
      calc
        (∑' m : ℕ, g m) = ∑' m : ℕ, (alpha * q kj.val) * rho ^ m := by
          congr 1
          funext m
          dsimp [g]
          ring
        _ = alpha * q kj.val * ∑' m : ℕ, rho ^ m := tsum_mul_left
        _ = alpha * q kj.val / (1 - rho) := by
          rw [show rho = clockFiberRatio p.val by rfl,
            tsum_geometric_of_lt_one hrho_pos.le hrho_lt]
          simp only [div_eq_mul_inv]
    have hgeom_enn :
        (∑' m : ℕ, ENNReal.ofReal (g m)) =
          ENNReal.ofReal (alpha * q kj.val / (1 - rho)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summable, hgeom_real]
    have hterm : ∀ k : F,
        ENNReal.ofReal (q k.val.val) ≤
          ENNReal.ofReal (g (offset k)) := by
      intro k
      apply ENNReal.ofReal_le_ofReal
      simpa only [g, offset, alpha, rho, clockFiberRatio] using
        hpoint k.val k.property
    have hsum_geom :
        (∑' k : F, ENNReal.ofReal (g (offset k))) ≤
          ∑' m : ℕ, ENNReal.ofReal (g m) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj (fun m => ENNReal.ofReal (g m))
    have hsum_le := (ENNReal.tsum_le_tsum hterm).trans hsum_geom
    have hreal_bound : alpha * q kj.val / (1 - rho) ≤ alpha * omega / (1 - rho) := by
      apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left hqkj_le_omega halpha.le
      · exact le_of_lt hden
    calc
      (∑' k : F, ENNReal.ofReal (q k.val.val)) ≤
          ∑' m : ℕ, ENNReal.ofReal (g m) := hsum_le
      _ = ENNReal.ofReal (alpha * q kj.val / (1 - rho)) := hgeom_enn
      _ ≤ ENNReal.ofReal (alpha * omega / (1 - rho)) :=
        ENNReal.ofReal_le_ofReal hreal_bound
  · have hsum_zero :
        (∑' k : {k : {k : ℕ // is_retained_clock_index p.val q k} //
          k ∈ Fiber}, ENNReal.ofReal (q k.val.val)) = 0 := by
      have hno : ¬ Fiber.Nonempty := by
        rw [hempty]
        simp
      apply ENNReal.tsum_eq_zero.mpr
      intro k
      exact False.elim (hno ⟨k.val, k.property⟩)
    rw [hsum_zero]
    exact bot_le

/-- (manuscript, `sec:g-rough-sec`):
retain the fixed increment exactly on its positive, high-clock indices and
extend it by zero elsewhere. -/
noncomputable def retainedIncrement (p : ℝ) (q : ℕ → ℝ) (k : ℕ) : ℝ := by
  letI teTe2RetainedValueDecidable : Decidable (is_retained_clock_index p q k) :=
    Classical.propDecidable _
  exact if is_retained_clock_index p q k then q k else 0

/-- (manuscript, `sec:g-rough-sec`): Summability of the fixed intrinsic Wiener
supremum makes the retained increments summable after zero extension. The
retained subtype is regrouped by its clock in `ENNReal` before real summability
is inferred, so its fibers may be infinite and noncontiguous. -/
theorem summable_retained_increments {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a) :
    let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar D hD hDb h0
    let q := scaledWienerDensity
      (incrementScale hn p hp hpn Cstar) a p hp D hD
    let omega := fun j : ℕ =>
      PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j
    Summable omega → Summable (fun k : ℕ => retainedIncrement p.val q k) := by
  dsimp only
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar D hD hDb h0
  let q : ℕ → ℝ := scaledWienerDensity
    (incrementScale hn p hp hpn Cstar) a p hp D hD
  let omega : ℕ → ℝ := fun j =>
    PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j
  intro homega

  let S : Set ℕ := {k | is_retained_clock_index p.val q k}
  let R : Type := {k : ℕ // k ∈ S}
  let alpha : ℝ := (2 : ℝ) ^ (1 / (p.val - 2))
  let rho : ℝ := clockFiberRatio p.val
  let C : ℝ := alpha / (1 - rho)

  have hpminus : 0 < p.val - 2 := by linarith
  have hrhoPos : 0 < rho := by
    dsimp [rho, clockFiberRatio]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hrhoExp : -p.val / (p.val - 2) < 0 := by
    apply div_neg_of_neg_of_pos
    · linarith
    · exact hpminus
  have hrhoLt : rho < 1 := by
    dsimp [rho, clockFiberRatio]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ)) hrhoExp
  have hden : 0 < 1 - rho := by linarith
  have halpha : 0 < alpha := by
    dsimp [alpha]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hCoeffPos : 0 < C := div_pos halpha hden

  have hωnonneg : ∀ j : ℕ, 0 ≤ omega j := by
    intro j
    dsimp [omega]
    exact (PParabolic.Capacity.Sufficiency.intrinsic_wiener_term_bounds hn p (Or.inr hp) T a ha j).1
  have hscaledSummable : Summable (fun j : ℕ => C * omega j) := homega.mul_left C
  have hscaledNonneg : ∀ j : ℕ, 0 ≤ C * omega j := by
    intro j
    exact mul_nonneg hCoeffPos.le (hωnonneg j)

  have hfiberBound (j : ℕ) :
      (∑' k : {k : R // k ∈ clockFiber p.val q j},
        ENNReal.ofReal (q k.1.1)) ≤ ENNReal.ofReal (C * omega j) := by
    have h := tsum_clock_fiber_le hn p hp hpn L Cstar hL hCstar D hD hDb h0 a ha j
    dsimp only [T, q, omega] at h
    have hfactor : C * omega j =
        (2 : ℝ) ^ (1 / (p.val - 2)) * omega j / (1 - rho) := by
      dsimp [C, alpha]
      ring
    rw [← hfactor] at h
    exact h

  let g : R → ℕ := fun k => retainedClock p.val q k
  have hfiberIff (j : ℕ) (k : R) :
      k ∈ clockFiber p.val q j ↔ k ∈ g ⁻¹' ({j} : Set ℕ) := by
    change retainedClock p.val q k = j ↔
      retainedClock p.val q k ∈ ({j} : Set ℕ)
    simp
  let fiberEquiv (j : ℕ) :
      {k : R // k ∈ clockFiber p.val q j} ≃
        {k : R // k ∈ g ⁻¹' ({j} : Set ℕ)} :=
    { toFun := fun k => ⟨k.1, (hfiberIff j k.1).mp k.2⟩
      invFun := fun k => ⟨k.1, (hfiberIff j k.1).mpr k.2⟩
      left_inv := by intro k; cases k; rfl
      right_inv := by intro k; cases k; rfl }
  have hfiberTsum (j : ℕ) :
      (∑' k : {k : R // k ∈ clockFiber p.val q j},
        ENNReal.ofReal (q k.1.1)) =
      ∑' k : {k : R // k ∈ g ⁻¹' ({j} : Set ℕ)},
        ENNReal.ofReal (q k.1.1) := by
    simpa [fiberEquiv, g] using
      (Equiv.tsum_eq (fiberEquiv j)
        (fun k : {k : R // k ∈ g ⁻¹' ({j} : Set ℕ)} => ENNReal.ofReal (q k.1.1)))

  have hregroup :
      (∑' k : R, ENNReal.ofReal (q k.1)) =
        ∑' j : ℕ, ∑' k : {k : R // k ∈ clockFiber p.val q j},
          ENNReal.ofReal (q k.1.1) := by
    calc
      (∑' k : R, ENNReal.ofReal (q k.1)) =
          ∑' j : ℕ, ∑' k : {k : R // k ∈ g ⁻¹' ({j} : Set ℕ)},
            ENNReal.ofReal (q k.1.1) :=
        (ENNReal.tsum_fiberwise
        (fun k : R => ENNReal.ofReal (q k.1))
        g).symm
      _ = ∑' j : ℕ, ∑' k : {k : R // k ∈ clockFiber p.val q j},
            ENNReal.ofReal (q k.1.1) := by
        apply tsum_congr
        intro j
        exact (hfiberTsum j).symm

  have hretainedBound :
      (∑' k : R, ENNReal.ofReal (q k.1)) ≤
        ENNReal.ofReal (∑' j : ℕ, C * omega j) := by
    calc
      (∑' k : R, ENNReal.ofReal (q k.1)) =
          ∑' j : ℕ, ∑' k : {k : R // k ∈ clockFiber p.val q j},
            ENNReal.ofReal (q k.1.1) := hregroup
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C * omega j) :=
        ENNReal.tsum_le_tsum hfiberBound
      _ = ENNReal.ofReal (∑' j : ℕ, C * omega j) :=
        (ENNReal.ofReal_tsum_of_nonneg hscaledNonneg hscaledSummable).symm

  have hzeroExtend :
      (∑' k : R, ENNReal.ofReal (q k.1)) =
        ∑' k : ℕ, ENNReal.ofReal (retainedIncrement p.val q k) := by
    calc
      (∑' k : R, ENNReal.ofReal (q k.1)) =
          ∑' k : ℕ,
            Set.indicator S
              (fun k => ENNReal.ofReal (q k)) k :=
        tsum_subtype S
          (fun k => ENNReal.ofReal (q k))
      _ = ∑' k : ℕ, ENNReal.ofReal (retainedIncrement p.val q k) := by
        apply tsum_congr
        intro k
        by_cases hk : is_retained_clock_index p.val q k
        · have hmem : k ∈ S := by simpa [S] using hk
          rw [Set.indicator_of_mem hmem]
          simp [retainedIncrement, hk]
        · have hnot : k ∉ S := by simpa [S] using hk
          simp [Set.indicator, hnot, retainedIncrement, hk]

  have htotalBound :
      (∑' k : ℕ, ENNReal.ofReal (retainedIncrement p.val q k)) ≤
        ENNReal.ofReal (∑' j : ℕ, C * omega j) := by
    rw [← hzeroExtend]
    exact hretainedBound
  have htotalNeTop :
      (∑' k : ℕ, ENNReal.ofReal (retainedIncrement p.val q k)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htotalBound

  have htoReal (k : ℕ) :
      (ENNReal.ofReal (retainedIncrement p.val q k)).toReal =
        retainedIncrement p.val q k := by
    by_cases hk : is_retained_clock_index p.val q k
    · simp [retainedIncrement, hk, hk.1.le]
    · simp [retainedIncrement, hk]
  simpa only [htoReal] using ENNReal.summable_toReal htotalNeTop

end PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

end
