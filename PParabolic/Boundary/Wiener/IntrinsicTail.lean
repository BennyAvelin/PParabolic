/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Equation.Scaling.IntrinsicGeometry

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Intrinsic-radius bounds and finite-prefix restoration for Wiener tails. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PParabolic

/-- Choose a uniform finite-prefix cutoff
for which the reference intrinsic radii are at most one, compare every smaller
increment's radius with the reference radius, and restore full summability from
the corresponding shifted tail. -/
theorem exists_intrinsic_radius_bound_and_summable_of_tail {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) :
    ∃ J : ℕ, 3 ≤ J ∧
      (∀ j : ℕ, J ≤ j → PParabolic.intrinsicRadius p j a ha ≤ 1) ∧
      (∀ j : ℕ, ∀ q : ℝ, ∀ hq : 0 < q, q ≤ a →
        PParabolic.intrinsicRadius p j q hq ≤ PParabolic.intrinsicRadius p j a ha) ∧
      (Summable (fun m : ℕ =>
          PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha (J + m)) →
        Summable (fun j : ℕ =>
          PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j)) := by
  have hpminus : 0 < p.val - 2 := by linarith
  have htime_tendsto :
      Filter.Tendsto (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbase_tendsto :
      Filter.Tendsto
        (fun j : ℕ => a ^ (p.val - 2) * ((2 : ℝ)⁻¹) ^ j)
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using htime_tendsto.const_mul (a ^ (p.val - 2))
  have hbase_eventually : ∀ᶠ j : ℕ in Filter.atTop,
      a ^ (p.val - 2) * ((2 : ℝ)⁻¹) ^ j < 1 :=
    hbase_tendsto.eventually (Iio_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hbase_eventually
  let J : ℕ := max 3 N
  have hJ3 : 3 ≤ J := le_max_left 3 N
  have hbase_le_one (j : ℕ) (hj : J ≤ j) :
      a ^ (p.val - 2) * ((2 : ℝ)⁻¹) ^ j ≤ 1 := by
    exact (hN j (le_trans (le_max_right 3 N) hj)).le
  refine ⟨J, hJ3, ?_, ?_, ?_⟩
  · intro j hj
    rw [PParabolic.intrinsicRadius, PParabolic.intrinsicTime]
    exact Real.rpow_le_one
      (mul_nonneg (Real.rpow_nonneg ha.le _) (by positivity))
      (hbase_le_one j hj)
      (by positivity)
  · intro j q hq hqa
    rw [PParabolic.intrinsicRadius, PParabolic.intrinsicTime,
      PParabolic.intrinsicRadius, PParabolic.intrinsicTime]
    apply Real.rpow_le_rpow
    · exact mul_nonneg (Real.rpow_nonneg hq.le _) (by positivity)
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hq.le hqa (by linarith)) (by positivity)
    · positivity
  · intro htail
    have htail' : Summable (fun m : ℕ =>
        PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha (m + J)) := by
      simpa only [Nat.add_comm] using htail
    exact (summable_nat_add_iff
      (f := fun j : ℕ => PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j)
      J).1 htail'

end PParabolic
