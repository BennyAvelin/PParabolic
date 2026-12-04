/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.Basic
public import PParabolic.Regularity.Singular.Extinction.ODE
public import PParabolic.Regularity.Singular.Extinction.Torsion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

/-! Positivity and exact structural extinction scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularExtinctionConstant_pos {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val < 2) : 0 < PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp := by
  unfold PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant
  apply div_pos (Real.rpow_pos_of_pos (by norm_num) _)
  apply mul_pos
  · apply Real.rpow_pos_of_pos
    exact sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num)
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  · exact mul_pos (sub_pos.mpr hp) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p)



theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.physical_extinction_delay {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : p.val < 2) (R a : ℝ) (hR : 0 < R) (ha : 0 ≤ a) :
    (7 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p *
        (a / ((7 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - (6 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)) ^ (2 - p.val) /
          ((2 - p.val) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) =
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp * R ^ p.val * a ^ (2 - p.val) := by
  have hd : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)
  have hg : 0 < (7 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - (6 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p :=
    sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) hd)
  have hm : (7 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - (6 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p =
      ((7 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - (6 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) * R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) hR.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hR.le]
    ring
  have hRadius : R ^ p.val =
      R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p / R ^ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p * (2 - p.val)) := by
    rw [← Real.rpow_sub hR, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_scaling]
  rw [Real.div_rpow ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGap_pos p hR).le, hm,
    Real.mul_rpow hg.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) hR.le, hRadius]
  unfold PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant
  field_simp
end Wiener.LocalEnergy.Singular

