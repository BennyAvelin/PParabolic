/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.MeanInequalities
namespace Wiener
end Wiener

public section
namespace Wiener
-- Real HolderConjugate requires both exponents finite and greater than one.
 theorem _root_.PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
    (p q ε a b : ℝ) (hpq : p.HolderConjugate q) (hε : 0 < ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ ε * a ^ p +
      ((p * ε) ^ (-q / p) / q) * b ^ q := by
  let s : ℝ := (p * ε) ^ (1 / p)
  have hp : 0 < p := hpq.pos
  have hs : 0 < s := Real.rpow_pos_of_pos (mul_pos hp hε) _
  have hsp : s ^ p = p * ε := by
    dsimp [s]
    rw [← Real.rpow_mul (le_of_lt (mul_pos hp hε))]
    rw [one_div_mul_cancel hp.ne', Real.rpow_one]
  have hsq : s ^ (-q) = (p * ε) ^ (-q / p) := by
    dsimp [s]
    rw [← Real.rpow_mul (le_of_lt (mul_pos hp hε))]
    congr 1
    ring
  have hy := Real.young_inequality_of_nonneg
    (mul_nonneg (le_of_lt hs) ha) (div_nonneg hb (le_of_lt hs)) hpq
  have heq : (s * a) * (b / s) = a * b := by field_simp
  rw [heq, Real.mul_rpow (le_of_lt hs) ha, hsp,
    Real.div_rpow hb (le_of_lt hs)] at hy
  rw [Real.rpow_neg (le_of_lt hs)] at hsq
  calc
    a * b ≤ p * ε * a ^ p / p + (b ^ q / s ^ q) / q := hy
    _ = ε * a ^ p + ((p * ε) ^ (-q / p) / q) * b ^ q := by
      rw [← hsq]
      field_simp
end Wiener
