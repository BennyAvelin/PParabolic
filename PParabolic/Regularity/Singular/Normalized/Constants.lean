/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Literal normalization of the singular mass and lower-height constants.
 -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular.Lower

/-- The manuscript mass threshold is strictly positive. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_mass_threshold_pos (n : ℕ) (p cStar : ℝ) (hcStar : 0 < cStar) :
    0 < (6 / (cStar * (2 : ℝ) ^ (p - (n : ℝ) * (2 - p)))) ^ (1 / (2 - p)) :=
  Real.rpow_pos_of_pos (div_pos (by norm_num)
    (mul_pos hcStar (Real.rpow_pos_of_pos (by norm_num) _))) _

/-- Mass above that threshold puts the whole time neighborhood through 6
inside the critical-time range. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_critical_time_ge_six (n : ℕ) (p cStar m : ℝ)
    (hp : p < 2) (hcStar : 0 < cStar)
    (hm : (6 / (cStar * (2 : ℝ) ^ (p - (n : ℝ) * (2 - p)))) ^
      (1 / (2 - p)) ≤ m) :
    6 ≤ cStar * (2 : ℝ) ^ (p - (n : ℝ) * (2 - p)) * m ^ (2 - p) := by
  let A : ℝ := cStar * (2 : ℝ) ^ (p - (n : ℝ) * (2 - p))
  have hA : 0 < A := mul_pos hcStar (Real.rpow_pos_of_pos (by norm_num) _)
  have hbase : 0 < (6 : ℝ) / A := div_pos (by norm_num) hA
  have hpow : ((6 / A) ^ (1 / (2 - p))) ^ (2 - p) = 6 / A := by
    simpa only [one_div] using Real.rpow_inv_rpow hbase.le (sub_ne_zero.mpr hp.ne')
  have hmass : 6 / A ≤ m ^ (2 - p) := by
    rw [← hpow]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hm (sub_nonneg.mpr hp.le)
  change 6 ≤ A * m ^ (2 - p)
  rw [mul_comm]
  exact (div_le_iff₀ hA).mp hmass

/-- Twice the normalized height is strictly positive. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_pos (p c : ℝ) (hc : 0 < c) :
    0 < c * (((5/4 : ℝ) / (2 : ℝ) ^ p) ^ (1 / (2 - p))) :=
  mul_pos hc (Real.rpow_pos_of_pos (div_pos (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _)) _)

/-- The continuous lower profile is at least its value at 5/4 afterwards. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_le (p c t : ℝ) (hp : p < 2) (hc : 0 ≤ c)
    (ht : (5/4 : ℝ) ≤ t) :
    c * (((5/4 : ℝ) / (2 : ℝ) ^ p) ^ (1 / (2 - p))) ≤
      c * ((t / (2 : ℝ) ^ p) ^ (1 / (2 - p))) := by
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.rpow_le_rpow
  · exact (div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).le
  · exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (by norm_num) _)).mpr ht
  · exact (one_div_pos.mpr (sub_pos.mpr hp)).le

end Wiener.LocalEnergy.Singular.Lower
