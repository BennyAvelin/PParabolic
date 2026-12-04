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


/-! The two-exponent scalar argument at the end of the singular lower proof.
-/

public section
noncomputable section
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- The final two-exponent argument in the singular lower proof. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_scalar_lower_constant (p K : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, 0 ≤ h →
      (1/2 : ℝ) ≤ K * (h ^ (2*(p-1)/p) + h ^ (p-1)) → c ≤ h := by
  let a : ℝ := (1/(4*K)) ^ (1/(p-1))
  have hbase : 0 < (1 : ℝ)/(4*K) := div_pos zero_lt_one (mul_pos (by norm_num) hK)
  have ha : 0 < a := Real.rpow_pos_of_pos hbase _
  refine ⟨min 1 a, lt_min zero_lt_one ha, ?_⟩
  intro h hh hineq
  by_cases hh1 : 1 ≤ h
  · exact (min_le_left _ _).trans hh1
  have hexp : p-1 ≤ 2*(p-1)/p := by
    apply (le_div_iff₀ (by linarith only [hp] : 0 < p)).mpr
    nlinarith only [hp,hp2]
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hh (le_of_not_ge hh1)
    (sub_nonneg.mpr hp.le) hexp
  have hb : 1/(4*K) ≤ h ^ (p-1) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hK)).mpr
    nlinarith only [hineq, mul_le_mul_of_nonneg_left hpow hK.le]
  have haPow : a ^ (p-1) = 1/(4*K) := by
    dsimp only [a]
    simpa only [one_div] using Real.rpow_inv_rpow hbase.le (sub_ne_zero.mpr hp.ne')
  have hah : a ≤ h := (Real.rpow_le_rpow_iff ha.le hh (sub_pos.mpr hp)).mp
    (haPow.symm ▸ hb)
  exact (min_le_right _ _).trans hah

end Wiener.LocalEnergy.Singular.Lower
