/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Exact affine exponents and summable weights in the two Moser iterations. -/

public section
noncomputable section

open Filter
open scoped Topology

namespace Wiener.LocalEnergy.Moser.Iteration

/-- The closed form of the source recurrence `m (j+1) = a*m j + (1-a)*rstar`. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent (a m0 rstar : ℝ) (j : ℕ) : ℝ :=
  a ^ j * (m0 - rstar) + rstar

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_zero (a m0 rstar : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar 0 = m0 := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent, pow_zero, one_mul, sub_add_cancel]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_succ (a m0 rstar : ℝ) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar (j+1) =
      a * PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j + (1-a)*rstar := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent, pow_succ]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_ge_initial {a m0 rstar : ℝ}
    (ha : 1 ≤ a) (hm : rstar ≤ m0) (j : ℕ) :
    m0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := j) ha) (sub_nonneg.mpr hm)
  change m0 ≤ a^j * (m0-rstar)+rstar
  linarith only [h]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.tendsto_affineExponent {a m0 rstar : ℝ}
    (ha : 1 < a) (hm : rstar < m0) :
    Tendsto (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const (sub_pos.mpr hm)
  exact tendsto_atTop_add_const_right _ rstar h

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.tendsto_pow_div_affineExponent {a m0 rstar : ℝ}
    (ha : 1 < a) (hm : rstar < m0) :
    Tendsto (fun j => a^j / PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)
      atTop (𝓝 ((m0-rstar)⁻¹)) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hzero : Tendsto (fun j : ℕ => (a^j)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ha)
  have hden : Tendsto (fun j : ℕ => (m0-rstar) + rstar*(a^j)⁻¹) atTop
      (𝓝 ((m0-rstar) + rstar*0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hzero)
  simp only [mul_zero, add_zero] at hden
  have hlim := hden.inv₀ (ne_of_gt (sub_pos.mpr hm))
  convert hlim using 1
  funext j
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent]
  field_simp [ne_of_gt (pow_pos ha0 j)]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.summable_weighted_geometric {a : ℝ} (ha : 1 < a) :
    Summable (fun j : ℕ => (1+(j:ℝ)) * (a⁻¹)^j) := by
  have h0 : 0 ≤ a⁻¹ := inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one ha))
  have h1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hgeom := summable_geometric_of_lt_one h0 h1
  have hlin := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖a⁻¹‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  simpa only [pow_one, one_add_mul, one_mul] using hgeom.add hlin

/-- The geometric sum producing the exact singular Moser gap exponent. -/
private theorem tsum_inverse_geometric {a : ℝ} (ha : 1 < a) :
    (∑' j : ℕ, (a⁻¹)^j) = a/(a-1) := by
  rw [tsum_geometric_of_lt_one
    (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one ha))) (inv_lt_one_of_one_lt₀ ha)]
  field_simp

/-- The singular Moser coefficient before substituting the dimension-dependent parameters. -/
private theorem gap_coefficient {a m0 rstar p : ℝ} (ha : 1 < a) :
    p/(m0-rstar) * (∑' j : ℕ, (a⁻¹)^j) =
      p*a/((m0-rstar)*(a-1)) := by
  rw [tsum_inverse_geometric ha, div_mul_div_comm]


end Wiener.LocalEnergy.Moser.Iteration
