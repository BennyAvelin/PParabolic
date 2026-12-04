/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.Absorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Singular
end Wiener.LocalEnergy.Upper.Singular


/-! Young absorption and bounded radius iteration for singular smoothing. -/

public section
noncomputable section
open Set
namespace Wiener.LocalEnergy.Upper.Singular
open Moser.Iteration

/-- The scalar singular interpolation closes without a solution-dependent constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_singular_radius_constant {beta A K : ℝ}
    (hb0 : 0 < beta) (hb1 : beta < 1) (hA : 0 < A) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℝ → ℝ} {a b L H : ℝ},
      a < b → 0 ≤ L →
      (∀ r ∈ Ico a b, 0 ≤ F r) →
      (∀ r ∈ Ico a b, F r ≤ H) →
      (∀ r s, a ≤ r → r < s → s < b →
        F r ≤ K*(s-r)^(-A)*(F s*L)^beta) →
      F a ≤ C*(b-a)^(-(A/(1-beta)))*L^(beta/(1-beta)) := by
  obtain ⟨Y, hY, hy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_interpolation_absorption_constant hb0 hb1
  let q : ℝ := 1/(1-beta)
  let B : ℝ := A/(1-beta)
  have hg : 0 < 1-beta := sub_pos.mpr hb1
  have hB : 0 < B := div_pos hA hg
  obtain ⟨lam, hl0, hl1, hsmall⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) hB
  let C : ℝ := Y*K^q*(1-lam)^(-B)/(1-(1/2:ℝ)*lam^(-B))
  refine ⟨C, div_pos (mul_pos (mul_pos hY (Real.rpow_pos_of_pos hK _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hl1) _)) (sub_pos.mpr hsmall), ?_⟩
  intro F a b L H hab hL hF hH hstep
  have hs (r s : ℝ) (hr : a ≤ r) (hrs : r < s) (hsb : s < b) :
      F r ≤ (1/2:ℝ)*F s+(Y*K^q*L^(beta/(1-beta)))*(s-r)^(-B) := by
    have hFs := hF s ⟨hr.trans hrs.le, hsb⟩
    have hgap : 0 < s-r := sub_pos.mpr hrs
    let Z : ℝ := K*(s-r)^(-A)*L^beta
    have hZ : 0 ≤ Z := mul_nonneg
      (mul_nonneg hK.le (Real.rpow_nonneg hgap.le _)) (Real.rpow_nonneg hL _)
    have hh := hy (F s) (Z^q) hFs (Real.rpow_nonneg hZ _)
    have hqp : q*(1-beta) = 1 := by dsimp [q]; field_simp
    rw [← Real.rpow_mul hZ, hqp, Real.rpow_one] at hh
    have hleft : K*(s-r)^(-A)*(F s*L)^beta = (F s)^beta*Z := by
      rw [Real.mul_rpow hFs hL]
      dsimp [Z]
      ring
    have hright : Y*Z^q = (Y*K^q*L^(beta/(1-beta)))*(s-r)^(-B) := by
      dsimp [Z]
      rw [Real.mul_rpow (mul_nonneg hK.le (Real.rpow_nonneg hgap.le _))
        (Real.rpow_nonneg hL _), Real.mul_rpow hK.le (Real.rpow_nonneg hgap.le _),
        ← Real.rpow_mul hgap.le, ← Real.rpow_mul hL,
        show (-A)*q = -B by dsimp [q,B]; ring,
        show beta*q = beta/(1-beta) by dsimp [q]; ring]
      ring
    rw [hright] at hh
    exact (hstep r s hr hrs hsb).trans (by rwa [hleft])
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling hab (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1) hl0 hl1 hsmall hH hs
  convert hh using 1
  dsimp [C, B]
  ring

/-- A uniform elementary separation of the initial mass and the constant term. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.one_add_rpow_le {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    (1+a)^q ≤ 2^q*(a^q+1) := by
  have hm : 1+a ≤ 2*max 1 a := by
    have h1 := le_max_left (1:ℝ) a
    have h2 := le_max_right (1:ℝ) a
    linarith only [h1,h2]
  calc
    (1+a)^q ≤ (2*max 1 a)^q := Real.rpow_le_rpow (by linarith only [ha]) hm hq
    _ = 2^q*max 1 (a^q) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_trans zero_le_one (le_max_left _ _)),
        Real.rpow_max zero_le_one ha hq, Real.one_rpow]
    _ ≤ 2^q*(a^q+1) := mul_le_mul_of_nonneg_left
      (max_le (by linarith only [Real.rpow_nonneg ha q]) (by linarith))
      (Real.rpow_nonneg (by norm_num) _)

end Wiener.LocalEnergy.Upper.Singular
