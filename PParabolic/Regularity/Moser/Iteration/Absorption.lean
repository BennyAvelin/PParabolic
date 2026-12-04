/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.HoleFilling
public import Mathlib.Analysis.MeanInequalities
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


/-! Low-exponent Young absorption in the degenerate Moser iteration, with all constants chosen before
solution heights and moments. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Moser.Iteration

/-- Scaled weighted arithmetic-geometric mean, including zero inputs. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_interpolation_absorption_constant {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x^t*y^(1-t) ≤ (1/2:ℝ)*x+C*y := by
  let s : ℝ := 1/(2*t)
  let v : ℝ := s^(-t/(1-t))
  have hs : 0 < s := div_pos zero_lt_one (mul_pos (by norm_num) ht0)
  have hv : 0 < v := Real.rpow_pos_of_pos hs _
  have htgap : 0 < 1-t := sub_pos.mpr ht1
  have hcancel : s^t*v^(1-t) = 1 := by
    dsimp [v]
    rw [← Real.rpow_mul hs.le,
      show (-t/(1-t))*(1-t) = -t by field_simp,
      ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  refine ⟨(1-t)*v, mul_pos htgap hv, ?_⟩
  intro x y hx hy
  have h := Real.geom_mean_le_arith_mean2_weighted ht0.le htgap.le
    (mul_nonneg hs.le hx) (mul_nonneg hv.le hy) (by ring : t+(1-t)=1)
  rw [Real.mul_rpow hs.le hx, Real.mul_rpow hv.le hy] at h
  have hleft : s^t*x^t*(v^(1-t)*y^(1-t)) = x^t*y^(1-t) := by
    calc
      _ = (s^t*v^(1-t))*(x^t*y^(1-t)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [hleft] at h
  have hright : t*(s*x)+(1-t)*(v*y) = (1/2:ℝ)*x+((1-t)*v)*y := by
    dsimp [s]
    field_simp
  rwa [hright] at h

/-- The exact Young step needed after lowering the initial exponent below two. -/
private theorem exists_low_exponent_absorption_constant {delta : ℝ}
    (hd0 : 0 < delta) (hd2 : delta < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M F : ℝ, 0 ≤ M → 0 ≤ F →
      (M^(2-delta)*F)^(1/2:ℝ) ≤ (1/2:ℝ)*M+C*F^(delta⁻¹) := by
  have ht0 : 0 < 1-delta/2 := by linarith only [hd2]
  have ht1 : 1-delta/2 < 1 := by linarith only [hd0]
  obtain ⟨C, hC, h⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_interpolation_absorption_constant ht0 ht1
  refine ⟨C, hC, ?_⟩
  intro M F hM hF
  have hy := h M (F^(delta⁻¹)) hM (Real.rpow_nonneg hF _)
  have heq : (M^(2-delta)*F)^(1/2:ℝ) =
      M^(1-delta/2)*(F^(delta⁻¹))^(1-(1-delta/2)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hM _) hF,
      ← Real.rpow_mul hM, ← Real.rpow_mul hF]
    rw [show (2-delta)*(1/2:ℝ) = 1-delta/2 by ring,
      show delta⁻¹*(1-(1-delta/2)) = (1/2:ℝ) by field_simp [hd0.ne']; ring]
  rwa [← heq] at hy

/-- Young absorption followed by the exact bounded radius iteration. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_low_exponent_radius_constant {delta gamma K : ℝ}
    (hd0 : 0 < delta) (hd2 : delta < 2) (hg : 0 < gamma) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ → ℝ} {sigma rho I B : ℝ},
      sigma < rho → 0 ≤ I →
      (∀ r ∈ Set.Ico sigma rho, 0 ≤ M r) →
      (∀ r ∈ Set.Ico sigma rho, M r ≤ B) →
      (∀ r s, sigma ≤ r → r < s → s < rho →
        M r ≤ (K*(s-r)^(-gamma)*(M s)^(2-delta)*I)^(1/2:ℝ)) →
      M sigma ≤ C*(rho-sigma)^(-(gamma/delta))*I^(delta⁻¹) := by
  obtain ⟨CY, hCY, hY⟩ := Wiener.LocalEnergy.Moser.Iteration.exists_low_exponent_absorption_constant hd0 hd2
  let b : ℝ := gamma/delta
  have hb : 0 < b := div_pos hg hd0
  obtain ⟨lam, hlam0, hlam1, hsmall⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) hb
  let C : ℝ := CY*K^(delta⁻¹)*(1-lam)^(-b)/(1-(1/2:ℝ)*lam^(-b))
  have hC : 0 < C := div_pos
    (mul_pos (mul_pos hCY (Real.rpow_pos_of_pos hK _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hlam1) _)) (sub_pos.mpr hsmall)
  refine ⟨C, hC, ?_⟩
  intro M sigma rho I B hsr hI hM hbound hhigh
  have hstep (r s : ℝ) (hr : sigma ≤ r) (hrs : r < s) (hs : s < rho) :
      M r ≤ (1/2:ℝ)*M s+(CY*K^(delta⁻¹)*I^(delta⁻¹))*(s-r)^(-b) := by
    have hsM : 0 ≤ M s := hM s ⟨hr.trans hrs.le, hs⟩
    have hgap : 0 < s-r := sub_pos.mpr hrs
    have hF : 0 ≤ K*(s-r)^(-gamma)*I :=
      mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hgap.le _)) hI
    have hy := hY (M s) (K*(s-r)^(-gamma)*I) hsM hF
    have heq : ((M s)^(2-delta)*(K*(s-r)^(-gamma)*I))^(1/2:ℝ) =
        (K*(s-r)^(-gamma)*(M s)^(2-delta)*I)^(1/2:ℝ) := by
      congr 1
      ring
    rw [heq] at hy
    have herr : CY*(K*(s-r)^(-gamma)*I)^(delta⁻¹) =
        (CY*K^(delta⁻¹)*I^(delta⁻¹))*(s-r)^(-b) := by
      rw [Real.mul_rpow (mul_nonneg hK.le (Real.rpow_nonneg hgap.le _)) hI,
        Real.mul_rpow hK.le (Real.rpow_nonneg hgap.le _),
        ← Real.rpow_mul hgap.le,
        show (-gamma)*delta⁻¹ = -b by dsimp [b]; ring]
      ring
    rw [herr] at hy
    exact (hhigh r s hr hrs hs).trans hy
  have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling hsr (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1) hlam0 hlam1 hsmall hbound hstep
  have heq : (CY*K^(delta⁻¹)*I^(delta⁻¹))*(rho-sigma)^(-b)*(1-lam)^(-b)/
      (1-(1/2:ℝ)*lam^(-b)) = C*(rho-sigma)^(-b)*I^(delta⁻¹) := by
    dsimp [C]
    ring
  rw [heq] at h
  exact h

end Wiener.LocalEnergy.Moser.Iteration
