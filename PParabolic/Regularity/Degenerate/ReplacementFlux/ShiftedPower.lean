/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Power.Extension
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A genuine globally admissible primitive for the positive regularization
(v+eps)^beta on the entire original bounded nonnegative range. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_shifted_power_extension (beta eps M : ℝ)
    (hbeta : 0 < beta) (heps : 0 < eps) (hM : 0 ≤ M) :
    ∃ J G : ℝ → ℝ, ∃ A : ℝ,
      (∀ s, HasDerivAt J (G s) s) ∧ ContDiff ℝ 1 G ∧ Monotone G ∧
      0 ≤ A ∧ (∀ s, |deriv G s| ≤ A) ∧
      ∀ s ∈ Icc 0 M,
        J s = (s+eps)^(1+beta)/(1+beta) ∧
        G s = (s+eps)^beta ∧ deriv G s = beta*(s+eps)^(beta-1) := by
  have hR : 1 ≤ 1+M/eps := le_add_of_nonneg_right (div_nonneg hM heps.le)
  obtain ⟨J0,G0,A0,hJ0,hG0,hm0,hc0,hA0,hAb,heq⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension hbeta hR
  let L := fun s : ℝ => 1+s/eps
  let J := fun s : ℝ => eps^(1+beta)*J0 (L s)
  let G := fun s : ℝ => eps^beta*G0 (L s)
  have hL (s : ℝ) : HasDerivAt L (1/eps) s := by
    simpa only [L,id_eq] using ((hasDerivAt_id s).div_const eps).const_add 1
  have hscale : eps^(1+beta)/eps = eps^beta := by
    rw [Real.rpow_add heps,Real.rpow_one]
    field_simp
  have hJ (s : ℝ) : HasDerivAt J (G s) s := by
    have hh := ((hJ0 (L s)).comp s (hL s)).const_mul (eps^(1+beta))
    have he : eps^(1+beta)*(G0 (L s)*(1/eps)) = G s := by
      dsimp only [G]
      rw [show eps^(1+beta)*(G0 (L s)*(1/eps)) = (eps^(1+beta)/eps)*G0 (L s) by ring,hscale]
    rw [he] at hh
    exact hh
  have hG : ContDiff ℝ 1 G := contDiff_const.mul
    (hG0.comp (contDiff_const.add (contDiff_id.div_const eps)))
  have hderiv (s : ℝ) : deriv G s = eps^beta*(deriv G0 (L s)/eps) := by
    simpa only [G,Function.comp_def,div_eq_mul_inv,one_mul] using (((hG0.differentiable (by norm_num) (L s)).hasDerivAt.comp s (hL s)).const_mul (eps^beta)).deriv
  have hm : Monotone G := by
    intro s t hst
    exact mul_le_mul_of_nonneg_left
      (hm0 (add_le_add le_rfl (div_le_div_of_nonneg_right hst heps.le)))
      (Real.rpow_nonneg heps.le _)
  refine ⟨J,G,(eps^beta/eps)*A0,hJ,hG,hm,
    mul_nonneg (div_nonneg (Real.rpow_nonneg heps.le _) heps.le) hA0,?_,?_⟩
  · intro s
    rw [hderiv,abs_mul,abs_div,abs_of_nonneg (Real.rpow_nonneg heps.le _),abs_of_pos heps]
    calc
      _ ≤ eps^beta*(A0/eps) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hAb (L s)) heps.le) (Real.rpow_nonneg heps.le _)
      _ = _ := by ring
  · intro s hs
    have hx : L s ∈ Icc 1 (1+M/eps) :=
      ⟨le_add_of_nonneg_right (div_nonneg hs.1 heps.le),
        add_le_add le_rfl (div_le_div_of_nonneg_right hs.2 heps.le)⟩
    have hx0 : 0 ≤ L s := zero_le_one.trans hx.1
    have hex : eps*L s = s+eps := by dsimp only [L];field_simp;ring
    obtain ⟨hje,hge,hde⟩ := heq (L s) hx
    have hpow (r : ℝ) : eps^r*(L s)^r = (s+eps)^r := by
      rw [← Real.mul_rpow heps.le hx0,hex]
    refine ⟨?_,?_,?_⟩
    · dsimp only [J]
      rw [hje,← mul_div_assoc,hpow]
    · dsimp only [G]
      rw [hge,hpow]
    · rw [hderiv,hde]
      have hpow' : eps^beta/eps = eps^(beta-1) := by rw [Real.rpow_sub heps,Real.rpow_one]
      calc
        _ = beta*((eps^beta/eps)*(L s)^(beta-1)) := by ring
        _ = _ := by rw [hpow',hpow]
end Wiener.Necessity
