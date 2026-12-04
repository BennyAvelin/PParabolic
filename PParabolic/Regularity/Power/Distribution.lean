/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Testing.DistributionSign
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Bottom-zero distributional energy comparison, allowing downward time
jumps. No continuous representative of the original energy is assumed. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Wiener.LocalEnergy.Power

/-- A locally nonincreasing distribution which is zero near the bottom is
nonpositive almost everywhere. A bottom-localized tail primitive supplies
the genuine compact nonnegative tests; no energy trace is supplied. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.ae_nonpos_of_bottom_zero_distribution (p : PParabolic.Exponent)
    {W : ℝ → ℝ} {a b d : ℝ} (hW : MemLp W p.q volume)
    (hab : a < b) (had : a < d)
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo a d), W t = 0)
    (hweak : ∀ theta : ℝ → ℝ, ContDiff ℝ ∞ theta → HasCompactSupport theta →
      tsupport theta ⊆ Ioo a b → (∀ t, 0 ≤ theta t) →
      0 ≤ ∫ t, W t * deriv theta t) :
    ∀ᵐ t ∂volume, t ∈ Ioo a b → W t ≤ 0 := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_nonpos_of_integral_nonneg_smooth p hW
  intro psi hpsi hcpsi hspsi hpsi0
  by_cases hempty : tsupport psi = ∅
  · have hpsi_eq : psi = 0 := tsupport_eq_empty_iff.mp hempty
    simp only [hpsi_eq, Pi.zero_apply, mul_zero, integral_zero, le_refl]
  obtain ⟨r, har, hr⟩ := exists_between (lt_min had hab)
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  have hsd : s < d := hs.trans_le (min_le_left _ _)
  have hsb : s < b := hs.trans_le (min_le_right _ _)
  have hsr : 0 < s - r := sub_pos.mpr hrs
  let beta : ℝ → ℝ := fun t => Real.smoothTransition ((t - r) / (s - r))
  have hbeta : ContDiff ℝ ∞ beta := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (s-r))
  have hbeta0 (t : ℝ) (ht : t ≤ r) : beta t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hsr.le)
  have hbeta1 (t : ℝ) (ht : s ≤ t) : beta t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hsr).mpr (by simpa only [one_mul] using sub_le_sub ht le_rfl)
  have hdbeta {t : ℝ} (ht : t ∉ Icc r s) : deriv beta t = 0 := by
    by_cases htr : t < r
    · have heq : beta =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds htr] with u hu
        exact hbeta0 u hu.le
      simpa only [deriv_const] using heq.deriv_eq
    · have hst : s < t := lt_of_not_ge (fun h => ht ⟨le_of_not_gt htr, h⟩)
      have heq : beta =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [eventually_gt_nhds hst] with u hu
        exact hbeta1 u hu.le
      simpa only [deriv_const] using heq.deriv_eq
  obtain ⟨z, hz, hmax⟩ := hcpsi.isCompact.exists_isMaxOn
    (nonempty_iff_ne_empty.mpr hempty) continuous_id.continuousOn
  have hzb : z < b := (hspsi hz).2
  obtain ⟨B, hmaxB, hBb⟩ := exists_between (max_lt hzb hsb)
  have hzB : z < B := (le_max_left z s).trans_lt hmaxB
  have hpsizero {t : ℝ} (ht : B ≤ t) : psi t = 0 := by
    apply Function.notMem_support.mp
    intro htpsi
    exact (not_lt_of_ge (hmax (subset_closure htpsi))) (hzB.trans_le ht)
  let P : ℝ → ℝ := fun t => ∫ u in t..b, psi u
  have hP (t : ℝ) : HasDerivAt P (-psi t) t :=
    intervalIntegral.integral_hasDerivAt_left (hpsi.continuous.intervalIntegrable t b)
      hpsi.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hpsi.continuous.continuousAt
  have hPderiv : deriv P = fun t => -psi t := funext (fun t => (hP t).deriv)
  have hPc : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hP t).differentiableAt, hPderiv.symm ▸ hpsi.neg⟩
  have hPzero {t : ℝ} (ht : B ≤ t) : P t = 0 := by
    calc
      _ = ∫ u in t..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        exact hpsizero ((le_min ht hBb.le).trans hu.1)
      _ = 0 := intervalIntegral.integral_zero
  have hP0 (t : ℝ) : 0 ≤ P t := by
    by_cases htb : t ≤ b
    · exact intervalIntegral.integral_nonneg_of_forall htb hpsi0
    · rw [hPzero (hBb.le.trans (le_of_not_ge htb))]
  let theta : ℝ → ℝ := fun t => beta t * P t
  have htheta : ContDiff ℝ ∞ theta := hbeta.mul hPc
  have hthetas : tsupport theta ⊆ Icc r B := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    constructor
    · apply le_of_not_gt
      intro htr
      apply ht
      dsimp only [theta]
      rw [hbeta0 t htr.le, zero_mul]
    · apply le_of_not_gt
      intro hBt
      apply ht
      dsimp only [theta]
      rw [hPzero hBt.le, mul_zero]
  have hctheta : HasCompactSupport theta :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hthetas
  have hstheta : tsupport theta ⊆ Ioo a b :=
    fun t ht => ⟨har.trans_le (hthetas ht).1, (hthetas ht).2.trans_lt hBb⟩
  have htheta0 (t : ℝ) : 0 ≤ theta t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (hP0 t)
  have hdtheta (t : ℝ) : deriv theta t = deriv beta t * P t - beta t * psi t := by
    have hder := ((hbeta.differentiable (by simp) t).hasDerivAt).mul (hP t)
    have heq : deriv theta t = deriv beta t * P t + beta t * (-psi t) := hder.deriv
    rw [heq]
    ring
  have hraw := (ae_restrict_iff' measurableSet_Ioo).mp hzero
  have hprod : (fun t => W t * deriv theta t) =ᵐ[volume] fun t => -(W t * psi t) := by
    filter_upwards [hraw] with t ht
    have hfirst : W t * deriv beta t = 0 := by
      by_cases hts : t ∈ Icc r s
      · rw [ht ⟨har.trans_le hts.1, hts.2.trans_lt hsd⟩, zero_mul]
      · rw [hdbeta hts, mul_zero]
    have hsecond : W t * beta t * psi t = W t * psi t := by
      by_cases hst : s ≤ t
      · rw [hbeta1 t hst, mul_one]
      · by_cases hpt : psi t = 0
        · rw [hpt, mul_zero, mul_zero]
        · have hta : a < t := (hspsi (subset_closure hpt)).1
          simp only [ht ⟨hta, (lt_of_not_ge hst).trans hsd⟩, zero_mul]
    calc
      _ = (W t * deriv beta t) * P t - (W t * beta t) * psi t := by rw [hdtheta]; ring
      _ = _ := by rw [hfirst, zero_mul, hsecond, zero_sub]
  have h := hweak theta htheta hctheta hstheta htheta0
  rw [integral_congr_ae hprod, integral_neg] at h
  exact nonpos_of_neg_nonneg h

end Wiener.LocalEnergy.Power
