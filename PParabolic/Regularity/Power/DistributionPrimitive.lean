/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Distribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Recover terminal energy bounds from a compact distribution inequality,
without a continuous original energy representative. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace Wiener.LocalEnergy.Power

/-- The literal primitive satisfies compact-time integration by parts on the
open interval, including merely integrable right-hand sides. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv {F theta : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hF : IntegrableOn F (Ioo a b))
    (htheta : ContDiff ℝ ∞ theta) (hstheta : tsupport theta ⊆ Ioo a b) :
    (∫ t in Ioo a b, (∫ s in a..t, F s) * deriv theta t) =
      -(∫ t in Ioo a b, F t * theta t) := by
  have hi : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hF
  have hP := hi.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : a ∈ uIcc a b)
  have hthetaAC := (htheta.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
    (a := a) (b := b)
  have hthetaa : theta a = 0 := Function.notMem_support.mp
    (fun h => (lt_irrefl a) (hstheta (subset_closure h)).1)
  have hthetab : theta b = 0 := Function.notMem_support.mp
    (fun h => (lt_irrefl b) (hstheta (subset_closure h)).2)
  have hparts := hP.integral_mul_deriv_eq_deriv_mul hthetaAC
  rw [hthetaa, hthetab, mul_zero, mul_zero, sub_self, zero_sub] at hparts
  have hder : (∫ t in a..b, deriv (fun t => ∫ s in a..t, F s) t * theta t) =
      ∫ t in a..b, F t * theta t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
    rw [(ht (uIoc_subset_uIcc hmem) a left_mem_uIcc).deriv]
  rw [hder, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hparts
  exact hparts

/-- A bounded measurable energy and an integrable source density satisfying
the compact distribution inequality yield the actual AE terminal bound. Both
vanish near the bottom; arbitrary downward energy jumps remain allowed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.ae_terminal_bound_of_distribution {E F : ℝ → ℝ} {a b d M : ℝ}
    (hab : a < b) (had : a < d)
    (hE : AEStronglyMeasurable E (volume.restrict (Ioo a b)))
    (hEb : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖E t‖ ≤ M)
    (hF : IntegrableOn F (Ioo a b))
    (hEzero : ∀ᵐ t ∂volume.restrict (Ioo a d), E t = 0)
    (hFzero : ∀ᵐ t ∂volume.restrict (Ioo a d), F t = 0)
    (hweak : ∀ theta : ℝ → ℝ, ContDiff ℝ ∞ theta → HasCompactSupport theta →
      tsupport theta ⊆ Ioo a b → (∀ t, 0 ≤ theta t) →
      (∫ t in Ioo a b, F t * theta t) ≤ ∫ t in Ioo a b, E t * deriv theta t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), E t + (∫ s in a..t, F s) ≤ 0 := by
  let mu := volume.restrict (Ioo a b)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let P : ℝ → ℝ := fun t => ∫ s in a..t, F s
  have hi : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hF
  have hPc : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hPm : AEStronglyMeasurable P mu :=
    (hPc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  have hPb : ∀ᵐ t ∂mu, ‖P t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  let p2 : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hEmem : MemLp E p2.q mu := MemLp.of_bound hE M hEb
  have hPmem : MemLp P p2.q mu := MemLp.of_bound hPm C hPb
  let W : ℝ → ℝ := (Ioo a b).indicator (fun t => E t + P t)
  have hW : MemLp W p2.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (hEmem.add hPmem)
  let d0 := min d b
  have hd0 : a < d0 := lt_min had hab
  have hPzero {t : ℝ} (ht : t ∈ Ioo a d0) : P t = 0 := by
    have hm : Ioo a t ⊆ Ioo a d :=
      fun _ hs => ⟨hs.1, hs.2.trans (ht.2.trans_le (min_le_left d b))⟩
    have hz := ae_mono (Measure.restrict_mono hm le_rfl) hFzero
    change (∫ s in a..t, F s) = 0
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hz, integral_zero]
  have hWzero : ∀ᵐ t ∂volume.restrict (Ioo a d0), W t = 0 := by
    have hm : Ioo a d0 ⊆ Ioo a d := fun _ ht =>
      ⟨ht.1, ht.2.trans_le (min_le_left d b)⟩
    filter_upwards [ae_mono (Measure.restrict_mono hm le_rfl) hEzero,
      ae_restrict_mem measurableSet_Ioo] with t hEt ht
    change (Ioo a b).indicator (fun t => E t + P t) t = 0
    rw [indicator_of_mem (show t ∈ Ioo a b from
      ⟨ht.1, ht.2.trans_le (min_le_right d b)⟩), hEt, hPzero ht, add_zero]
  have hWweak (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
      (hctheta : HasCompactSupport theta) (hstheta : tsupport theta ⊆ Ioo a b)
      (htheta0 : ∀ t, 0 ≤ theta t) : 0 ≤ ∫ t, W t * deriv theta t := by
    have hthetatop : MemLp (deriv theta) ∞ mu :=
      ((htheta.continuous_deriv (by simp)).memLp_of_hasCompactSupport hctheta.deriv).restrict _
    have hEi : Integrable E mu := hEmem.integrable (by norm_num [p2, PParabolic.Exponent.q])
    have hPi : Integrable P mu := hPmem.integrable (by norm_num [p2, PParabolic.Exponent.q])
    have hEtheta : Integrable (fun t => E t * deriv theta t) mu := by
      exact (hEi.mul_of_top_right hthetatop).congr (ae_of_all mu (fun t => mul_comm _ _))
    have hPtheta : Integrable (fun t => P t * deriv theta t) mu := by
      exact (hPi.mul_of_top_right hthetatop).congr (ae_of_all mu (fun t => mul_comm _ _))
    have heq : (fun t => W t * deriv theta t) =
        (Ioo a b).indicator (fun t => (E t + P t) * deriv theta t) := by
      funext t
      change (Ioo a b).indicator (fun t => E t + P t) t * deriv theta t = _
      by_cases ht : t ∈ Ioo a b
      · rw [indicator_of_mem ht, indicator_of_mem ht]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
    rw [heq, integral_indicator measurableSet_Ioo]
    have halg : (fun t => (E t + P t) * deriv theta t) =
        fun t => E t * deriv theta t + P t * deriv theta t :=
      funext (fun t => add_mul _ _ _)
    rw [halg, integral_add hEtheta hPtheta,
      PParabolic.Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv hab hF htheta hstheta]
    exact sub_nonneg.mpr (hweak theta htheta hctheta hstheta htheta0)
  have hsign := PParabolic.Regularity.Internal.LocalEnergy.Power.ae_nonpos_of_bottom_zero_distribution p2 hW hab hd0 hWzero hWweak
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hsign] with t ht htI
  have hs := ht htI
  change (Ioo a b).indicator (fun t => E t + P t) t ≤ 0 at hs
  rwa [indicator_of_mem htI] at hs

end Wiener.LocalEnergy.Power
