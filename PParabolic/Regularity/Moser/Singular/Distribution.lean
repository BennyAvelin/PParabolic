/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.DistributionPrimitive
public import PParabolic.Regularity.Power.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Singular power energy comparison for exponents m>=2. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy.Power

/-- At m>=2, both terminal energy coefficients grow at most linearly in m.
This argument needs only p>1 and does not use the degenerate coefficient bound. -/
private theorem terminal_energy_add_le {E F : ℝ → ℝ} {a b p eps C P Q : ℝ}
    (hab : a < b) (hp : 1 < p) (heps : 1 ≤ eps) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hF : IntervalIntegrable F volume a b)
    (hF0 : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ F t)
    (hE0 : ∀ᵐ s ∂volume.restrict (Ioo a b), 0 ≤ E s)
    (hterminal : ∀ᵐ s ∂volume.restrict (Ioo a b),
      E s / (1 + eps) + (eps / 2) * (∫ t in a..s, F t) ≤
        C * eps ^ (1 - p) * P + (p / (1 + eps)) * Q) :
    essSup E (volume.restrict (Ioo a b)) + (∫ t in a..b, F t) ≤
      (2 * C + 2 * p) * (1 + eps) * (P + Q) := by
  have heps0 : 0 < eps := zero_lt_one.trans_le heps
  have hm : 0 < 1 + eps := by linarith only [heps]
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  let B := C * eps ^ (1 - p) * P + (p / (1 + eps)) * Q
  have hB0 : 0 ≤ B := add_nonneg
    (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg heps0.le _)) hP)
    (mul_nonneg (div_nonneg hp0 hm.le) hQ)
  have hpow : eps ^ (1 - p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos heps (by linarith only [hp])
  have hdivp : p / (1 + eps) ≤ p :=
    (div_le_iff₀ hm).mpr (by nlinarith only [hp0, heps])
  have hB : B ≤ (C+p)*(P+Q) := by
    have hCP := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hC) hP
    have hpQ := mul_le_mul_of_nonneg_right hdivp hQ
    have hCQ := mul_nonneg hC hQ
    have hpP := mul_nonneg hp0 hP
    dsimp only [B]
    nlinarith only [hCP, hpQ, hCQ, hpP]
  have hmu : volume.restrict (Ioo a b) ≠ 0 := by
    intro hz
    have hzero := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo] at hzero
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hzero
  let : NeZero (volume.restrict (Ioo a b)) := ⟨hmu⟩
  obtain ⟨he, hg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.terminal_power_energy_bounds hab heps0 hF hF0 hE0 hterminal
  have hsup := essSup_le_of_ae_le _ he
    (isCoboundedUnder_le_of_eventually_le (ae (volume.restrict (Ioo a b))) hE0)
  have hscale : 2 / eps ≤ 1 + eps :=
    (div_le_iff₀ heps0).mpr (by nlinarith only [heps])
  have hG : (∫ t in a..b, F t) ≤ (1+eps)*B :=
    hg.trans (mul_le_mul_of_nonneg_right hscale hB0)
  have hbnd := mul_le_mul_of_nonneg_left hB (by linarith only [heps] : 0 ≤ 2*(1+eps))
  calc
    _ ≤ 2*(1+eps)*B := by linarith only [hsup, hG]
    _ ≤ 2*(1+eps)*((C+p)*(P+Q)) := hbnd
    _ = _ := by ring

/-- The scalar distribution inequality yields the actual energy bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.energy_add_le_of_distribution
    {E G P Q : ℝ → ℝ} {a b d p eps C M : ℝ}
    (hab : a < b) (had : a < d) (hp : 1 < p) (heps_ge : 1 ≤ eps) (hC : 0 ≤ C)
    (hE : AEStronglyMeasurable E (volume.restrict (Ioo a b)))
    (hEb : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖E t‖ ≤ M)
    (hE0 : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ E t)
    (hG : IntegrableOn G (Ioo a b)) (hP : IntegrableOn P (Ioo a b))
    (hQ : IntegrableOn Q (Ioo a b))
    (hG0 : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ G t)
    (hP0 : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ P t)
    (hQ0 : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ Q t)
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo a d),
      E t = 0 ∧ G t = 0 ∧ P t = 0 ∧ Q t = 0)
    (hweak : ∀ theta : ℝ → ℝ, ContDiff ℝ ∞ theta → HasCompactSupport theta →
      tsupport theta ⊆ Ioo a b → (∀ t, 0 ≤ theta t) →
      (∫ t in Ioo a b, ((eps / 2) * G t -
        C * eps ^ (1 - p) * P t - (p / (1 + eps)) * Q t) * theta t) ≤
        ∫ t in Ioo a b, (E t / (1 + eps)) * deriv theta t) :
    essSup E (volume.restrict (Ioo a b)) + (∫ t in a..b, G t) ≤
      (2 * C + 2 * p) * (1 + eps) *
        ((∫ t in a..b, P t) + ∫ t in a..b, Q t) := by
  have heps : 0 < eps := zero_lt_one.trans_le heps_ge
  let mu := volume.restrict (Ioo a b)
  let F : ℝ → ℝ := fun t => (eps / 2) * G t -
    C * eps ^ (1 - p) * P t - (p / (1 + eps)) * Q t
  have hF : IntegrableOn F (Ioo a b) :=
    ((hG.const_mul (eps / 2)).sub (hP.const_mul (C * eps ^ (1-p)))).sub
      (hQ.const_mul (p / (1+eps)))
  have heps1 : 0 < 1 + eps := by linarith only [heps]
  have hEJb : ∀ᵐ t ∂mu, ‖E t / (1 + eps)‖ ≤ M / (1 + eps) := by
    filter_upwards [hEb] with t ht
    rw [norm_div, Real.norm_of_nonneg heps1.le]
    exact div_le_div_of_nonneg_right ht heps1.le
  have hEJzero : ∀ᵐ t ∂volume.restrict (Ioo a d), E t / (1 + eps) = 0 :=
    hzero.mono (fun _ ht => by rw [ht.1, zero_div])
  have hFzero : ∀ᵐ t ∂volume.restrict (Ioo a d), F t = 0 := by
    filter_upwards [hzero] with t ht
    dsimp only [F]
    simp only [ht.2.1, ht.2.2.1, ht.2.2.2, mul_zero, sub_self]
  have hEJm : AEStronglyMeasurable (fun t => E t / (1 + eps)) mu :=
    (continuous_id.div_const (1 + eps)).comp_aestronglyMeasurable hE
  have hterminal := PParabolic.Regularity.Internal.LocalEnergy.Power.ae_terminal_bound_of_distribution hab had hEJm
    hEJb hF hEJzero hFzero hweak
  have hGi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hG
  have hPi : IntervalIntegrable P volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hP
  have hQi : IntervalIntegrable Q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hQ
  have hPfull0 : 0 ≤ ∫ t in a..b, P t :=
    intervalIntegral.integral_nonneg_of_ae_restrict hab.le hP0
  have hQfull0 : 0 ≤ ∫ t in a..b, Q t :=
    intervalIntegral.integral_nonneg_of_ae_restrict hab.le hQ0
  apply Wiener.LocalEnergy.Moser.Singular.terminal_energy_add_le hab hp heps_ge hC hPfull0 hQfull0 hGi hG0 hE0
  filter_upwards [hterminal, ae_restrict_mem measurableSet_Ioo] with s ht hs
  have hseg : Ioo a s ⊆ Ioo a b := fun _ hx => ⟨hx.1, hx.2.trans hs.2⟩
  have hGs : IntervalIntegrable G volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr (hG.mono_set hseg)
  have hPs : IntervalIntegrable P volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr (hP.mono_set hseg)
  have hQs : IntervalIntegrable Q volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr (hQ.mono_set hseg)
  have hFexp : (∫ t in a..s, F t) =
      (eps / 2) * (∫ t in a..s, G t) - C * eps ^ (1-p) * (∫ t in a..s, P t) -
        (p / (1+eps)) * (∫ t in a..s, Q t) := by
    dsimp only [F]
    rw [intervalIntegral.integral_sub
      ((hGs.const_mul (eps/2)).sub (hPs.const_mul (C*eps^(1-p))))
      (hQs.const_mul (p/(1+eps))), intervalIntegral.integral_sub
      (hGs.const_mul (eps/2)) (hPs.const_mul (C*eps^(1-p))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hFexp] at ht
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hCP : 0 ≤ C * eps ^ (1-p) := mul_nonneg hC (Real.rpow_nonneg heps.le _)
  have hPmono : (∫ t in a..s, P t) ≤ ∫ t in a..b, P t := by
    rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hP (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hP0)
      (Eventually.of_forall fun _ hx => hseg hx)
  have hQmono : (∫ t in a..s, Q t) ≤ ∫ t in a..b, Q t := by
    rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hQ (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hQ0)
      (Eventually.of_forall fun _ hx => hseg hx)
  have hPbound := mul_le_mul_of_nonneg_left hPmono hCP
  have hQbound := mul_le_mul_of_nonneg_left hQmono (div_nonneg hp0 heps1.le)
  linarith only [ht, hPbound, hQbound]


end Wiener.LocalEnergy.Moser.Singular
