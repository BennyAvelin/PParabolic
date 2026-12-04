/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.Integrability
public import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! Literal finite-measure Hölder interpolation of bounded positive states. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Degenerate

/-- Hölder with the exact volume exponent, for genuine real power integrals. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.integral_power_interpolation {X : Type*} [MeasurableSpace X]
    {mu : Measure X} [IsFiniteMeasure mu] {v : X → ℝ} {M a b : ℝ}
    (hv : AEStronglyMeasurable v mu)
    (hrange : ∀ᵐ x ∂mu, 1 ≤ v x ∧ v x ≤ M)
    (ha : 0 < a) (hab : a < b) :
    (∫ x, v x^a ∂mu) ≤ (∫ x, v x^b ∂mu)^(a/b) *
      (mu univ).toReal^(1-a/b) := by
  have hb : 0 < b := ha.trans hab
  have ht0 : 0 ≤ a/b := (div_pos ha hb).le
  have ht1 : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one hb).mpr hab.le)
  have hv0 := hrange.mono (fun _ hx => zero_le_one.trans hx.1)
  have hib := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.integrable_bounded_power hv hrange b
  have hia := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.integrable_bounded_power hv hrange a
  have hIb : 0 ≤ ∫ x, v x^b ∂mu := integral_nonneg_of_ae
    (hv0.mono (fun _ hx => Real.rpow_nonneg hx _))
  have hR0 : 0 ≤ (∫ x, v x^b ∂mu)^(a/b)*(mu univ).toReal^(1-a/b) :=
    mul_nonneg (Real.rpow_nonneg hIb _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff hR0).mp
  have h := ENNReal.lintegral_mul_norm_pow_le
    (PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv (hrange.mono (fun _ hx => hx.1)) b).aemeasurable.ennreal_ofReal
    (aemeasurable_const : AEMeasurable (fun _x : X => (1:ℝ≥0∞)) mu)
    ht0 ht1 (by ring : a/b+(1-a/b)=1)
  have hleft : (∫⁻ x, ENNReal.ofReal (v x^b)^(a/b)*(1:ℝ≥0∞)^(1-a/b) ∂mu) =
      ENNReal.ofReal (∫ x, v x^a ∂mu) := by
    rw [ofReal_integral_eq_lintegral_ofReal hia
      (hv0.mono (fun _ hx => Real.rpow_nonneg hx _))]
    apply lintegral_congr_ae
    filter_upwards [hv0] with x hx
    rw [ENNReal.one_rpow, mul_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) ht0,
      ← Real.rpow_mul hx, show b*(a/b)=a by field_simp]
  rw [hleft, ← ofReal_integral_eq_lintegral_ofReal hib
    (hv0.mono (fun _ hx => Real.rpow_nonneg hx _))] at h
  simp only [lintegral_const, one_mul] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top mu univ),
    ENNReal.ofReal_rpow_of_nonneg hIb ht0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht1,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIb _)] at h
  exact h

end Wiener.LocalEnergy.Upper.Degenerate
