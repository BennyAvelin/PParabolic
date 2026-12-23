/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Product-carrier Lp membership of the literal forward time averages. The
probability-Jensen argument follows `PParabolic.Analysis.MovingTimeAverages`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.AveragedResidual
section Average
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
private theorem scalar_average_bound (p : PParabolic.Exponent) {F : A × B → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top), p.q_toReal, one_div]
  apply (ENNReal.rpow_inv_le_iff p.pos).2
  calc
    ∫⁻ t, ‖∫ s, F (t, s) ∂ν‖ₑ ^ p.val ∂μ ≤
        ∫⁻ t, ∫⁻ s, ‖F (t, s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t, s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t, s)) p.q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_enorm] using
            eLpNorm_le_eLpNorm_of_exponent_le (show 1 ≤ p.q from Fact.out) ht)
      convert ENNReal.rpow_le_rpow hn p.pos.le using 1
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top),
        p.q_toReal, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    _ = ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ^ p.val ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const _)
    _ ≤ ∫⁻ _s, C ^ p.val ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC] with s hs
      rw [eLpNorm_eq_eLpNorm' (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top), p.q_toReal] at hs
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
      exact ENNReal.rpow_le_rpow hs p.pos.le
    _ = C ^ p.val := by simp only [lintegral_const, measure_univ, mul_one]
end Average



/-- Forward averaging preserves the joint space-time Lp class of an actual raw
representative. This uses the original nonlinear flux without commuting it
through the averaging operator. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → ℝ}
    (hf : MemLp f p.q (μ.prod volume)) {h : ℝ} (hh : 0<h) :
    MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2) p.q (μ.prod volume) := by
  let ν := (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)
  have : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hh)) ENNReal.ofReal_ne_top
  have heq (y : α × ℝ) : (∫ r, f (y.1,y.2+r) ∂ν) =
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2 := by
    rw [show ν = (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h) from rfl,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le]
    rfl
  have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShift_aestronglyMeasurable μ ν f hf.aestronglyMeasurable
  have hb := Wiener.LocalEnergy.Weak.AveragedResidual.scalar_average_bound p hm (C := eLpNorm f p.q (μ.prod volume))
    (Eventually.of_forall fun r => (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ r)).le)
  constructor
  · simpa only [heq] using hm.integral_prod_right'
  · simpa only [heq] using hb.trans_lt hf.eLpNorm_lt_top

end Wiener.LocalEnergy.Weak.AveragedResidual
