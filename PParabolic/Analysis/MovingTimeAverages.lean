/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LpTranslation
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
namespace Wiener
end Wiener


/-! Literal forward moving averages for Banach-valued Lebesgue Lp functions.
The probability Jensen/Tonelli proof below is adapted from `average_bound` in
`PParabolic.Analysis.BanachLpMollification`, without any continuous-kernel premise. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The literal forward average on `(0,h]`. -/
def _root_.PParabolic.Analysis.Internal.movingTimeAverage (h : ℝ) (f : ℝ → X) (t : ℝ) : X :=
  h⁻¹ • ∫ s in Ioc 0 h, f (t + s)

section Average
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
private theorem average_bound (p : PParabolic.Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) hF.integral_prod_right', p.q_toReal, one_div]
  apply (ENNReal.rpow_inv_le_iff p.pos).2
  calc
    ∫⁻ t, ‖∫ s, F (t, s) ∂ν‖ₑ ^ p.val ∂μ ≤
        ∫⁻ t, ∫⁻ s, ‖F (t, s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t, s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t, s)) p.q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_eNorm ht] using
            eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := fun s => F (t, s))
               (show 1 ≤ p.q from Fact.out))
      convert ENNReal.rpow_le_rpow hn p.pos.le using 1
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) ht,
        p.q_toReal, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    _ = ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ^ p.val ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const _)
    _ ≤ ∫⁻ _s, C ^ p.val ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC, hF.prodMk_right] with s hs hsm
      rw [eLpNorm_eq_eLpNorm' (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) hsm, p.q_toReal] at hs
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
      exact ENNReal.rpow_le_rpow hs p.pos.le
    _ = C ^ p.val := by simp only [lintegral_const, measure_univ, mul_one]

/-- The probability-average estimate used by this averaging construction. -/
theorem _root_.PParabolic.Analysis.Internal.MovingTimeAverages.eLpNorm_probability_average_le (p : PParabolic.Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C :=
  average_bound p hF hC
end Average


private def averageMeasure (h : ℝ) : Measure ℝ :=
  (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)

private theorem averageMeasure_probability {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (averageMeasure h) := by
  constructor
  simp only [averageMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hh)) ENNReal.ofReal_ne_top

private theorem integral_averageMeasure {h : ℝ} (hh : 0 < h) (g : ℝ → X) :
    (∫ s, g s ∂averageMeasure h) = h⁻¹ • ∫ s in Ioc 0 h, g s := by
  rw [averageMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hh.le]

omit [NormedSpace ℝ X] in
private theorem moving_product (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) (ν : Measure ℝ) [SFinite ν] :
    AEStronglyMeasurable (fun z : ℝ × ℝ => f (z.1 + z.2)) (volume.prod ν) :=
  hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
    (measurePreserving_add_prod volume ν)

omit [NormedSpace ℝ X] in
/-- Every finite moving window is genuinely Bochner integrable at every real time. -/
theorem _root_.PParabolic.Analysis.Internal.integrableOn_movingTimeAverage (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) (h t : ℝ) :
    IntegrableOn (fun s => f (t + s)) (Ioc 0 h) := by
  have ht := hf.comp_measurePreserving (measurePreserving_add_left volume t)
  exact ((ht.locallyIntegrable Fact.out).integrableOn_isCompact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

/-- The forward average has coefficient-one Lp contraction. -/
theorem _root_.PParabolic.Analysis.Internal.eLpNorm_movingTimeAverage_le (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) :
    eLpNorm (PParabolic.Analysis.Internal.movingTimeAverage h f) p.q volume ≤ eLpNorm f p.q volume := by
  let ν := Wiener.averageMeasure h
  have : IsProbabilityMeasure ν := Wiener.averageMeasure_probability hh
  have hb := Wiener.average_bound p (Wiener.moving_product p hf ν)
    (C := eLpNorm f p.q volume) (Eventually.of_forall fun s =>
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (measurePreserving_add_right volume s)).le)
  change eLpNorm (fun t => h⁻¹ • ∫ s in Ioc 0 h, f (t + s)) p.q volume ≤ _
  simpa only [ν, Wiener.integral_averageMeasure hh] using hb

/-- No global L1 or pointwise bound is needed for Lp membership of the literal average. -/
theorem _root_.PParabolic.Analysis.Internal.memLp_movingTimeAverage (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) :
    MemLp (PParabolic.Analysis.Internal.movingTimeAverage h f) p.q volume := by
  exact (memLp_iff_eLpNorm_of_pos (p := p.q) (ENNReal.ofReal_pos.mpr p.pos)).2
    ((PParabolic.Analysis.Internal.eLpNorm_movingTimeAverage_le p hf hh).trans_lt hf.eLpNorm_lt_top)

variable [CompleteSpace X]

private theorem moving_sub_eq_average (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∫ s, (f (t + s) - f t) ∂averageMeasure h) = PParabolic.Analysis.Internal.movingTimeAverage h f t - f t := by
  have : IsProbabilityMeasure (averageMeasure h) := averageMeasure_probability hh
  have hi := (PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p hf h t).smul_measure
    (c := (ENNReal.ofReal h)⁻¹) (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr hh)))
  change Integrable (fun s => f (t + s)) (averageMeasure h) at hi
  rw [integral_sub hi (integrable_const _), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul, integral_averageMeasure hh]
  rfl

private theorem moving_sub_bound (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h)
    {C : ℝ≥0∞} (hC : ∀ s ∈ Ioc 0 h,
      eLpNorm (fun t => f (t + s) - f t) p.q volume ≤ C) :
    eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage h f t - f t) p.q volume ≤ C := by
  let ν := averageMeasure h
  have : IsProbabilityMeasure ν := averageMeasure_probability hh
  have hp := (moving_product p hf ν).sub hf.aestronglyMeasurable.comp_fst
  have hb := average_bound p hp (C := C) ?_
  · change eLpNorm (fun t => ∫ s, f (t + s) - f t ∂ν) p.q volume ≤ C at hb
    simpa only [ν, moving_sub_eq_average p hf hh] using hb
  · apply Measure.ae_smul_measure
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hC)

/-- Actual strong Lp convergence of the literal averages as their positive lengths tend to zero.
The filter is arbitrary, so in particular any positive sequence tending to zero is covered. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    {h : ι → ℝ} (hh : ∀ i, 0 < h i) (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage (h i) f t - f t)
      p.q volume) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have hc := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hf).eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 hc
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with i hi
  apply Wiener.moving_sub_bound p hf (hh i)
  intro s hs
  have hds : -s ∈ Metric.ball (0 : ℝ) δ := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs.1]
    exact hs.2.trans_lt hi
  have hd' : eLpNorm (fun t => f (t - -s) - f t) p.q volume < ε := hd hds
  apply le_of_lt
  simpa only [sub_neg_eq_add] using hd'

/-- Strong convergence in the actual Banach space of Lp equivalence classes. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_movingTimeAverage_toLp {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    {h : ι → ℝ} (hh : ∀ i, 0 < h i) (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => (PParabolic.Analysis.Internal.memLp_movingTimeAverage p hf (hh i)).toLp
      (PParabolic.Analysis.Internal.movingTimeAverage (h i) f)) l (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [Lp.edist_toLp_toLp]
  exact PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p hf hh ht

end Wiener
