/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LpTranslation
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener


/-! Strong global Lp convergence of actual scalar-kernel Banach-valued convolutions. -/

@[expose] public section

open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace Wiener

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Average
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
private theorem average_bound (p : PParabolic.Exponent) {F : A × B → X}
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

private theorem kernel_probability {κ : ℝ → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    IsProbabilityMeasure (volume.withDensity (fun s => ENNReal.ofReal (κ s))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
      (Eventually.of_forall hn), hi, ENNReal.ofReal_one]

private theorem kernel_integral {κ : ℝ → ℝ} (hc : Continuous κ)
    (hn : ∀ s, 0 ≤ κ s) (g : ℝ → X) :
    (∫ s, g s ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      ∫ s, κ s • g s := by
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

omit [NormedSpace ℝ X] in
private theorem translation_product (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) (ν : Measure ℝ) [SFinite ν] :
    AEStronglyMeasurable (fun z : ℝ × ℝ => f (z.1 - z.2)) (volume.prod ν) :=
  hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
    (measurePreserving_sub_prod volume ν)

/-- A nonnegative normalized compact scalar kernel contracts the global Banach-valued Lp
seminorm. The convolution is Mathlib's literal scalar-multiplication integral. -/
theorem _root_.PParabolic.Analysis.Internal.eLpNorm_convolution_le (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {κ : ℝ → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    eLpNorm (κ ⋆[lsmul ℝ ℝ, volume] f) p.q volume ≤ eLpNorm f p.q volume := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  have : IsProbabilityMeasure ν := Wiener.kernel_probability hc hs hn hi
  have hb := Wiener.average_bound p (Wiener.translation_product p hf ν)
    (C := eLpNorm f p.q volume) (Eventually.of_forall fun s =>
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (measurePreserving_sub_right volume s)).le)
  dsimp only [ν] at hb
  change eLpNorm (fun t => ∫ s, κ s • f (t - s)) p.q volume ≤ _
  simpa only [Wiener.kernel_integral hc hn] using hb

/-- Each actual convolution is globally in Lp, even when the input is not globally L1. -/
theorem _root_.PParabolic.Analysis.Internal.memLp_convolution (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {κ : ℝ → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    MemLp (κ ⋆[lsmul ℝ ℝ, volume] f) p.q volume := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  have : IsProbabilityMeasure ν := Wiener.kernel_probability hc hs hn hi
  constructor
  · have hm := (Wiener.translation_product p hf ν).integral_prod_right'
    dsimp only [ν] at hm
    change AEStronglyMeasurable (fun t => ∫ s, κ s • f (t - s)) volume
    simpa only [Wiener.kernel_integral hc hn] using hm
  · exact (PParabolic.Analysis.Internal.eLpNorm_convolution_le p hf hc hs hn hi).trans_lt hf.eLpNorm_lt_top

/-- For a compact continuous kernel the literal convolution integral exists at every time. -/
theorem _root_.PParabolic.Analysis.Internal.convolutionExists_of_memLp (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {κ : ℝ → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) : ConvolutionExists κ f (lsmul ℝ ℝ) volume :=
  hs.convolutionExists_left (lsmul ℝ ℝ) hc (hf.locallyIntegrable Fact.out)

variable [CompleteSpace X]

private theorem convolution_sub_eq_average (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {κ : ℝ → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) (t : ℝ) :
    (∫ s, (f (t - s) - f t) ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      (κ ⋆[lsmul ℝ ℝ, volume] f) t - f t := by
  rw [kernel_integral hc hn]
  simp_rw [smul_sub]
  have hex : Integrable (fun s => κ s • f (t - s)) volume :=
    PParabolic.Analysis.Internal.convolutionExists_of_memLp p hf hc hs t
  rw [integral_sub hex
    ((hc.integrable_of_hasCompactSupport hs).smul_const (f t)), integral_smul_const,
    hi, one_smul]
  rfl

private theorem convolution_sub_bound (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {κ : ℝ → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1)
    {C : ℝ≥0∞} (hC : ∀ s, κ s ≠ 0 →
      eLpNorm (fun t => f (t - s) - f t) p.q volume ≤ C) :
    eLpNorm (fun t => (κ ⋆[lsmul ℝ ℝ, volume] f) t - f t) p.q volume ≤ C := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  have : IsProbabilityMeasure ν := kernel_probability hc hs hn hi
  have hprod := (translation_product p hf ν).sub hf.aestronglyMeasurable.comp_fst
  have hb := average_bound p hprod (C := C) ?_
  · dsimp only [ν] at hb
    simpa only [Pi.sub_apply, convolution_sub_eq_average p hf hc hs hn hi] using hb
  · apply (ae_withDensity_iff hc.measurable.ennreal_ofReal).2
    exact Eventually.of_forall fun s hs' =>
      hC s (fun hz => hs' (by simp only [hz, ENNReal.ofReal_zero]))

/-- Nonnegative normalized compact kernels supported in shrinking radii converge strongly
on every actual global Banach-valued Lp profile. Continuous kernels suffice; smooth kernels
are included. No global L1, pointwise bound, or separability of the target is assumed. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    {κ : ι → ℝ → ℝ} {r : ι → ℝ}
    (hc : ∀ i, Continuous (κ i)) (hs : ∀ i, HasCompactSupport (κ i))
    (hn : ∀ i s, 0 ≤ κ i s) (hi : ∀ i, ∫ s, κ i s = 1)
    (hr : Tendsto r l (𝓝 0)) (hκr : ∀ i s, κ i s ≠ 0 → |s| ≤ r i) :
    Tendsto (fun i => eLpNorm (fun t => (κ i ⋆[lsmul ℝ ℝ, volume] f) t - f t)
      p.q volume) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have ht := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hf).eventually
    (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 ht
  have hw : ∀ᶠ i in l, r i < δ := hr.eventually (gt_mem_nhds hδ)
  filter_upwards [hw] with i hwi
  exact Wiener.convolution_sub_bound p hf (hc i) (hs i) (hn i) (hi i) fun s hsi =>
    (hd (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (hκr i s hsi).trans_lt hwi)).le

/-- The same approximation in the actual Banach space of Lp equivalence classes. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_convolution_toLp {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    {κ : ι → ℝ → ℝ} {r : ι → ℝ}
    (hc : ∀ i, Continuous (κ i)) (hs : ∀ i, HasCompactSupport (κ i))
    (hn : ∀ i s, 0 ≤ κ i s) (hi : ∀ i, ∫ s, κ i s = 1)
    (hr : Tendsto r l (𝓝 0)) (hκr : ∀ i s, κ i s ≠ 0 → |s| ≤ r i) :
    Tendsto (fun i => (PParabolic.Analysis.Internal.memLp_convolution p hf (hc i) (hs i) (hn i) (hi i)).toLp
      (κ i ⋆[lsmul ℝ ℝ, volume] f)) l (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [Lp.edist_toLp_toLp]
  exact PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p hf hc hs hn hi hr hκr

end Wiener
