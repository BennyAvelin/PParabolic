/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
public import PParabolic.Capacity.Infrastructure.Necessity.ZeroTraceForwardAverage
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.GeneralReference.CapacityDatum
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.HasZeroReferenceValues

import PParabolic.Analysis.LpTranslation
import PParabolic.Comparison.DifferenceEnergy.LpSections
import PParabolic.Comparison.DifferenceEnergy.VectorSections
import PParabolic.FunctionSpaces.TimeDependent.ProbabilityAverages
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource

/-! Approximation of time profiles by forward exponential averages. -/

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open Set Filter MeasureTheory
open scoped ENNReal Topology
open scoped Topology ENNReal

namespace PParabolic.Capacity.Internal

/-- For every positive scale, the forward exponential kernel defines a probability measure. -/
theorem isProbabilityMeasure_forwardExponentialKernel (τ : ℝ) (hτ : 0 < τ) :
    IsProbabilityMeasure (volume.withDensity (fun r =>
      ENNReal.ofReal (Capacity.Internal.forwardExponentialKernel τ r))) := by
  let k := Capacity.Internal.forwardExponentialKernel τ
  have hkmeas : Measurable k := by
    dsimp [k, Capacity.Internal.forwardExponentialKernel]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).measurable.indicator
        measurableSet_Ioi
  have hkint : Integrable k := by
    have hbase := Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ 0
    have hmul := hbase.const_mul τ⁻¹
    have heq : k = (Ioi (0:ℝ)).indicator
        (fun r => τ⁻¹ * Real.exp (-r/τ)) := rfl
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hmul
  have hkpos : ∀ r, 0 ≤ k r := by
    intro r
    by_cases hr : r ∈ Ioi (0:ℝ)
    · dsimp [k, Capacity.Internal.forwardExponentialKernel]
      rw [indicator_of_mem hr]
      exact mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
    · simp [k, Capacity.Internal.forwardExponentialKernel, hr]
  have hmass : (∫ r, k r) = 1 := by
    dsimp [k, Capacity.Internal.forwardExponentialKernel]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    simpa using Capacity.Internal.Necessity.forward_exponential_kernel_mass_one hτ 0
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hkint (Eventually.of_forall hkpos), hmass,
    ENNReal.ofReal_one]


end PParabolic.Capacity.Internal

namespace PParabolic.FunctionSpaces.Evolution

/-- The forward exponential law is supported on positive shifts and has an explicit exponential tail. -/
theorem forward_exponential_probability_tail (τ : ℝ) (hτ : 0 < τ) :
    let k : ℝ → ℝ := (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ))
    let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (k s))
    IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧
      ∀ δ : ℝ, 0 ≤ δ → ν (Ioi δ) = ENNReal.ofReal (Real.exp (-δ/τ)) := by
  dsimp only
  let k : ℝ → ℝ := (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ))
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (k s))
  have hbase : IntegrableOn (fun s : ℝ => τ⁻¹ * Real.exp (-s/τ)) (Ioi 0) :=
    (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ 0).const_mul _
  have hk : Integrable k := (integrable_indicator_iff measurableSet_Ioi).mpr hbase
  have hn : ∀ s, 0 ≤ k s := by
    intro s
    by_cases hs : s ∈ Ioi (0:ℝ)
    · simpa only [k, indicator_of_mem hs] using
        mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos (-s/τ)).le
    · simp [k,hs]
  have hmass : (∫ s, k s) = 1 := by
    rw [show k = (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ)) from rfl,
      integral_indicator measurableSet_Ioi, integral_const_mul]
    simpa using PParabolic.Capacity.Internal.Necessity.forward_exponential_kernel_mass_one hτ 0
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall hn), hmass,
      ENNReal.ofReal_one]
  have hnegative : ν (Iic 0) = 0 := by
    rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
      withDensity_apply _ measurableSet_Iic]
    calc
      _ = ∫⁻ _s in Iic (0:ℝ), (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
        have hs' : s ∉ Ioi (0:ℝ) := not_lt_of_ge (show s ≤ 0 from hs)
        simp only [k, indicator_of_notMem hs', ENNReal.ofReal_zero]
      _ = 0 := lintegral_zero
  refine ⟨hprob,hnegative,?_⟩
  intro δ hδ
  change ν (Ioi δ) = _
  rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
    withDensity_apply _ measurableSet_Ioi]
  have he : (∫⁻ s in Ioi δ, ENNReal.ofReal (k s)) =
      ∫⁻ s in Ioi δ, ENNReal.ofReal (τ⁻¹ * Real.exp (-s/τ)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [show k s = τ⁻¹ * Real.exp (-s/τ) from indicator_of_mem (lt_of_le_of_lt hδ hs) _]
  rw [he]
  have hi : IntegrableOn (fun s : ℝ => τ⁻¹ * Real.exp (-s/τ)) (Ioi δ) :=
    (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ δ).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
    (fun s => mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le))]
  rw [integral_const_mul]
  have hm := PParabolic.Capacity.Internal.Necessity.forward_exponential_kernel_mass_one hτ δ
  have he' : (∫ s in Ioi δ, Real.exp ((δ-s)/τ)) =
      Real.exp (δ/τ) * ∫ s in Ioi δ, Real.exp (-s/τ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    calc
      Real.exp ((δ-s)/τ) = Real.exp (δ/τ + -s/τ) := by congr 1; ring
      _ = Real.exp (δ/τ) * Real.exp (-s/τ) := by rw [Real.exp_add]
  rw [he'] at hm
  have hExp : Real.exp (δ/τ) ≠ 0 := (Real.exp_pos _).ne'
  have hinv : (Real.exp (δ/τ))⁻¹ = Real.exp (-δ/τ) := by
    rw [neg_div, Real.exp_neg]
  congr 1
  calc
    τ⁻¹ * ∫ s in Ioi δ, Real.exp (-s/τ) =
        (Real.exp (δ/τ))⁻¹ *
          (τ⁻¹ * (Real.exp (δ/τ) * ∫ s in Ioi δ, Real.exp (-s/τ))) := by
      field_simp
    _ = Real.exp (-δ/τ) := by rw [hm, mul_one, hinv]

/-- As the scale tends to zero, the forward exponential measures concentrate near the origin. -/
theorem forward_exponential_concentrates (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ => (volume.withDensity (fun s => ENNReal.ofReal
      ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))) (Ioo (-δ) δ)ᶜ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun τ : ℝ => τ⁻¹) (𝓝[>] (0:ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have htail : Tendsto (fun τ : ℝ => ENNReal.ofReal (Real.exp (-(δ/2)/τ)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hinv.const_mul_atTop (by positivity : 0 < δ/2)))
    have hh' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    convert hh' using 1
    ext τ
    congr 2
    ring
    simp only [ENNReal.ofReal_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · exact Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal
      ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))
    have hprob := (PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ).1
    let _ : IsProbabilityMeasure ν := hprob
    have hneg : ν (Iic 0) = 0 := (PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ).2.1
    have ht : ν (Ioi (δ/2)) = ENNReal.ofReal (Real.exp (-(δ/2)/τ)) :=
      (PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ).2.2 (δ/2) (by linarith)
    have hsub : (Ioo (-δ) δ)ᶜ ⊆ Iic 0 ∪ Ioi (δ/2) := by
      intro s hs
      by_cases h : s ≤ 0
      · exact Or.inl h
      · right
        have hs' : ¬ (-δ < s ∧ s < δ) := hs
        change δ/2 < s
        have hs0 : 0 < s := lt_of_not_ge h
        have hds : δ ≤ s := le_of_not_gt (fun hsδ => hs' ⟨by linarith,hsδ⟩)
        linarith
    calc
      ν (Ioo (-δ) δ)ᶜ ≤ ν (Iic 0 ∪ Ioi (δ/2)) := measure_mono hsub
      _ ≤ ν (Iic 0) + ν (Ioi (δ/2)) := measure_union_le _ _
      _ = ENNReal.ofReal (Real.exp (-(δ/2)/τ)) := by rw [hneg,ht,zero_add]

private theorem forward_exponential_strong_full
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (p : Exponent) (f : ℝ → X) (hf : MemLp f p.q volume) :
    Tendsto (fun τ : ℝ => eLpNorm
      (fun t => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • f s) - f t)
      p.q volume) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let ν : ℝ → Measure ℝ := fun τ => volume.withDensity (fun s => ENNReal.ofReal
    ((Ioi 0).indicator (fun r => τ⁻¹ * Real.exp (-r/τ)) s))
  let F : ℝ → ℝ × ℝ → X := fun _ z => f (z.1+z.2)-f z.1
  have htrans : Tendsto (fun s : ℝ => eLpNorm (fun t => f (t+s)-f t) p.q volume)
      (𝓝 0) (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0:ℝ)
    have h := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hf).comp hneg
    simpa only [Function.comp_def, sub_neg_eq_add] using h
  have henergy (s : ℝ) :
      (∫⁻ t, ‖f (t+s)-f t‖ₑ ^ p.val ∂volume) =
        (eLpNorm (fun t => f (t+s)-f t) p.q volume) ^ p.val := by
    have hfmeas := hf.aestronglyMeasurable
    exact PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
      ((hfmeas.comp_measurePreserving
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) s)).sub hfmeas)
  have henergy_tendsto : Tendsto
      (fun s : ℝ => ∫⁻ t, ‖f (t+s)-f t‖ₑ ^ p.val ∂volume) (𝓝 0) (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := p.val)).continuousAt.tendsto.comp htrans
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos p.pos, ← henergy] using h
  have hM : (2 * eLpNorm f p.q volume) ^ p.val ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg p.pos.le
    exact ENNReal.mul_ne_top (by norm_num) hf.eLpNorm_ne_top
  have hglobal : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ s,
      (∫⁻ t, ‖F τ (t,s)‖ₑ ^ p.val ∂volume) ≤ (2 * eLpNorm f p.q volume) ^ p.val := by
    apply Eventually.of_forall
    intro τ s
    have hdiff :
        (f ∘ (fun t : ℝ => t+s)) - f = fun t => f (t+s)-f t := by
      funext t
      rfl
    have hnorm : eLpNorm (fun t => f (t+s)-f t) p.q volume ≤
        2 * eLpNorm f p.q volume := by
      rw [← hdiff]
      calc
        _ ≤ eLpNorm (f ∘ (fun t : ℝ => t+s)) p.q volume + eLpNorm f p.q volume :=
          eLpNorm_sub_le (show 1 ≤ p.q from Fact.out)
        _ = _ := by rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
          (measurePreserving_add_right (μ := (volume : Measure ℝ)) s), two_mul]
    change (∫⁻ t, ‖f (t+s)-f t‖ₑ ^ p.val ∂volume) ≤
      (2 * eLpNorm f p.q volume) ^ p.val
    rw [henergy s]
    exact ENNReal.rpow_le_rpow hnorm p.pos.le
  have hFmeas : ∀ᶠ τ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F τ) (volume.prod (ν τ)) := by
    filter_upwards [] with τ
    have hshift : AEStronglyMeasurable (fun z : ℝ × ℝ => f (z.1+z.2))
        (volume.prod (ν τ)) :=
      hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
        (measurePreserving_add_prod volume (ν τ))
    exact hshift.sub hf.aestronglyMeasurable.comp_fst
  have hprob : ∀ᶠ τ in 𝓝[>] (0:ℝ), IsProbabilityMeasure (ν τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ |>.1
  have hconcentration : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set ℝ, MeasurableSet S ∧
      Tendsto (fun τ => ν τ S) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ s ∉ S,
        (∫⁻ t, ‖F τ (t,s)‖ₑ ^ p.val ∂volume) ≤ ε := by
    intro ε hε
    have hsmall := ENNReal.tendsto_nhds_zero.mp henergy_tendsto ε hε
    obtain ⟨δ,hδ,hδsmall⟩ := Metric.mem_nhds_iff.mp hsmall
    refine ⟨(Ioo (-δ) δ)ᶜ, measurableSet_Ioo.compl,
      PParabolic.FunctionSpaces.Evolution.forward_exponential_concentrates δ hδ, ?_⟩
    apply Eventually.of_forall
    intro τ s hs
    have hs' : s ∈ Ioo (-δ) δ := by simpa using hs
    have hball : s ∈ Metric.ball (0:ℝ) δ := by
      change dist s 0 < δ
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr hs'
    simpa only [Set.mem_ofPred_eq, F] using hδsmall hball
  have haverage := PParabolic.FunctionSpaces.Evolution.tendsto_probability_average_energy_zero
    (μ := volume) (𝓝[>] (0:ℝ)) ν hprob p F
    ((2 * eLpNorm f p.q volume) ^ p.val) hM hFmeas hglobal hconcentration
  have haverageNorm : Tendsto (fun τ : ℝ => eLpNorm
      (fun t => ∫ s, F τ (t,s) ∂ν τ) p.q volume)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1/p.val)).continuousAt.tendsto.comp haverage
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] at h
    apply h.congr'
    filter_upwards [hFmeas, hprob] with τ hτmeas hτprob
    let _ : IsProbabilityMeasure (ν τ) := hτprob
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne
      hτmeas.integral_prod_right', p.q_toReal]
  have hfuture : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      (fun t => ∫ s, F τ (t,s) ∂ν τ) =ᵐ[volume]
        fun t => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • f s) - f t := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    let k : ℝ → ℝ := (Ioi 0).indicator (fun r => τ⁻¹ * Real.exp (-r/τ))
    let ντ : Measure ℝ := volume.withDensity (fun r => ENNReal.ofReal (k r))
    have hντ : ν τ = ντ := rfl
    let _ : IsProbabilityMeasure ντ := PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ |>.1
    have hkmeas : Measurable k :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).measurable.indicator measurableSet_Ioi
    have hkpos : ∀ r, 0 ≤ k r := by
      intro r
      by_cases hr : r ∈ Ioi (0:ℝ)
      · simp only [k, indicator_of_mem hr]
        exact mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
      · simp [k,hr]
    have hshiftMem : MemLp (fun z : ℝ × ℝ => f (z.1+z.2)) p.q (volume.prod ντ) := by
      let g : ℝ × ℝ → X := fun z => f (z.1+z.2)
      have hgm : AEStronglyMeasurable g (volume.prod ντ) :=
        hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
          (measurePreserving_add_prod volume ντ)
      have henergy : (∫⁻ z, ‖g z‖ₑ ^ p.val ∂volume.prod ντ) =
          (eLpNorm f p.q volume) ^ p.val := by
        rw [lintegral_prod _ (hgm.enorm.pow_const _), lintegral_lintegral_swap (hgm.enorm.pow_const _)]
        have he (s : ℝ) : (∫⁻ t, ‖g (t,s)‖ₑ ^ p.val ∂volume) =
            (eLpNorm f p.q volume) ^ p.val := by
          have htr := measurePreserving_add_right (μ := (volume : Measure ℝ)) s
          change (∫⁻ t, ‖(f ∘ (fun t : ℝ => t+s)) t‖ₑ ^ p.val ∂volume) = _
          rw [PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
            (hf.aestronglyMeasurable.comp_measurePreserving htr),
            eLpNorm_comp_measurePreserving hf.aestronglyMeasurable htr]
        simp only [he, lintegral_const, measure_univ, mul_one]
      apply (memLp_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero p.q_lt_top.ne hgm).mpr
      rw [p.q_toReal, henergy]
      exact ENNReal.rpow_lt_top_of_nonneg p.pos.le hf.eLpNorm_ne_top
    have hshiftInt : ∀ᵐ t ∂volume, Integrable (fun s => f (t+s)) ντ := by
      have hpow : Integrable (fun z : ℝ × ℝ => ‖f (z.1+z.2)‖ ^ p.val) (volume.prod ντ) := by
        have hi := hshiftMem.norm_rpow p.q_ne_zero p.q_lt_top.ne
        exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hi)
      filter_upwards [hshiftMem.aestronglyMeasurable.prodMk_left, hpow.prod_right_ae] with t hmt hit
      have hm : MemLp (fun s => f (t+s)) p.q ντ :=
        (integrable_norm_rpow_iff hmt p.q_ne_zero p.q_lt_top.ne).mp
          (by simpa only [p.q_toReal] using hit)
      exact hm.integrable (show 1 ≤ p.q from Fact.out)
    filter_upwards [hshiftInt] with t ht
    have hconstant : Integrable (fun _ : ℝ => f t) ντ := integrable_const (f t)
    have he : (∫ s, f (t+s) ∂ντ) = ∫ s in Ioi t,
        (τ⁻¹ * Real.exp ((t-s)/τ)) • f s := by
      rw [show ντ = volume.withDensity (fun r => ENNReal.ofReal (k r)) from rfl,
        integral_withDensity_eq_integral_toReal_smul hkmeas.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hkpos _)]
      exact PParabolic.Capacity.Internal.forward_exponential_increment_eq_future τ
        (fun z : Unit × ℝ => f z.2) () t
    change (∫ s, f (t+s) - f t ∂ντ) = _
    rw [integral_sub ht hconstant, integral_const, Measure.real_def,
      (PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ).1.measure_univ, ENNReal.toReal_one,
      one_smul, he]
  apply haverageNorm.congr'
  filter_upwards [hfuture] with τ hτeq
  exact eLpNorm_congr_ae hτeq

/--
The forward exponential average converges strongly to a general Banach-valued
Lp profile on every compact time slab lying above its initial time. -/
theorem tendsto_forward_exponential_average
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (p : Exponent) {b a c : ℝ} (hba : b < a) (_hac : a < c)
    (w : ℝ → X)
    (hw : MemLp w p.q (volume.restrict (Ioi b))) :
    Tendsto (fun τ : ℝ => eLpNorm
      (fun t => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • w s) - w t)
      p.q (volume.restrict (Ioo a c))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let f : ℝ → X := (Ioi b).indicator w
  have hf : MemLp f p.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hw
  have hfull := PParabolic.FunctionSpaces.Evolution.forward_exponential_strong_full p f hf
  have hrestrict (τ : ℝ) : eLpNorm
      (fun t => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • w s) - w t)
      p.q (volume.restrict (Ioo a c)) ≤
      eLpNorm
        (fun t => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • f s) - f t)
        p.q volume := by
    have hEq : (fun t => (∫ s in Ioi t,
        (τ⁻¹ * Real.exp ((t-s)/τ)) • w s) - w t) =ᵐ[volume.restrict (Ioo a c)]
        fun t => (∫ s in Ioi t,
          (τ⁻¹ * Real.exp ((t-s)/τ)) • f s) - f t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htB : b < t := hba.trans ht.1
      have hfuture : (∫ s in Ioi t,
          (τ⁻¹ * Real.exp ((t-s)/τ)) • w s) =
          ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • f s := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hsB : b < s := htB.trans hs
        change (τ⁻¹ * Real.exp ((t-s)/τ)) • w s =
          (τ⁻¹ * Real.exp ((t-s)/τ)) • (Ioi b).indicator w s
        have hfs : (Ioi b).indicator w s = w s := indicator_of_mem hsB _
        rw [hfs]
      have hvalue : f t = w t := indicator_of_mem htB _
      rw [hfuture, hvalue]
    rw [eLpNorm_congr_ae hEq]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfull
  · exact Eventually.of_forall fun _ => bot_le
  · exact Eventually.of_forall hrestrict

/-- Forward exponential averaging contracts the `L^p` norm on a future half-line. -/
theorem eLpNorm_forward_exponential_average_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : Exponent) (b : ℝ) (w : ℝ → X)
    (hw : MemLp w p.q (volume.restrict (Ioi b))) (τ : ℝ) (hτ : 0 < τ) :
    eLpNorm (fun t => ∫ s in Ioi t,
      (τ⁻¹ * Real.exp ((t-s)/τ)) • w s) p.q (volume.restrict (Ioi b)) ≤
      eLpNorm w p.q (volume.restrict (Ioi b)) := by
  let f : ℝ → X := (Ioi b).indicator w
  have hf : MemLp f p.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hw
  let ν : Measure ℝ := volume.withDensity (fun r =>
    ENNReal.ofReal (Capacity.Internal.forwardExponentialKernel τ r))
  letI : IsProbabilityMeasure ν := PParabolic.Capacity.Internal.isProbabilityMeasure_forwardExponentialKernel τ hτ
  let F : ℝ × ℝ → X := fun z => f (z.1 + z.2)
  have hF : AEStronglyMeasurable F (volume.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
      (measurePreserving_add_prod volume ν)
  have hshift (r : ℝ) : eLpNorm (fun t => F (t,r)) p.q volume =
      eLpNorm f p.q volume := by
    change eLpNorm (fun t => f (t+r)) p.q volume = _
    calc
      _ = eLpNorm (f ∘ fun t : ℝ => t+r) p.q volume := by rfl
      _ = _ := eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
  have havg := PParabolic.Regularity.Internal.LocalEnergy.Weak.probability_average_eLpNorm_le p hF
      (C := eLpNorm f p.q volume) (Eventually.of_forall fun r => le_of_eq (hshift r))
  have hrepr (t : ℝ) :
      (∫ r, F (t,r) ∂ν) = ∫ s in Ioi t,
        (τ⁻¹ * Real.exp ((t-s)/τ)) • f s := by
    let k := Capacity.Internal.forwardExponentialKernel τ
    have hkmeas : Measurable k := by
      dsimp [k, Capacity.Internal.forwardExponentialKernel]
      exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).measurable.indicator
          measurableSet_Ioi
    have hkpos : ∀ r, 0 ≤ k r := by
      intro r
      by_cases hr : r ∈ Ioi (0:ℝ)
      · dsimp [k, Capacity.Internal.forwardExponentialKernel]
        rw [indicator_of_mem hr]
        exact mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
      · simp [k, Capacity.Internal.forwardExponentialKernel, hr]
    calc
      (∫ r, F (t,r) ∂ν) = ∫ r, f (t+r) ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with r
        rfl
      _ = ∫ r, (Capacity.Internal.forwardExponentialKernel τ r) • f (t+r) := by
        rw [show ν = volume.withDensity (fun r => ENNReal.ofReal
          (Capacity.Internal.forwardExponentialKernel τ r)) from rfl,
          integral_withDensity_eq_integral_toReal_smul hkmeas.ennreal_ofReal
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        filter_upwards [] with r
        rw [ENNReal.toReal_ofReal (hkpos r)]
      _ = ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • f s :=
        Capacity.Internal.forward_exponential_increment_eq_future τ
          (fun z : Unit × ℝ => f z.2) () t
  have heq : (fun t => ∫ r, F (t,r) ∂ν) =ᵐ[volume]
      fun t => ∫ s in Ioi t,
        (τ⁻¹ * Real.exp ((t-s)/τ)) • f s := by
    filter_upwards [] with t
    exact hrepr t
  have hrestrict : (fun t => ∫ s in Ioi t,
      (τ⁻¹ * Real.exp ((t-s)/τ)) • f s) =ᵐ[volume.restrict (Ioi b)]
      fun t => ∫ s in Ioi t,
        (τ⁻¹ * Real.exp ((t-s)/τ)) • w s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change (τ⁻¹ * Real.exp ((t-s)/τ)) • (Ioi b).indicator w s = _
    have hbt : b < t := ht
    have hts : t < s := hs
    have hbs : s ∈ Ioi b := hbt.trans hts
    simp only [indicator_of_mem hbs]
  calc
    _ = eLpNorm (fun t => ∫ s in Ioi t,
        (τ⁻¹ * Real.exp ((t-s)/τ)) • f s) p.q (volume.restrict (Ioi b)) :=
      eLpNorm_congr_ae hrestrict.symm
    _ ≤ eLpNorm (fun t => ∫ r, F (t,r) ∂ν) p.q volume := by
      rw [eLpNorm_congr_ae heq]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ eLpNorm f p.q volume := havg
    _ = eLpNorm w p.q (volume.restrict (Ioi b)) := by
      rw [show f = (Ioi b).indicator w from rfl,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet]

/--
The shared literal
future exponential average, with its real prefactor inside the integral. -/
noncomputable def forwardExponentialAverage
    {α : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (τ : ℝ) (f : α × ℝ → X) : α × ℝ → X := fun z =>
  ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • f (z.1,s)

/--
Inputs equal almost everywhere on the future cylinder have equal literal future
averages at every real scale. -/
theorem forwardExponentialAverage_congr_ae
    {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (D : Set (Space n)) (b : ℝ) (hD : MeasurableSet D)
    (f g : Space n × ℝ → X)
    (hfg : f =ᵐ[volume.restrict (D ×ˢ Ioi b)] g) (τ : ℝ) :
    PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f =ᵐ[volume.restrict (D ×ˢ Ioi b)]
      PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ g := by
  let μ : Measure (Space n) := volume.restrict D
  have hmeasure : μ.prod (volume.restrict (Ioi b)) =
      volume.restrict (D ×ˢ Ioi b) := by
    dsimp [μ]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [← hmeasure] at hfg
  have hsections : ∀ᵐ x ∂μ,
      (fun s : ℝ => f (x,s)) =ᵐ[volume.restrict (Ioi b)] fun s => g (x,s) :=
    Measure.ae_ae_eq_curry_of_prod hfg
  have hU : MeasurableSet (D ×ˢ Ioi b) := hD.prod measurableSet_Ioi
  have hsections_z : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioi b),
      (fun s : ℝ => f (z.1,s)) =ᵐ[volume.restrict (Ioi b)] fun s => g (z.1,s) := by
    rw [← hmeasure]
    exact (Measure.quasiMeasurePreserving_fst
      (μ := μ) (ν := volume.restrict (Ioi b))).ae hsections
  filter_upwards [hsections_z, ae_restrict_mem hU] with z hx hz
  have htime : (fun s : ℝ => f (z.1,s)) =ᵐ[volume.restrict (Ioi b)]
      fun s => g (z.1,s) := hx
  have hzb : b < z.2 := hz.2
  have hsub : Ioi z.2 ⊆ Ioi b := by
    intro s hs
    change z.2 < s at hs
    change b < s
    exact hzb.trans hs
  have hfuture : (fun s : ℝ => f (z.1,s)) =ᵐ[volume.restrict (Ioi z.2)]
      fun s => g (z.1,s) :=
    htime.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  change (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • f (z.1,s)) =
    ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • g (z.1,s)
  apply integral_congr_ae
  exact hfuture.mono fun s hs =>
    congrArg (fun y : X => (τ⁻¹ * Real.exp ((z.2-s)/τ)) • y) (by simpa using hs)

private theorem source_height_future_average_memLp
    {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Exponent) (D : Set (Space n)) (b : ℝ) (hD : MeasurableSet D)
    (f : Space n × ℝ → X)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioi b)))
    (τ : ℝ) (hτ : 0 < τ) :
    MemLp (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f) p.q
      (volume.restrict (D ×ˢ Ioi b)) := by
  let U := D ×ˢ Ioi b
  let S : Set (Space n × ℝ) := univ ×ˢ Ioi b
  let μ : Measure (Space n) := volume.restrict D
  let Fext : Space n × ℝ → X := S.indicator f
  have hmeasure : (μ.prod volume).restrict S = volume.restrict U := by
    rw [← Measure.prod_restrict (μ := μ) (ν := volume)
      (s := univ) (t := Ioi b)]
    simp only [Measure.restrict_univ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfext : MemLp Fext p.q (μ.prod volume) := by
    change MemLp (S.indicator f) p.q (μ.prod volume)
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet, hmeasure]
    exact hf
  have hle : volume.restrict U ≤ μ.prod volume := by
    rw [← hmeasure]
    exact Measure.restrict_le_self
  have havg :=
    (Capacity.Internal.memLp_forward_exponential_future μ p hfext hτ).mono_measure hle
  apply (memLp_congr_ae ?_).mp havg
  filter_upwards [ae_restrict_mem (hD.prod measurableSet_Ioi)] with z hz
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have huS : (z.1,u) ∈ S := ⟨mem_univ _, by
    change b < u
    exact hz.2.trans hu⟩
  rw [show Fext (z.1,u) = f (z.1,u) from indicator_of_mem huS _]

private theorem probability_averages_e_Lp_norm_tendsto_zero
    {A B X ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (l : Filter ι)
    (ν : ι → Measure B) (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    (p : Exponent) (F : ι → A × B → X) (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) (μ.prod (ν i)))
    (hglobal : ∀ᶠ i in l, ∀ s, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ M)
    (hconcentration : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set B, MeasurableSet S ∧
      Tendsto (fun i => ν i S) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ s ∉ S, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ ε) :
    Tendsto (fun i => eLpNorm (fun t => ∫ s, F i (t,s) ∂(ν i)) p.q μ) l (𝓝 0) := by
  have h := PParabolic.FunctionSpaces.Evolution.tendsto_probability_average_energy_zero
    μ l ν hprob p F M hM hF hglobal hconcentration
  have hr := (ENNReal.continuous_rpow_const (y := 1/p.val)).continuousAt.tendsto.comp h
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] at hr
  apply hr.congr'
  filter_upwards [hF, hprob] with i hi hiProb
  let _ : IsProbabilityMeasure (ν i) := hiProb
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne
    hi.integral_prod_right', p.q_toReal]

private theorem tendsto_product_time_forward_translate_sub
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [SigmaFinite μ] (p : Exponent) {f : α × ℝ → E}
    (hf : MemLp f p.q (μ.prod volume)) :
    Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) (𝓝 0) (𝓝 0) := by
  let P : ℝ → α → ℝ≥0∞ := fun s x => ∫⁻ t, ‖f (x,t+s)-f (x,t)‖ₑ ^ p.val
  let B : α → ℝ≥0∞ := fun x => (2:ℝ≥0∞)^p.val * ∫⁻ t, ‖f (x,t)‖ₑ ^ p.val
  have hshift := PParabolic.Capacity.Internal.Necessity.time_translate_sub_aestronglyMeasurable μ hf.aestronglyMeasurable
  have hPm (s : ℝ) : AEMeasurable (P s) μ :=
    ((hshift s).eNorm.pow_const _).lintegral_prod_right'
  have hBfin : ∫⁻ x, B x ∂μ ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num)),
      ← lintegral_prod _ (hf.aestronglyMeasurable.eNorm.pow_const _),
      PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p hf.aestronglyMeasurable]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num))
      (ENNReal.rpow_ne_top_of_nonneg p.pos.le hf.eLpNorm_ne_top)
  have hbound (s : ℝ) : P s ≤ᵐ[μ] B := by
    filter_upwards [PParabolic.Comparison.Internal.ae_memLp_time_fibers μ p hf] with x hx
    have hxmeas := hx.aestronglyMeasurable
    have htr := measurePreserving_add_right (μ := (volume : Measure ℝ)) s
    have hshiftx : AEStronglyMeasurable (fun t => f (x,t+s)-f (x,t)) volume :=
      (hxmeas.comp_measurePreserving htr).sub hxmeas
    have hnorm : eLpNorm (fun t => f (x,t+s)-f (x,t)) p.q volume ≤
        2 * eLpNorm (fun t => f (x,t)) p.q volume := by
      have heq : ((fun t => f (x,t)) ∘ (fun t => t+s)) - (fun t => f (x,t)) =
          (fun t => f (x,t+s)-f (x,t)) := by funext t; rfl
      rw [← heq]
      calc
        _ ≤ eLpNorm ((fun t => f (x,t)) ∘ (fun t => t+s)) p.q volume +
            eLpNorm (fun t => f (x,t)) p.q volume :=
          eLpNorm_sub_le (show 1 ≤ p.q from Fact.out)
        _ = _ := by rw [eLpNorm_comp_measurePreserving hxmeas htr, two_mul]
    change (∫⁻ t, ‖f (x,t+s)-f (x,t)‖ₑ ^ p.val) ≤
      (2:ℝ≥0∞)^p.val * ∫⁻ t, ‖f (x,t)‖ₑ ^ p.val
    rw [PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p hshiftx,
      PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p hxmeas, ← ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]
    exact ENNReal.rpow_le_rpow hnorm p.pos.le
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun s => P s x) (𝓝 0) (𝓝 0) := by
    filter_upwards [PParabolic.Comparison.Internal.ae_memLp_time_fibers μ p hf] with x hx
    have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    have ht := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hx).comp hn
    have ht' := (ENNReal.continuous_rpow_const (y := p.val)).continuousAt.tendsto.comp ht
    have he (s : ℝ) : P s x = (eLpNorm (fun t => f (x,t+s)-f (x,t)) p.q volume)^p.val := by
      have htr := measurePreserving_add_right (μ := (volume : Measure ℝ)) s
      have hxmeas := hx.aestronglyMeasurable
      exact PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
        ((hxmeas.comp_measurePreserving htr).sub hxmeas)
    simpa only [Function.comp_def, neg_zero, sub_neg_eq_add,
      ENNReal.zero_rpow_of_pos p.pos, ← he] using ht'
  have hlin := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := 𝓝 (0:ℝ))
    (F := P) (f := fun _ => 0) B (Eventually.of_forall hPm)
    (Eventually.of_forall hbound) hBfin hpoint
  have heq (s : ℝ) : (∫⁻ x, P s x ∂μ) =
      ∫⁻ z, ‖f (z.1,z.2+s)-f z‖ₑ ^ p.val ∂(μ.prod volume) := by
    symm
    exact lintegral_prod _ ((hshift s).eNorm.pow_const _)
  have henergy : Tendsto (fun s : ℝ => ∫⁻ z, ‖f (z.1,z.2+s)-f z‖ₑ ^ p.val ∂(μ.prod volume))
      (𝓝 0) (𝓝 0) := by
    simpa only [lintegral_zero, ← heq] using hlin
  have hr := (ENNReal.continuous_rpow_const (y := 1/p.val)).continuousAt.tendsto.comp henergy
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] at hr
  apply hr.congr
  intro s
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne (hshift s), p.q_toReal]

private theorem time_shift_measurable {α : Type*} [MeasurableSpace α] :
    Measurable (fun z : (α × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
  let f : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hfirst : Measurable (fun z : (α × ℝ) × ℝ => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hsecond : Measurable (fun z : (α × ℝ) × ℝ => z.1.2 + z.2) :=
    (measurable_snd.comp measurable_fst).add measurable_snd
  exact Measurable.prod (f := f) hfirst hsecond

private theorem vector_time_shift_aestronglyMeasurable
    {α : Type*} {X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (f : α × ℝ → X) (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable
      (fun z : (α × ℝ) × ℝ => f (z.1.1, z.1.2 + z.2))
      ((μ.prod volume).prod ν) := by
  let f₀ : α × ℝ → X := AEStronglyMeasurable.mk f hf
  have hEq : f =ᵐ[μ.prod volume] f₀ := hf.ae_eq_mk
  have hbad : (μ.prod volume) {z : α × ℝ | f z ≠ f₀ z} = 0 := by
    simpa [ne_eq] using (ae_iff.mp hEq)
  obtain ⟨N, hbadN, hNm, hN0⟩ := exists_measurable_superset_of_null hbad
  have hnotN : ∀ᵐ z ∂μ.prod volume, z ∉ N := by
    apply ae_iff.mpr
    simpa using hN0
  let shear : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hshearMeas : Measurable shear := PParabolic.FunctionSpaces.Evolution.time_shift_measurable
  have hpreSwap : MeasurableSet {w : ℝ × (α × ℝ) | shear (w.2, w.1) ∉ N} := by
    exact hNm.compl.preimage (hshearMeas.comp measurable_swap)
  have hnotPreSwap : ∀ᵐ w ∂ν.prod (μ.prod volume), shear (w.2, w.1) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hpreSwap).2
    filter_upwards [] with r
    have htr : MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) := by
      have h := MeasureTheory.MeasurePreserving.prod
        (MeasureTheory.MeasurePreserving.id μ)
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
      change MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) at h
      exact h
    exact htr.quasiMeasurePreserving.ae hnotN
  have hnotPre : ∀ᵐ z ∂(μ.prod volume).prod ν, shear z ∉ N := by
    have hswapBack : MeasurePreserving Prod.swap
        ((μ.prod volume).prod ν) (ν.prod (μ.prod volume)) :=
      MeasureTheory.Measure.measurePreserving_swap
        (μ := μ.prod (volume : Measure ℝ)) (ν := ν)
    simpa [Function.comp_def, Prod.swap] using
      hswapBack.quasiMeasurePreserving.ae hnotPreSwap
  have hEqShift :
      (fun z : (α × ℝ) × ℝ => f (shear z)) =ᵐ[(μ.prod volume).prod ν]
        fun z => f₀ (shear z) := by
    filter_upwards [hnotPre] with z hz
    by_contra hneq
    exact hz (hbadN hneq)
  have hf₀strong : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  have hcomp : StronglyMeasurable (fun z : (α × ℝ) × ℝ => f₀ (shear z)) :=
    hf₀strong.comp_measurable hshearMeas
  exact hcomp.aestronglyMeasurable.congr hEqShift.symm

private theorem probability_time_shear_memLp
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume)) :
    MemLp (fun w : (α × ℝ) × ℝ => f (w.1.1,w.1.2+w.2)) p.q
      ((μ.prod volume).prod ν) := by
  let g : (α × ℝ) × ℝ → X := fun w => f (w.1.1,w.1.2+w.2)
  have hm : AEStronglyMeasurable g ((μ.prod volume).prod ν) :=
    PParabolic.FunctionSpaces.Evolution.vector_time_shift_aestronglyMeasurable μ ν f hf.aestronglyMeasurable
  have henergy : (∫⁻ w, ‖g w‖ₑ ^ p.val ∂(μ.prod volume).prod ν) =
      (eLpNorm f p.q (μ.prod volume)) ^ p.val := by
    rw [lintegral_prod _ (hm.enorm.pow_const _), lintegral_lintegral_swap (hm.enorm.pow_const _)]
    have he (s : ℝ) : (∫⁻ z, ‖g (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) =
        (eLpNorm f p.q (μ.prod volume)) ^ p.val := by
      have htr := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ s
      change (∫⁻ z, ‖(f ∘ (fun z : α × ℝ => (z.1,z.2+s))) z‖ₑ ^ p.val ∂(μ.prod volume)) = _
      rw [PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
        (hf.aestronglyMeasurable.comp_measurePreserving htr),
        eLpNorm_comp_measurePreserving hf.aestronglyMeasurable htr]
    simp only [he, lintegral_const, measure_univ, mul_one]
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero p.q_lt_top.ne hm).mpr
  rw [p.q_toReal, henergy]
  exact ENNReal.rpow_lt_top_of_nonneg p.pos.le hf.eLpNorm_ne_top

private theorem forward_exponential_translate_difference_tendsto
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) [SFinite μ] (p : Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume))
    (htranslate : Tendsto (fun s : ℝ => eLpNorm
      (fun z => f (z.1,z.2+s)-f z) p.q (μ.prod volume)) (𝓝 0) (𝓝 0)) :
    Tendsto (fun τ : ℝ => eLpNorm (fun z : α × ℝ => ∫ s,
      f (z.1,z.2+s)-f z ∂(volume.withDensity (fun u => ENNReal.ofReal
        ((Ioi 0).indicator (fun v => τ⁻¹ * Real.exp (-v/τ)) u))))
      p.q (μ.prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let ν : ℝ → Measure ℝ := fun τ => volume.withDensity (fun s => ENNReal.ofReal
      ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))
  let F : ℝ → (α × ℝ) × ℝ → X := fun _ w => f (w.1.1,w.1.2+w.2)-f w.1
  let M : ℝ≥0∞ := (2 * eLpNorm f p.q (μ.prod volume)) ^ p.val
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg p.pos.le
    (ENNReal.mul_ne_top (by norm_num) hf.eLpNorm_ne_top)
  have he (τ s : ℝ) : (∫⁻ z, ‖F τ (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) =
      (eLpNorm (fun z => f (z.1,z.2+s)-f z) p.q (μ.prod volume)) ^ p.val :=
    PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
      (PParabolic.Capacity.Internal.Necessity.time_translate_sub_aestronglyMeasurable μ hf.aestronglyMeasurable s)
  have hbound (s : ℝ) : eLpNorm (fun z => f (z.1,z.2+s)-f z) p.q (μ.prod volume) ≤
      2 * eLpNorm f p.q (μ.prod volume) := by
    have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ s
    have heq : (f ∘ (fun z : α × ℝ => (z.1,z.2+s))) - f =
        (fun z => f (z.1,z.2+s)-f z) := by funext z; rfl
    rw [← heq]
    calc
      _ ≤ eLpNorm (f ∘ (fun z : α × ℝ => (z.1,z.2+s))) p.q (μ.prod volume) +
          eLpNorm f p.q (μ.prod volume) := eLpNorm_sub_le (show 1 ≤ p.q from Fact.out)
      _ = _ := by rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hp, two_mul]
  have hglobal : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ s,
      (∫⁻ z, ‖F τ (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) ≤ M := by
    apply Eventually.of_forall
    intro τ s
    rw [he τ s]
    exact ENNReal.rpow_le_rpow (hbound s) p.pos.le
  have hpow : Tendsto (fun s : ℝ => (eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) ^ p.val) (𝓝 0) (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := p.val)).continuousAt.tendsto.comp htranslate
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos p.pos] using hc
  have hconcentration : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set ℝ, MeasurableSet S ∧
      Tendsto (fun τ => ν τ S) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ s ∉ S,
        (∫⁻ z, ‖F τ (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) ≤ ε := by
    intro ε hε
    have hsmall := ENNReal.tendsto_nhds_zero.mp hpow ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hsmall
    refine ⟨(Ioo (-δ) δ)ᶜ, measurableSet_Ioo.compl,
      PParabolic.FunctionSpaces.Evolution.forward_exponential_concentrates δ hδ,?_⟩
    apply Eventually.of_forall
    intro τ s hs
    have hs' : s ∈ Ioo (-δ) δ := by simpa using hs
    have hball : s ∈ Metric.ball (0:ℝ) δ := by
      change dist s 0 < δ
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr hs'
    rw [he τ s]
    exact hd hball
  have hprob : ∀ᶠ τ in 𝓝[>] (0:ℝ), IsProbabilityMeasure (ν τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ).1
  have hFmeas : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (F τ) ((μ.prod volume).prod (ν τ)) := by
    filter_upwards [] with τ
    have hm := PParabolic.FunctionSpaces.Evolution.vector_time_shift_aestronglyMeasurable μ (ν τ) f hf.aestronglyMeasurable
    exact hm.sub hf.aestronglyMeasurable.comp_fst
  exact PParabolic.FunctionSpaces.Evolution.probability_averages_e_Lp_norm_tendsto_zero
    (μ.prod volume) (𝓝[>] (0:ℝ)) ν hprob p F M hM hFmeas hglobal hconcentration

private theorem forward_exponential_difference_equals_future_ae
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (μ : Measure α) [SFinite μ] (p : Exponent)
    {f : α × ℝ → X} (hf : MemLp f p.q (μ.prod volume))
    (τ : ℝ) (hτ : 0 < τ) :
    (fun z : α × ℝ => ∫ s, f (z.1,z.2+s)-f z ∂(volume.withDensity
      (fun u => ENNReal.ofReal ((Ioi 0).indicator (fun v => τ⁻¹ * Real.exp (-v/τ)) u)))) =ᵐ[μ.prod volume]
    fun z => PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f z - f z := by
  let k : ℝ → ℝ := (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ))
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (k s))
  let _ : IsProbabilityMeasure ν := (PParabolic.FunctionSpaces.Evolution.forward_exponential_probability_tail τ hτ).1
  have hn : ∀ s, 0 ≤ k s := by
    intro s
    by_cases hs : s ∈ Ioi (0:ℝ)
    · simpa only [k, indicator_of_mem hs] using
        mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos (-s/τ)).le
    · simp [k,hs]
  have hkm : Measurable k := by
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).measurable.indicator
        measurableSet_Ioi
  let g : (α × ℝ) × ℝ → X := fun w => f (w.1.1,w.1.2+w.2)
  have hg : MemLp g p.q ((μ.prod volume).prod ν) :=
    PParabolic.FunctionSpaces.Evolution.probability_time_shear_memLp μ ν p hf
  have hgint : Integrable (fun w => ‖g w‖ ^ p.val) ((μ.prod volume).prod ν) := by
    simpa only [p.q_toReal] using hg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hs : ∀ᵐ z ∂μ.prod volume, Integrable (fun s => f (z.1,z.2+s)) ν := by
    filter_upwards [hg.aestronglyMeasurable.prodMk_left, hgint.prod_right_ae] with z hm hi
    have hlp : MemLp (fun s => f (z.1,z.2+s)) p.q ν :=
      (integrable_norm_rpow_iff hm p.q_ne_zero p.q_lt_top.ne).mp
        (by simpa only [p.q_toReal] using hi)
    exact hlp.integrable (show 1 ≤ p.q from Fact.out)
  filter_upwards [hs] with z hz
  have he : (∫ s, f (z.1,z.2+s) ∂ν) =
      PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f z := by
    rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hkm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _)]
    exact Capacity.Internal.forward_exponential_increment_eq_future τ f z.1 z.2
  change (∫ s, f (z.1,z.2+s)-f z ∂ν) = _
  rw [integral_sub hz (integrable_const (f z)), integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, he]

private theorem source_height_future_average_tendsto_full
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (μ : Measure α) [SigmaFinite μ] (p : Exponent)
    {f : α × ℝ → X} (hf : MemLp f p.q (μ.prod volume)) :
    Tendsto (fun τ : ℝ => eLpNorm
      (fun z : α × ℝ => PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f z - f z)
      p.q (μ.prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := PParabolic.FunctionSpaces.Evolution.forward_exponential_translate_difference_tendsto μ p hf
    (PParabolic.FunctionSpaces.Evolution.tendsto_product_time_forward_translate_sub μ p hf)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact eLpNorm_congr_ae (PParabolic.FunctionSpaces.Evolution.forward_exponential_difference_equals_future_ae μ p hf τ hτ)

/--
On the exact future
cylinder the literal average belongs jointly to `L^p` at every positive scale
and converges strongly to its input as the scale decreases to zero. -/
theorem tendsto_forwardExponentialAverage_on_future
    {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Exponent) (D : Set (Space n)) (b : ℝ) (hD : MeasurableSet D)
    (f : Space n × ℝ → X)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioi b))) :
    let U := D ×ˢ Ioi b
    let A : ℝ → Space n × ℝ → X := fun τ =>
      PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f
    (∀ τ, 0 < τ → MemLp (A τ) p.q (volume.restrict U)) ∧
    Tendsto (fun τ => eLpNorm (A τ - f) p.q (volume.restrict U))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro τ hτ
    exact PParabolic.FunctionSpaces.Evolution.source_height_future_average_memLp p D b hD f hf τ hτ
  · let U := D ×ˢ Ioi b
    let S : Set (Space n × ℝ) := univ ×ˢ Ioi b
    let μ : Measure (Space n) := volume.restrict D
    let Fext : Space n × ℝ → X := S.indicator f
    have hmeasure : (μ.prod volume).restrict S = volume.restrict U := by
      rw [← Measure.prod_restrict (μ := μ) (ν := volume)
        (s := univ) (t := Ioi b)]
      simp only [Measure.restrict_univ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hfext : MemLp Fext p.q (μ.prod volume) := by
      change MemLp (S.indicator f) p.q (μ.prod volume)
      rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet, hmeasure]
      exact hf
    have hfull := PParabolic.FunctionSpaces.Evolution.source_height_future_average_tendsto_full μ p hfext
    have hle : volume.restrict U ≤ μ.prod volume := by
      rw [← hmeasure]
      exact Measure.restrict_le_self
    have hU : MeasurableSet U := hD.prod measurableSet_Ioi
    have hbound (τ : ℝ) :
        eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f - f) p.q
            (volume.restrict U) ≤
          eLpNorm (PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ Fext - Fext) p.q
            (μ.prod volume) := by
      have hEq : (fun z => PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f z - f z) =ᵐ[
          volume.restrict U]
          fun z => PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ Fext z - Fext z := by
        filter_upwards [ae_restrict_mem hU] with z hz
        have hfuture : PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f z =
            PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ Fext z := by
          change (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • f (z.1,s)) =
            ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • Fext (z.1,s)
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hsS : (z.1,s) ∈ S := ⟨mem_univ _, by
            change b < s
            exact hz.2.trans hs⟩
          rw [show Fext (z.1,s) = f (z.1,s) from indicator_of_mem hsS _]
        have hzS : z ∈ S := ⟨mem_univ _, hz.2⟩
        have hvalue : Fext z = f z := indicator_of_mem hzS _
        rw [hfuture, hvalue]
      change eLpNorm (fun z => PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f z - f z) p.q
          (volume.restrict U) ≤ _
      rw [eLpNorm_congr_ae hEq]
      exact eLpNorm_mono_measure _ hle
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hfull
    · exact Eventually.of_forall (fun _ => bot_le)
    · exact Eventually.of_forall hbound

end PParabolic.FunctionSpaces.Evolution
