/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.KernelConvolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PParabolic.Analysis.MeasureTheory.LpPowerLimits
import PParabolic.Analysis.MeasureTheory.TimeShears
import PParabolic.Analysis.MeasureTheory.ProbabilityAverages
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeConvolutionL1
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Equation.Weak.WeakMinLimit

/-! Product-Lp estimates for time convolution on space-time profiles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open ContinuousLinearMap
open MeasureTheory Set Filter Function
open scoped ENNReal Topology Convolution Pointwise

public section

namespace PParabolic.FunctionSpaces.Evolution

private theorem c3_gend_time_shift_measure_preserving {A : Type*}
    [MeasurableSpace A] (μ : Measure A) [SFinite μ] (s : ℝ) :
    MeasurePreserving (fun z : A × ℝ => (z.1, z.2 - s))
      (μ.prod volume) (μ.prod volume) := by
  convert (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume s) using 1
  rfl

private theorem c3_gend_time_shift_map_measure_preserving {A : Type*}
    [MeasurableSpace A] (μ : Measure A) [SFinite μ] (ν : Measure ℝ)
    [SFinite ν] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (A × ℝ) × ℝ => (z.1.1, z.1.2 - z.2))
      ((μ.prod volume).prod ν) (μ.prod volume) :=
  PParabolic.Analysis.measurePreserving_prod_time_sub_of_isProbabilityMeasure μ ν

private theorem c3_gend_time_translation_product {A X : Type*}
    [MeasurableSpace A] [NormedAddCommGroup X] (μ : Measure A) [SFinite μ]
    (q : ℝ≥0∞) {f : A × ℝ → X}
    (hf : MemLp f q (μ.prod volume)) (ν : Measure ℝ)
    [SFinite ν] [IsProbabilityMeasure ν] :
    AEStronglyMeasurable
      (fun z : (A × ℝ) × ℝ => f (z.1.1, z.1.2 - z.2))
      ((μ.prod volume).prod ν) := by
  exact hf.aestronglyMeasurable.comp_measurePreserving
    (PParabolic.Analysis.measurePreserving_prod_time_sub_of_isProbabilityMeasure μ ν)

private theorem c3_gend_average_bound {A B X : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {μ : Measure A} {ν : Measure B}
    [SFinite μ] [IsProbabilityMeasure ν] (q : ℝ≥0∞)
    (hq1 : 1 ≤ q) (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {F : A × B → X} (hF : AEStronglyMeasurable F (μ.prod ν))
    {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) q μ ≤ C :=
  PParabolic.Analysis.eLpNorm_integral_prod_le_of_ae_eLpNorm_le
    q hq1 hq0 hqtop hF hC

private theorem c3_gend_kernel_probability {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    IsProbabilityMeasure (volume.withDensity (fun s => ENNReal.ofReal (κ s))) :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability
    hκ hcκ hn hi

private theorem c3_gend_kernel_integral {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hn : ∀ s, 0 ≤ κ s) (g : ℝ → X) :
    (∫ s, g s ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      ∫ s, κ s • g s :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral
    hκ hn g

set_option linter.style.haveILetI false in
/-- Convolution with a nonnegative, compactly supported probability kernel
contracts the product `L^p` norm. -/
theorem eLpNorm_timeConvolution_le {A X : Type*}
    [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (p : PParabolic.Exponent)
    {e : A × ℝ → X} (he : MemLp e p.q (μ.prod volume))
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    eLpNorm (fun z => ∫ s, κ s • e (z.1, z.2 - s) ∂volume)
      p.q (μ.prod volume) ≤ eLpNorm e p.q (μ.prod volume) := by
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  letI : IsProbabilityMeasure ν := c3_gend_kernel_probability hκ hcκ hn hi
  have hprod := c3_gend_time_translation_product μ p.q he ν
  have hb := c3_gend_average_bound p.q (by exact Fact.out)
    (ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)) ENNReal.ofReal_ne_top hprod
    (C := eLpNorm e p.q (μ.prod volume)) (Eventually.of_forall fun s =>
      (eLpNorm_comp_measurePreserving he.aestronglyMeasurable
        (c3_gend_time_shift_measure_preserving μ s)).le)
  change eLpNorm (fun z => ∫ s, e (z.1, z.2 - s) ∂ν)
      p.q (μ.prod volume) ≤ _ at hb
  simpa only [ν, c3_gend_kernel_integral hκ hn] using hb
set_option linter.style.haveILetI false in
/-- For a compactly supported probability kernel, the convolution error is
bounded by any common bound on the translation errors where the kernel is
nonzero. -/
theorem eLpNorm_timeConvolution_sub_le_of_translate_sub_le {A X : Type*}
    [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    (μ : Measure A) [SFinite μ] (p : PParabolic.Exponent)
    {e : A × ℝ → X} (he : MemLp e p.q (μ.prod volume))
    (heI : Integrable e (μ.prod volume)) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1)
    {C : ℝ≥0∞}
    (hC : ∀ s, κ s ≠ 0 → eLpNorm
      (fun z => e (z.1, z.2 - s) - e z) p.q (μ.prod volume) ≤ C) :
    eLpNorm (fun z => (∫ s, κ s • e (z.1, z.2 - s) ∂volume) - e z)
      p.q (μ.prod volume) ≤ C := by
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  letI : IsProbabilityMeasure ν := c3_gend_kernel_probability hκ hcκ hn hi
  have hF := c3_gend_time_translation_product μ p.q he ν
  have hFs : AEStronglyMeasurable
      (fun w : (A × ℝ) × ℝ => e (w.1.1, w.1.2 - w.2) - e w.1)
      ((μ.prod volume).prod ν) := hF.sub he.aestronglyMeasurable.comp_fst
  have hE1 : MemLp e 1 (μ.prod volume) := memLp_one_iff_integrable.mpr heI
  have hFI : Integrable
      (fun w : (A × ℝ) × ℝ => e (w.1.1, w.1.2 - w.2))
      ((μ.prod volume).prod ν) := by
    apply memLp_one_iff_integrable.mp
    exact hE1.comp_measurePreserving
      (c3_gend_time_shift_map_measure_preserving μ ν)
  have hsections := hFI.prod_right_ae
  have hboundAE : ∀ᵐ s ∂ν, eLpNorm
      (fun z => e (z.1, z.2 - s) - e z) p.q (μ.prod volume) ≤ C := by
    apply (ae_withDensity_iff hκ.measurable.ennreal_ofReal).2
    exact Eventually.of_forall fun s hs => hC s (by
      intro hzero
      apply hs
      simp [hzero])
  have hb := c3_gend_average_bound p.q (by exact Fact.out)
    (ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)) ENNReal.ofReal_ne_top hFs
    (C := C) hboundAE
  have hEq : (fun z => ∫ s,
      (e (z.1, z.2 - s) - e z) ∂ν) =ᵐ[μ.prod volume]
      fun z => (∫ s, e (z.1, z.2 - s) ∂ν) - e z := by
    filter_upwards [hsections] with z hz
    rw [integral_sub hz (integrable_const _)]
    rw [integral_const]
    simp
  have hconv (z : A × ℝ) :
      (∫ s, e (z.1, z.2 - s) ∂ν) =
        ∫ s, κ s • e (z.1, z.2 - s) ∂volume := by
    simpa only [ν] using c3_gend_kernel_integral hκ hn
      (fun s => e (z.1, z.2 - s))
  have htarget : (fun z => ∫ s,
      (e (z.1, z.2 - s) - e z) ∂ν) =ᵐ[μ.prod volume]
      fun z => (∫ s, κ s • e (z.1, z.2 - s) ∂volume) - e z := by
    filter_upwards [hEq] with z hz
    rw [hz, hconv]
  have hnorm : eLpNorm
      (fun z => (∫ s, κ s • e (z.1, z.2 - s) ∂volume) - e z)
      p.q (μ.prod volume) = eLpNorm
        (fun z => ∫ s,
          (e (z.1, z.2 - s) - e z) ∂ν) p.q (μ.prod volume) :=
    eLpNorm_congr_ae htarget.symm
  rw [hnorm]
  exact hb
/-- Time translations are strongly continuous in the restricted product
`L^p` seminorm. -/
theorem tendsto_eLpNorm_time_translate_sub {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {e : PParabolic.Space n × ℝ → X}
    (he : MemLp e p.q ((volume.restrict D).prod volume)) :
    Tendsto (fun s : ℝ => eLpNorm
      (fun z => e (z.1, z.2 - s) - e z) p.q
      ((volume.restrict D).prod volume)) (𝓝 0) (𝓝 0) := by
  have hq : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let f : Lp X p.q (μ.prod volume) := he.toLp e
  let g₀ : C(ℝ × (PParabolic.Space n × ℝ), PParabolic.Space n × ℝ) :=
    ⟨fun x => (x.2.1, x.2.2 - x.1), by fun_prop⟩
  let g : C(ℝ, C(PParabolic.Space n × ℝ, PParabolic.Space n × ℝ)) := g₀.curry
  have hshift (s : ℝ) : MeasurePreserving (g s)
      (μ.prod volume) (μ.prod volume) := by
    convert c3_gend_time_shift_measure_preserving μ s using 1
    funext z
    change g₀ (s, z) = (z.1, z.2 - s)
    rfl
  have hLp := (continuous_const : Continuous (fun _ : ℝ => f)).compMeasurePreservingLp
    g.continuous hshift hq
  have hzero : Lp.compMeasurePreserving (g 0)
      (hshift 0) f = f := by
    apply Lp.ext
    apply (Lp.coeFn_compMeasurePreserving (f := (g 0 : PParabolic.Space n × ℝ →
      PParabolic.Space n × ℝ)) f (hshift 0)).trans
    exact Eventually.of_forall fun z => by
      change f (z.1, z.2 - 0) = f z
      simp
  have hlim := hLp.tendsto 0
  rw [hzero] at hlim
  have he' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun s => Lp.compMeasurePreserving (g s) (hshift s) f) f).mp hlim
  have hnorm (s : ℝ) : eLpNorm
      ((Lp.compMeasurePreserving (g s)
        (hshift s) f :
          PParabolic.Space n × ℝ → X) - (f : PParabolic.Space n × ℝ → X))
      p.q (μ.prod volume) = eLpNorm
        (fun z => e (z.1, z.2 - s) - e z) p.q (μ.prod volume) := by
    apply eLpNorm_congr_ae
    have hfs := (hshift s).quasiMeasurePreserving.ae
      (he.coeFn_toLp)
    filter_upwards [Lp.coeFn_compMeasurePreserving f
      (hshift s), he.coeFn_toLp, hfs]
      with z hcomp hf hshift
    exact congrArg₂ (fun x y : X => x - y) (hcomp.trans hshift) hf
  simpa only [hnorm] using he'
/-- Convolution by shrinking nonnegative unit-mass kernels converges to the
original profile in product `L^p`. -/
theorem tendsto_eLpNorm_timeConvolution_sub_of_support_shrinks {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {ι : Type*} {l : Filter ι} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {e : PParabolic.Space n × ℝ → X}
    (he : MemLp e p.q ((volume.restrict D).prod volume))
    (heI : Integrable e ((volume.restrict D).prod volume))
    {κ : ι → ℝ → ℝ} {r : ι → ℝ}
    (hκ : ∀ i, Continuous (κ i)) (hcκ : ∀ i, HasCompactSupport (κ i))
    (hn : ∀ i s, 0 ≤ κ i s) (hi : ∀ i, ∫ s, κ i s = 1)
    (hr : Tendsto r l (𝓝 0))
    (hkr : ∀ i s, κ i s ≠ 0 → |s| ≤ r i) :
    Tendsto (fun i => eLpNorm
      (fun z => (∫ s, κ i s • e (z.1, z.2 - s) ∂volume) - e z)
      p.q ((volume.restrict D).prod volume)) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have ht := (tendsto_eLpNorm_time_translate_sub p he).eventually
    (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 ht
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with i hri
  apply eLpNorm_timeConvolution_sub_le_of_translate_sub_le (volume.restrict D) p he heI
    (hκ i) (hcκ i) (hn i) (hi i)
  intro s hs
  exact (hd (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (hkr i s hs).trans_lt hri)).le
set_option linter.style.haveILetI false in
/-- Signed time convolution is bounded in product `L^p` by the kernel's
absolute integral. -/
theorem eLpNorm_signed_timeConvolution_le {n : ℕ}
    (D : Set (PParabolic.Space n)) (q : ℝ≥0∞)
    (hq1 : 1 ≤ q) (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {e : PParabolic.Space n × ℝ → ℝ}
    (he : MemLp e q ((volume.restrict D).prod volume))
    (l : ℝ → ℝ) (hl : Continuous l) (hlc : HasCompactSupport l) :
    eLpNorm (fun z => ∫ s, l s • e (z.1, z.2 - s) ∂volume)
      q ((volume.restrict D).prod volume) ≤
    ENNReal.ofReal (∫ s, |l s|) * eLpNorm e q ((volume.restrict D).prod volume) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let A : ℝ := ∫ s, |l s|
  have hA : 0 ≤ A := integral_nonneg fun s => abs_nonneg (l s)
  by_cases hA0 : A = 0
  · have hlzero : ∀ s, l s = 0 := by
      intro s
      by_contra hs
      have hpos : 0 < ∫ t : ℝ, |l t| :=
        hl.abs.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (μ := (volume : Measure ℝ)) hlc.abs (fun t => abs_nonneg (l t))
        (by simpa using abs_ne_zero.mpr hs)
      have : 0 < A := by simpa [A] using hpos
      exact (ne_of_lt this) hA0.symm
    simp [hlzero]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let κ : ℝ → ℝ := fun s => A⁻¹ * |l s|
    have hκc : Continuous κ := continuous_const.mul hl.abs
    have hκs : HasCompactSupport κ := by
      change HasCompactSupport ((fun _ : ℝ => A⁻¹) * |l|)
      exact hlc.abs.smul_left (f := fun _ : ℝ => A⁻¹)
    have hκn (s : ℝ) : 0 ≤ κ s := mul_nonneg (inv_nonneg.mpr hA) (abs_nonneg _)
    have hκi : ∫ s, κ s = 1 := by
      change (∫ s, A⁻¹ * |l s|) = 1
      rw [integral_const_mul]
      change A⁻¹ * A = 1
      exact inv_mul_cancel₀ hApos.ne'
    let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (κ s))
    let σ : ℝ → ℝ := fun s => if l s < 0 then -1 else 1
    have hσc (s : ℝ) : |l s| * σ s = l s := by
      by_cases hs : l s < 0
      · simp [σ, hs, abs_of_neg hs]
      · have hsn : 0 ≤ l s := le_of_not_gt hs
        simp [σ, hs, abs_of_nonneg hsn]
    have hσm : Measurable σ := by
      exact measurable_const.ite
        (measurableSet_lt hl.measurable measurable_const) measurable_const
    letI : IsProbabilityMeasure ν := c3_gend_kernel_probability hκc hκs hκn hκi
    have hshift := c3_gend_time_translation_product μ q he ν
    have hscale : AEStronglyMeasurable
        (fun w : (PParabolic.Space n × ℝ) × ℝ => A * σ w.2)
        ((μ.prod volume).prod ν) :=
      ((hσm.comp measurable_snd).aestronglyMeasurable).const_mul A
    have hcross : AEStronglyMeasurable
        (fun w : (PParabolic.Space n × ℝ) × ℝ =>
          (A * σ w.2) • e (w.1.1, w.1.2 - w.2))
        ((μ.prod volume).prod ν) := hscale.smul hshift
    have hbound (s : ℝ) : eLpNorm
        (fun z => (A * σ s) • e (z.1, z.2 - s)) q (μ.prod volume) ≤
        ENNReal.ofReal A * eLpNorm e q (μ.prod volume) := by
      have hσnorm : ‖A * σ s‖ₑ = ENNReal.ofReal A := by
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos hApos]
        by_cases hs : l s < 0 <;> simp [σ, hs]
      have hshiftNorm : eLpNorm (fun z => e (z.1, z.2 - s)) q
          (μ.prod volume) = eLpNorm e q (μ.prod volume) := by
        calc
          _ = eLpNorm (e ∘ (fun z : PParabolic.Space n × ℝ =>
                (z.1, z.2 - s))) q (μ.prod volume) := by
            rfl
          _ = eLpNorm e q (μ.prod volume) :=
            eLpNorm_comp_measurePreserving he.aestronglyMeasurable
              (c3_gend_time_shift_measure_preserving μ s)
      calc
        _ ≤ ‖A * σ s‖ₑ * eLpNorm
            (fun z => e (z.1, z.2 - s)) q (μ.prod volume) :=
          eLpNorm_const_smul_le
        _ = ENNReal.ofReal A * eLpNorm e q (μ.prod volume) := by
          rw [hσnorm, hshiftNorm]
    have hb := c3_gend_average_bound q hq1 hq0 hqtop hcross
      (C := ENNReal.ofReal A * eLpNorm e q (μ.prod volume))
      (Eventually.of_forall hbound)
    have hconv (z : PParabolic.Space n × ℝ) :
        (∫ s, (A * σ s) • e (z.1, z.2 - s) ∂ν) =
          ∫ s, l s • e (z.1, z.2 - s) ∂volume := by
      rw [show ν = volume.withDensity
        (fun s => ENNReal.ofReal (κ s)) from rfl,
        c3_gend_kernel_integral hκc hκn]
      apply integral_congr_ae
      filter_upwards [] with s
      change (κ s) • ((A * σ s) • e (z.1, z.2 - s)) =
        l s • e (z.1, z.2 - s)
      rw [smul_smul]
      have hc : κ s * (A * σ s) = l s := by
        dsimp [κ]
        field_simp [hApos.ne']
        nlinarith [hσc s]
      rw [hc]
    have hnorm : eLpNorm
        (fun z => ∫ s, l s • e (z.1, z.2 - s) ∂volume)
        q (μ.prod volume) = eLpNorm
          (fun z => ∫ s, (A * σ s) • e (z.1, z.2 - s) ∂ν)
          q (μ.prod volume) := by
      apply eLpNorm_congr_ae
      exact Filter.Eventually.of_forall fun z => (hconv z).symm
    rw [hnorm]
    simpa [A] using hb
set_option linter.style.haveILetI false in
theorem ae_timeConvolution_sub {A X : Type*}
    [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (μ : Measure A) [SFinite μ]
    {f g : A × ℝ → X} (hf : Integrable f (μ.prod volume))
    (hg : Integrable g (μ.prod volume)) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    (fun z => ∫ s, κ s • (f (z.1,z.2-s) - g (z.1,z.2-s)) ∂volume) =ᵐ[μ.prod volume]
      fun z => (∫ s, κ s • f (z.1,z.2-s) ∂volume) -
        (∫ s, κ s • g (z.1,z.2-s) ∂volume) := by
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  letI : IsProbabilityMeasure ν := c3_gend_kernel_probability hκ hcκ hn hi
  have hF : Integrable (fun w : (A × ℝ) × ℝ => f (w.1.1,w.1.2-w.2))
      ((μ.prod volume).prod ν) := by
    apply memLp_one_iff_integrable.mp
    exact (memLp_one_iff_integrable.mpr hf).comp_measurePreserving
      (c3_gend_time_shift_map_measure_preserving μ ν)
  have hG : Integrable (fun w : (A × ℝ) × ℝ => g (w.1.1,w.1.2-w.2))
      ((μ.prod volume).prod ν) := by
    apply memLp_one_iff_integrable.mp
    exact (memLp_one_iff_integrable.mpr hg).comp_measurePreserving
      (c3_gend_time_shift_map_measure_preserving μ ν)
  have hFs := hF.prod_right_ae
  have hGs := hG.prod_right_ae
  have hconvF (z : A × ℝ) : (∫ s, f (z.1,z.2-s) ∂ν) =
      ∫ s, κ s • f (z.1,z.2-s) ∂volume := by
    simpa only [ν] using c3_gend_kernel_integral hκ hn
      (fun s => f (z.1,z.2-s))
  have hconvG (z : A × ℝ) : (∫ s, g (z.1,z.2-s) ∂ν) =
      ∫ s, κ s • g (z.1,z.2-s) ∂volume := by
    simpa only [ν] using c3_gend_kernel_integral hκ hn
      (fun s => g (z.1,z.2-s))
  filter_upwards [hFs,hGs] with z hfz hgz
  have hsub := integral_sub hfz hgz
  calc
    (∫ s, κ s • (f (z.1,z.2-s)-g (z.1,z.2-s)) ∂volume) =
        ∫ s, (f (z.1,z.2-s)-g (z.1,z.2-s)) ∂ν := by
          symm
          exact c3_gend_kernel_integral hκ hn _
    _ = (∫ s, f (z.1,z.2-s) ∂ν) -
        (∫ s, g (z.1,z.2-s) ∂ν) := hsub
    _ = (∫ s, κ s • f (z.1,z.2-s) ∂volume) -
        (∫ s, κ s • g (z.1,z.2-s) ∂volume) := by rw [hconvF,hconvG]
set_option linter.style.haveILetI false in
theorem aestronglyMeasurable_timeConvolution {A X : Type*}
    [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (q : ℝ≥0∞)
    {e : A × ℝ → X} (he : MemLp e q (μ.prod volume))
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    AEStronglyMeasurable
      (fun z => ∫ s, κ s • e (z.1,z.2-s) ∂volume) (μ.prod volume) := by
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  letI : IsProbabilityMeasure ν := c3_gend_kernel_probability hκ hcκ hn hi
  have hshift := c3_gend_time_translation_product μ q he ν
  have hmeas := hshift.integral_prod_right'
  apply hmeas.congr
  filter_upwards [] with z
  simpa only [ν] using c3_gend_kernel_integral hκ hn
    (fun s => e (z.1,z.2-s))

/-- Convolution by a nonnegative unit-mass kernel is nonexpansive on product
Lp. -/
theorem eLpNorm_timeConvolution_sub_le {α X : Type*}
    [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (μ : Measure α) [SFinite μ] (p : Exponent)
    {f g : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume)) (hg : MemLp g p.q (μ.prod volume))
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hn : ∀ t, 0 ≤ k t) (hi : ∫ t, k t = 1) :
    eLpNorm (fun z : α × ℝ =>
      (∫ s : ℝ, k s • f (z.1,z.2-s)) - (∫ s : ℝ, k s • g (z.1,z.2-s)))
        p.q (μ.prod volume) ≤ eLpNorm (f-g) p.q (μ.prod volume) := by
  have hsplit : ∀ᵐ x ∂μ, ∀ t : ℝ,
      (∫ s : ℝ, k s • (f (x,t-s)-g (x,t-s))) =
        (∫ s : ℝ, k s • f (x,t-s))-(∫ s : ℝ, k s • g (x,t-s)) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hf,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hg]
      with x hfx hgx
    intro t
    have hIf : Integrable (fun s : ℝ => k s • f (x,t-s)) volume :=
      hkc.convolutionExists_left (lsmul ℝ ℝ) hk (hfx.locallyIntegrable Fact.out) t
    have hIg : Integrable (fun s : ℝ => k s • g (x,t-s)) volume :=
      hkc.convolutionExists_left (lsmul ℝ ℝ) hk (hgx.locallyIntegrable Fact.out) t
    simp_rw [smul_sub]
    exact integral_sub hIf hIg
  have hsplit' :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hsplit
  have hae : (fun z : α × ℝ => ∫ s : ℝ, k s • (f (z.1,z.2-s)-g (z.1,z.2-s))) =ᵐ[μ.prod volume]
      (fun z => (∫ s : ℝ, k s • f (z.1,z.2-s))-(∫ s : ℝ, k s • g (z.1,z.2-s))) := by
    filter_upwards [hsplit'] with z hz
    exact hz z.2
  have hconv := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
    μ p (hf.sub hg) hk hkc hn hi
  exact (eLpNorm_congr_ae hae).symm.trans_le hconv.2

/--
Two convolutions by a
probability time kernel, separated by a time multiplier of norm at most one,
preserve product `L^p` membership and contract its seminorm. This is the flux
contraction stage of the finite-window estimate. -/
theorem memLp_double_timeConvolution_smul_and_eLpNorm_le
    {n : ℕ} (D : Set (Space n)) (p : Exponent) (κ : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ s, 0 ≤ κ s) (hκmass : ∫ s, κ s = 1)
    (F : Space n × ℝ → HilbertVec n)
    (hF : MemLp F p.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχbound : ∀ t, ‖χ t‖ ≤ 1) :
    MemLp (fun z => timeKernelConvolutionVector κ
      (fun y => χ y.2 • timeKernelConvolutionVector κ F y) z)
      p.q ((volume.restrict D).prod (volume : Measure ℝ)) ∧
    eLpNorm (fun z => timeKernelConvolutionVector κ
      (fun y => χ y.2 • timeKernelConvolutionVector κ F y) z)
      p.q ((volume.restrict D).prod (volume : Measure ℝ)) ≤
      eLpNorm F p.q ((volume.restrict D).prod (volume : Measure ℝ)) := by
  let μ : Measure (Space n) := volume.restrict D
  let F₁ := timeKernelConvolutionVector κ F
  let F₂ : Space n × ℝ → HilbertVec n := fun z => χ z.2 • F₁ z
  have hF₁ := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
    μ p hF hκc hκs hκnonneg hκmass
  have hF₁norm := eLpNorm_timeConvolution_le μ p hF hκc hκs hκnonneg hκmass
  have hχmeas : AEStronglyMeasurable (fun z : Space n × ℝ => χ z.2)
      (μ.prod volume) := (hχ.comp measurable_snd).aestronglyMeasurable
  have hχbound' : ∀ᵐ z ∂(μ.prod volume), ‖χ z.2‖ ≤ 1 :=
    ae_of_all _ (fun z => hχbound z.2)
  have hF₂ : MemLp F₂ p.q (μ.prod volume) := by
    apply hF₁.1.of_le_mul (c := 1) (hχmeas.smul hF₁.1.aestronglyMeasurable)
    filter_upwards [hχbound'] with z hz
    change ‖χ z.2 • F₁ z‖ ≤ 1 * ‖F₁ z‖
    rw [norm_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hF₂norm : eLpNorm F₂ p.q (μ.prod volume) ≤
      eLpNorm F₁ p.q (μ.prod volume) := by
    have hpoint : ∀ᵐ z ∂(μ.prod volume),
        ‖F₂ z‖ ≤ 1 * ‖F₁ z‖ := by
      filter_upwards with z
      change ‖χ z.2 • F₁ z‖ ≤ 1 * ‖F₁ z‖
      rw [norm_smul]
      calc
        ‖χ z.2‖ * ‖F₁ z‖ ≤ 1 * ‖F₁ z‖ :=
          mul_le_mul_of_nonneg_right (hχbound z.2) (norm_nonneg _)
        _ = 1 * ‖F₁ z‖ := rfl
    simpa only [ENNReal.ofReal_one, one_mul] using
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF₂.aestronglyMeasurable hpoint p.q)
  have hF₃ := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
    μ p hF₂ hκc hκs hκnonneg hκmass
  have hF₃norm := eLpNorm_timeConvolution_le μ p hF₂ hκc hκs hκnonneg hκmass
  refine ⟨hF₃.1, ?_⟩
  exact hF₃norm.trans (hF₂norm.trans hF₁norm)

/-- Time convolution commutes with zero extension in the spatial variable. -/
theorem timeKernelConvolution_indicator_space {n : ℕ}
    (D : Set (PParabolic.Space n)) (k : ℝ → ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) :
    timeKernelConvolution k ((D ×ˢ (Set.univ : Set ℝ)).indicator f) =
      (D ×ˢ (Set.univ : Set ℝ)).indicator (timeKernelConvolution k f) := by
  classical
  funext z
  by_cases hz : z.1 ∈ D
  · simp [timeKernelConvolution, hz]
  · simp [timeKernelConvolution, hz]

private theorem restrictedSignedConvolution {n : ℕ}
    {D : Set (Space n)} (hD : IsOpen D) {f : Space n × ℝ → ℝ}
    (hf : Integrable f ((volume.restrict D).prod (volume : Measure ℝ)))
    {k : ℝ → ℝ} (hk : Integrable k volume) :
    Integrable (timeKernelConvolution k f)
        ((volume.restrict D).prod (volume : Measure ℝ)) ∧
      eLpNorm (timeKernelConvolution k f) 1 ((volume.restrict D).prod (volume : Measure ℝ)) ≤
        eLpNorm k 1 volume * eLpNorm f 1 ((volume.restrict D).prod (volume : Measure ℝ)) := by
  let Q := D ×ˢ (univ : Set ℝ)
  have hQ : MeasurableSet Q := hD.measurableSet.prod MeasurableSet.univ
  have hmeasure : (volume.restrict D).prod (volume : Measure ℝ) = volume.restrict Q := by
    rw [show Q = D ×ˢ (univ : Set ℝ) by rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ]
  rw [hmeasure] at hf ⊢
  have hExt : Integrable (Q.indicator f) volume := (integrable_indicator_iff hQ).2 hf
  obtain ⟨hConv, hBound⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution
      hExt hk
  change Integrable (timeKernelConvolution k (Q.indicator f)) volume at hConv
  refine ⟨(integrable_indicator_iff hQ).1 ?_, ?_⟩
  · rw [← timeKernelConvolution_indicator_space]
    exact hConv
  · rw [← eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet, ← timeKernelConvolution_indicator_space,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet]
    rw [eLpNorm_one_eq_lintegral_eNorm hConv.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hConv,
      eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hk,
      eLpNorm_one_eq_lintegral_eNorm hExt.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hExt,
      ← ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hBound

theorem ae_signed_timeConvolution_sub {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [SFinite μ] {f g : α × ℝ → ℝ}
    (hf : Integrable f (μ.prod volume)) (hg : Integrable g (μ.prod volume))
    {k : ℝ → ℝ} (hk : Integrable k volume) :
    (fun z : α × ℝ => ∫ s : ℝ, k s * (f - g) (z.1, z.2 - s)) =ᵐ[μ.prod volume]
      (fun z : α × ℝ => (∫ s : ℝ, k s * f (z.1, z.2 - s)) -
        ∫ s : ℝ, k s * g (z.1, z.2 - s)) := by
  have hfShear := _root_.PParabolic.Analysis.Integrable.comp_time_sub_mul μ hf hk
  have hgShear := _root_.PParabolic.Analysis.Integrable.comp_time_sub_mul μ hg hk
  filter_upwards [hfShear.prod_right_ae, hgShear.prod_right_ae] with z hfz hgz
  calc
    _ = ∫ s : ℝ, (k s * f (z.1, z.2 - s) - k s * g (z.1, z.2 - s)) := by
      apply integral_congr_ae
      filter_upwards with s
      simp only [Pi.sub_apply]
      ring
    _ = _ := integral_sub hfz hgz

/-- Convolution of a bounded integrable profile on the restricted product
with a compactly supported continuous signed time kernel belongs to `L²`. -/
theorem memLp_two_signed_timeKernelConvolution_of_bounded {n : ℕ}
    {D : Set (Space n)} (hD : IsOpen D) {a : ℝ} (ha : 0 ≤ a)
    {f : Space n × ℝ → ℝ}
    (hf : Integrable f ((volume.restrict D).prod (volume : Measure ℝ)))
    (hfb : ∀ᵐ z ∂((volume.restrict D).prod (volume : Measure ℝ)), |f z| ≤ a)
    {k : ℝ → ℝ} (hk : Continuous k) (hks : HasCompactSupport k) :
    MemLp (timeKernelConvolution k f) 2
      ((volume.restrict D).prod (volume : Measure ℝ)) := by
  let μ := volume.restrict D
  let Q := μ.prod (volume : Measure ℝ)
  have hkI : Integrable k volume := hk.integrable_of_hasCompactSupport hks
  have hconvI : Integrable (timeKernelConvolution k f) Q :=
    (restrictedSignedConvolution hD hf hkI).1
  have hfb' : ∀ᵐ z ∂Q, ‖f z‖ ≤ a := by
    filter_upwards [hfb] with z hz
    simpa only [Real.norm_eq_abs] using hz
  have hconvBound :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound
      μ hf.aestronglyMeasurable (A := a) hfb' hk hks
  let B : ℝ := a * ∫ s : ℝ, ‖k s‖
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg ha (integral_nonneg fun s => norm_nonneg (k s))
  have hsqMeas : AEStronglyMeasurable
      (fun z => (timeKernelConvolution k f z) ^ 2) Q := by
    have hm : AEStronglyMeasurable
        (fun z => ‖timeKernelConvolution k f z‖ ^ (2 : ℕ)) Q :=
      (hconvBound.1.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    convert hm using 1
    ext z
    simp [Real.norm_eq_abs, sq_abs]
  have hsq : Integrable (fun z => (timeKernelConvolution k f z) ^ 2) Q := by
    apply (hconvI.norm.const_mul B).mono' hsqMeas
    filter_upwards [hconvBound.2.1] with z hz
    have hz' : ‖timeKernelConvolution k f z‖ ≤ B := by
      simpa [B, timeKernelConvolution] using hz
    calc
      ‖(timeKernelConvolution k f z) ^ 2‖ =
          ‖timeKernelConvolution k f z‖ * ‖timeKernelConvolution k f z‖ := by
        simp [pow_two]
      _ ≤ B * ‖timeKernelConvolution k f z‖ :=
        mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq hconvBound.1).2 hsq

/-- A fixed signed kernel sends uniformly bounded, L1-convergent raw families
to L2-convergent convolutions, with actual L2 membership on the fixed spatial
domain. -/
theorem tendsto_eLpNorm_two_signed_timeConvolution_sub_of_bounded {n : ℕ}
    (D : Set (Space n)) (hD : IsOpen D) (a : ℝ) (ha : 0 ≤ a)
    (f : Space n × ℝ → ℝ) (r : ℕ → Space n × ℝ → ℝ)
    (hf : Integrable f ((volume.restrict D).prod (volume : Measure ℝ)))
    (hr : ∀ j, Integrable (r j) ((volume.restrict D).prod (volume : Measure ℝ)))
    (hfb : ∀ᵐ z ∂((volume.restrict D).prod (volume : Measure ℝ)), |f z| ≤ a)
    (hrb : ∀ j, ∀ᵐ z ∂((volume.restrict D).prod (volume : Measure ℝ)), |r j z| ≤ a)
    (hL1 : Tendsto (fun j => eLpNorm (r j - f) 1
      ((volume.restrict D).prod (volume : Measure ℝ))) atTop (𝓝 0)) :
    ∀ k : ℝ → ℝ, Continuous k → HasCompactSupport k →
      MemLp (fun z : Space n × ℝ => ∫ s : ℝ, k s * f (z.1, z.2 - s)) 2
          ((volume.restrict D).prod (volume : Measure ℝ)) ∧
      (∀ j, MemLp (fun z : Space n × ℝ => ∫ s : ℝ, k s * r j (z.1, z.2 - s)) 2
          ((volume.restrict D).prod (volume : Measure ℝ))) ∧
      Tendsto (fun j => eLpNorm
        ((fun z : Space n × ℝ => ∫ s : ℝ, k s * r j (z.1, z.2 - s)) -
          (fun z : Space n × ℝ => ∫ s : ℝ, k s * f (z.1, z.2 - s))) 2
          ((volume.restrict D).prod (volume : Measure ℝ)))
        atTop (𝓝 0) := by
  intro k hk hks
  change MemLp (timeKernelConvolution k f) 2
      ((volume.restrict D).prod (volume : Measure ℝ)) ∧
    (∀ j, MemLp (timeKernelConvolution k (r j)) 2
      ((volume.restrict D).prod (volume : Measure ℝ))) ∧
    Tendsto (fun j => eLpNorm
      (timeKernelConvolution k (r j) - timeKernelConvolution k f) 2
        ((volume.restrict D).prod (volume : Measure ℝ))) atTop (𝓝 0)
  refine ⟨memLp_two_signed_timeKernelConvolution_of_bounded hD ha hf hfb hk hks, ?_, ?_⟩
  · intro j
    exact memLp_two_signed_timeKernelConvolution_of_bounded hD ha (hr j) (hrb j) hk hks
  · have hkI : Integrable k volume := hk.integrable_of_hasCompactSupport hks
    have hkNorm : eLpNorm k 1 volume = ENNReal.ofReal (∫ s : ℝ, ‖k s‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hkI.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hkI]
    have hrawBound (j : ℕ) :
        ∀ᵐ z ∂((volume.restrict D).prod (volume : Measure ℝ)),
          ‖(r j - f) z‖ ≤ 2 * a := by
      filter_upwards [hrb j, hfb] with z hrz hfz
      calc
        ‖(r j - f) z‖ ≤ ‖r j z‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ a + a := add_le_add (by simpa only [Real.norm_eq_abs] using hrz)
          (by simpa only [Real.norm_eq_abs] using hfz)
        _ = 2 * a := by ring
    have hconvBound (j : ℕ) :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound
        (volume.restrict D) ((hr j).sub hf).aestronglyMeasurable
        (A := 2 * a) (hrawBound j) hk hks
    have hsqBound (j : ℕ) :
        eLpNorm (timeKernelConvolution k (r j - f)) 2
            ((volume.restrict D).prod (volume : Measure ℝ)) ^ 2 ≤
          ENNReal.ofReal (2 * a) * (eLpNorm k 1 volume) ^ 2 *
            eLpNorm (r j - f) 1
              ((volume.restrict D).prod (volume : Measure ℝ)) := by
      let B : ℝ := 2 * a * ∫ s : ℝ, ‖k s‖
      have hB : 0 ≤ B := by
        dsimp [B]
        positivity
      have hconvL1 :
          eLpNorm (timeKernelConvolution k (r j - f)) 1
              ((volume.restrict D).prod (volume : Measure ℝ)) ≤
            eLpNorm k 1 volume * eLpNorm (r j - f) 1
              ((volume.restrict D).prod (volume : Measure ℝ)) :=
        (restrictedSignedConvolution hD ((hr j).sub hf) hkI).2
      have htwo := eLpNorm_two_sq_le_of_ae_bound hB (by
        filter_upwards [hconvBound j |>.2.1] with z hz
        simpa only [B] using hz)
      calc
        _ ≤ ENNReal.ofReal B * eLpNorm (timeKernelConvolution k (r j - f)) 1
              ((volume.restrict D).prod (volume : Measure ℝ)) := htwo
        _ ≤ ENNReal.ofReal B *
              (eLpNorm k 1 volume * eLpNorm (r j - f) 1
                ((volume.restrict D).prod (volume : Measure ℝ))) :=
            (by simpa only [mul_comm] using
              mul_le_mul_left hconvL1 (ENNReal.ofReal B))
        _ = _ := by
          dsimp [B]
          rw [hkNorm]
          simp only [Real.norm_eq_abs]
          rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) ha)]
          ring
    have hC : ∀ j : ℕ,
        eLpNorm (timeKernelConvolution k (r j - f)) 2
            ((volume.restrict D).prod (volume : Measure ℝ)) ^ 2 ≤
          (ENNReal.ofReal (2 * a) * (eLpNorm k 1 volume) ^ 2) *
            eLpNorm (r j - f) 1
              ((volume.restrict D).prod (volume : Measure ℝ)) := by
      intro j
      simpa only [mul_assoc] using hsqBound j
    have hConvSub (j : ℕ) :=
      ae_signed_timeConvolution_sub (volume.restrict D) (hr j) hf hkI
    have hkNormFinite : eLpNorm k 1 volume < ∞ :=
      (memLp_one_iff_integrable.mpr hkI).eLpNorm_lt_top
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * a) * (eLpNorm k 1 volume) ^ 2
    have hCneTop : C ≠ ∞ := by
      dsimp [C]
      finiteness
    have hfac : Tendsto (fun j : ℕ =>
        C *
          eLpNorm (r j - f) 1 ((volume.restrict D).prod (volume : Measure ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hL1 (Or.inr hCneTop)
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    have hsmall :=
      (ENNReal.tendsto_nhds_zero.1 hfac) (ε ^ 2) (ENNReal.pow_pos hε 2)
    filter_upwards [hsmall] with j hj
    have herr : eLpNorm (timeKernelConvolution k (r j - f)) 2
        ((volume.restrict D).prod (volume : Measure ℝ)) ≤ ε :=
      (ENNReal.pow_le_pow_left_iff (by norm_num : 2 ≠ 0)).mp
        ((hC j).trans hj)
    calc
      _ = eLpNorm (timeKernelConvolution k (r j - f)) 2
            ((volume.restrict D).prod (volume : Measure ℝ)) :=
          eLpNorm_congr_ae (hConvSub j).symm
      _ ≤ ε := herr

end PParabolic.FunctionSpaces.Evolution
