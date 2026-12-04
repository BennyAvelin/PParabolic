/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.TimeDependent.KernelConvolution

import Mathlib.Analysis.Convex.Integral
import PParabolic.Capacity.Infrastructure.Necessity.BoxUnionSymmetricTimeConvolutionPinned
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource

/-! Kernel bounds for normalized time convolution on scalar profiles. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open Classical
open scoped ENNReal NNReal Topology ContDiff CompactlySupported

namespace PParabolic.FunctionSpaces.Evolution

/-- A local modulus of continuity controls the error in normalized time smoothing on each fixed spatial slice, as in the AKP contact-measure argument. -/
theorem abs_timeKernelConvolution_sub_le_of_local_modulus {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : UniformContinuous f)
    {η d : ℝ} (_hη : 0 < η)
    (ε : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    {y z : PParabolic.Space n × ℝ} (hyz : dist y z + ε.val < d)
    (hmod : ∀ {a b : PParabolic.Space n × ℝ},
      dist a b < d → dist (f a) (f b) < η) :
    |PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
      (fun t => f (y.1, t)) y.2 - f z| ≤ η := by
  let κ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
  let I : ℝ → ℝ := fun s => κ s * (f (y.1, y.2 - s) - f z)
  have hIcont : Continuous I := by
    dsimp [I, κ]
    have hκ := (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
    fun_prop
  have hIcompact : HasCompactSupport I := by
    dsimp [I, κ]
    exact PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε |>.mul_right
  have hIint : Integrable I := hIcont.integrable_of_hasCompactSupport hIcompact
  have hIbase : Integrable (fun s => κ s * f (y.1, y.2 - s)) := by
    have hc : Continuous (fun s => f (y.1, y.2 - s)) := by fun_prop
    have hsc : Continuous (fun s => κ s * f (y.1, y.2 - s)) :=
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous.mul hc
    have hcompact : HasCompactSupport (fun s => κ s * f (y.1, y.2 - s)) :=
      PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε |>.mul_right
    exact hsc.integrable_of_hasCompactSupport hcompact
  have hIconst : Integrable (fun s => κ s * f z) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeKernel ε).mul_const (f z)
  have hrewrite : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (fun t => f (y.1, t)) y.2 - f z = ∫ s, I s := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
    simp only [smul_eq_mul, I, κ]
    change (∫ s, κ s * f (y.1, y.2 - s)) - f z =
      ∫ s, κ s * (f (y.1, y.2 - s) - f z)
    calc
      (∫ s, κ s * f (y.1, y.2 - s)) - f z =
          (∫ s, κ s * f (y.1, y.2 - s)) - ∫ s, κ s * f z := by
            rw [integral_mul_const,
              PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel, one_mul]
      _ = ∫ s, (κ s * f (y.1, y.2 - s) - κ s * f z) :=
        (integral_sub hIbase hIconst).symm
      _ = ∫ s, κ s * (f (y.1, y.2 - s) - f z) := by
        congr 1
        funext s
        ring
  have hpoint : ∀ s, ‖I s‖ ≤ κ s * η := by
    intro s
    by_cases hk : κ s = 0
    · simp [I, hk]
    · have hmem : s ∈ Function.support κ := by
        simpa [Function.support] using hk
      have hs : s ∈ Set.Ioo (-ε.val) ε.val := by
        simpa [κ, PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] using hmem
      have hshift : dist (y.1, y.2 - s) y = |s| := by
        simp [Prod.dist_eq]
      have hclose : dist (f (y.1, y.2 - s)) (f z) < η := by
        apply hmod
        calc
          dist (y.1, y.2 - s) z ≤ dist (y.1, y.2 - s) y + dist y z :=
            dist_triangle _ _ _
          _ = |s| + dist y z := by rw [hshift]
          _ ≤ ε.val + dist y z := by
            gcongr
            exact le_of_lt (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          _ < d := by linarith
      have hkpos : 0 ≤ κ s :=
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s
      have hdiff : |f (y.1, y.2 - s) - f z| < η := by
        simpa [Real.dist_eq] using hclose
      rw [Real.norm_eq_abs]
      change |κ s * (f (y.1, y.2 - s) - f z)| ≤ κ s * η
      rw [abs_mul, abs_of_nonneg hkpos]
      exact mul_le_mul_of_nonneg_left hdiff.le hkpos
  have hnorm : ‖∫ s, I s‖ ≤ η := by
    calc
      ‖∫ s, I s‖ ≤ ∫ s, ‖I s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, κ s * η := integral_mono_ae hIint.norm
        ((PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeKernel ε).mul_const η)
        (Eventually.of_forall hpoint)
      _ = η := by
        rw [integral_mul_const,
          PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel, one_mul]
  have hnorm' := hnorm
  rw [← hrewrite, Real.norm_eq_abs] at hnorm'
  exact hnorm'

/-- A continuous nonnegative unit-mass kernel sends measurable [0,1]-valued profiles to measurable [0,1]-valued averages. Source: `C10gPotentialEnergyFiniteBoxLower.c10g_kernel_average_properties`. -/
theorem measurable_and_mem_Icc_integral_kernel_mul (κ f : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hf : Measurable f) (hfb : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
    Measurable (fun t => ∫ s, κ (t - s) * f s) ∧
      ∀ t, (∫ s, κ (t - s) * f s) ∈ Icc (0 : ℝ) 1 := by
  have hκint : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hprodMeas : Measurable (fun z : ℝ × ℝ => κ (z.1-z.2) * f z.2) :=
    (hκc.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_snd)
  have hVmeas : Measurable (fun t => ∫ s, κ (t - s) * f s) :=
    hprodMeas.stronglyMeasurable.integral_prod_right.measurable
  refine ⟨hVmeas, ?_⟩
  intro t
  have hκshift : Integrable (fun s => κ (t-s)) :=
    (volume.measurePreserving_sub_left t).integrable_comp_of_integrable hκint
  have hfshiftMeas : AEStronglyMeasurable (fun s => f s) volume :=
    hf.aestronglyMeasurable
  have hfbound : ∀ᵐ s ∂volume, ‖f s‖ ≤ (1 : ℝ) := by
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb s).1]
    exact (hfb s).2
  have hVint : Integrable (fun s => κ (t-s) * f s) := by
    simpa only [mul_comm] using hκshift.bdd_mul hfshiftMeas hfbound
  have hVnonneg : 0 ≤ ∫ s, κ (t-s) * f s :=
    integral_nonneg (fun s => mul_nonneg (hκnonneg (t-s)) (hfb s).1)
  have hVle : (∫ s, κ (t-s) * f s) ≤ 1 := by
    calc
      _ ≤ ∫ s, κ (t-s) * 1 :=
        integral_mono hVint (hκshift.mul_const 1) (fun s =>
          mul_le_mul_of_nonneg_left (hfb s).2 (hκnonneg (t-s)))
      _ = 1 := by
        simp_rw [mul_one]
        rw [integral_sub_left_eq_self, hκmass]
  exact ⟨hVnonneg, hVle⟩

/-- A sufficiently wide future unit plateau retains at least half of an even unit-mass kernel under convolution. Source: `C10gPotentialEnergyFiniteBoxLower.c10g_kernel_average_lower_future`. -/
theorem half_le_integral_kernel_mul_of_eq_one_of_future_margin (κ f : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hsym : ∀ t, κ (-t) = κ t) (s T hr : ℝ)
    (hκsupp : Function.support κ ⊆ Ioo (-hr) hr)
    (hf : Measurable f) (hfb : ∀ t, f t ∈ Icc (0 : ℝ) 1)
    (hcontact : ∀ t, s < t → t < T → f t = 1)
    (v : ℝ) (hsv : s < v) (hvr : v + hr < T) :
    (1 / 2 : ℝ) ≤ ∫ s', κ (v-s') * f s' := by
  have hκint : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hhalf :=
    (Capacity.Internal.Necessity.symmetric_time_kernel_half_mass κ hκint hsym hκmass).1
  have hκshift : Integrable (fun u => κ (v-u)) :=
    (volume.measurePreserving_sub_left v).integrable_comp_of_integrable hκint
  have hfshiftMeas : AEStronglyMeasurable (fun u => f (v-u)) volume :=
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hfbound : ∀ᵐ u ∂volume, ‖f (v-u)‖ ≤ (1 : ℝ) := by
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb (v-u)).1]
    exact (hfb (v-u)).2
  have hrightInt : Integrable (fun u => κ u * f (v-u)) := by
    simpa only [mul_comm] using hκint.bdd_mul hfshiftMeas hfbound
  have hleft : Integrable ((Iio (0 : ℝ)).indicator κ) :=
    hκint.indicator measurableSet_Iio
  have hle : ∀ u, (Iio (0 : ℝ)).indicator κ u ≤ κ u * f (v-u) := by
    intro u
    by_cases hu : u < 0
    · have huMem : u ∈ Iio (0 : ℝ) := by simpa only [mem_Iio] using hu
      have huNeg : u < 0 := hu
      rw [indicator_of_mem huMem]
      by_cases hκzero : κ u = 0
      · simp [hκzero]
      · have hus : u ∈ Function.support κ := hκzero
        have hbounds := hκsupp hus
        have htime : s < v-u ∧ v-u < T := by
          constructor
          · linarith [hsv, huNeg]
          · linarith [hbounds.1]
        rw [hcontact (v-u) htime.1 htime.2]
        simp
    · have huMem : u ∉ Iio (0 : ℝ) := by simpa only [mem_Iio] using hu
      rw [indicator_of_notMem huMem]
      exact mul_nonneg (hκnonneg u) (hfb (v-u)).1
  have hchange :
      (∫ s', κ (v-s') * f s') = ∫ u, κ u * f (v-u) := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun u => κ u * f (v-u)) volume v)
  calc
    (1 / 2 : ℝ) = ∫ u in Iio 0, κ u := hhalf.symm
    _ = ∫ u, (Iio (0 : ℝ)).indicator κ u := by
      rw [integral_indicator measurableSet_Iio]
    _ ≤ ∫ u, κ u * f (v-u) := integral_mono hleft hrightInt hle
    _ = ∫ s', κ (v-s') * f s' := hchange.symm

/-- A sufficiently wide past unit plateau retains at least half of an even unit-mass kernel under convolution. Source: `C10gPotentialEnergyFiniteBoxLower.c10g_kernel_average_lower_past`. -/
theorem half_le_integral_kernel_mul_of_eq_one_of_past_margin (κ f : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hsym : ∀ t, κ (-t) = κ t) (s T hr : ℝ)
    (hκsupp : Function.support κ ⊆ Ioo (-hr) hr)
    (hf : Measurable f) (hfb : ∀ t, f t ∈ Icc (0 : ℝ) 1)
    (hcontact : ∀ t, s < t → t < T → f t = 1)
    (v : ℝ) (hsv : s + hr < v) (hvT : v < T) :
    (1 / 2 : ℝ) ≤ ∫ s', κ (v-s') * f s' := by
  have hκint : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hhalf :=
    (Capacity.Internal.Necessity.symmetric_time_kernel_half_mass κ hκint hsym hκmass).2
  have hfshiftMeas : AEStronglyMeasurable (fun u => f (v-u)) volume :=
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hfbound : ∀ᵐ u ∂volume, ‖f (v-u)‖ ≤ (1 : ℝ) := by
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb (v-u)).1]
    exact (hfb (v-u)).2
  have hrightInt : Integrable (fun u => κ u * f (v-u)) := by
    simpa only [mul_comm] using hκint.bdd_mul hfshiftMeas hfbound
  have hright : Integrable ((Ici (0 : ℝ)).indicator κ) :=
    hκint.indicator measurableSet_Ici
  have hle : ∀ u, (Ici (0 : ℝ)).indicator κ u ≤ κ u * f (v-u) := by
    intro u
    by_cases hu : 0 ≤ u
    · have huMem : u ∈ Ici (0 : ℝ) := by simpa only [mem_Ici] using hu
      have huNonneg : 0 ≤ u := hu
      rw [indicator_of_mem huMem]
      by_cases hκzero : κ u = 0
      · simp [hκzero]
      · have hus : u ∈ Function.support κ := hκzero
        have hbounds := hκsupp hus
        have htime : s < v-u ∧ v-u < T := by
          constructor
          · linarith [hbounds.2]
          · linarith [hvT, huNonneg]
        rw [hcontact (v-u) htime.1 htime.2]
        simp
    · have hu' : u ∉ Ici (0 : ℝ) := by simpa using hu
      rw [indicator_of_notMem hu']
      exact mul_nonneg (hκnonneg u) (hfb (v-u)).1
  have hchange :
      (∫ s', κ (v-s') * f s') = ∫ u, κ u * f (v-u) := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun u => κ u * f (v-u)) volume v)
  calc
    (1 / 2 : ℝ) = ∫ u in Ici 0, κ u := hhalf.symm
    _ = ∫ u, (Ici (0 : ℝ)).indicator κ u := by
      rw [integral_indicator measurableSet_Ici]
    _ ≤ ∫ u, κ u * f (v-u) := integral_mono hright hrightInt hle
    _ = ∫ s', κ (v-s') * f s' := hchange.symm

/-- If the integral of κ over Iio 0 is one half, then the integral of v ↦ κ (t - v) over Ioi t is one half. Source: `C10gPotentialEnergyFiniteBoxLower.c10g_integral_future_kernel_half`. -/
theorem integral_Ioi_translate_reflect_eq_half (κ : ℝ → ℝ) (t : ℝ)
    (hhalf : (∫ q in Iio (0 : ℝ), κ q) = 1 / 2) :
    (∫ v in Ioi t, κ (t-v)) = 1 / 2 := by
  have hindicator :
      (Ioi t).indicator (fun v => κ (t-v)) = fun v => (Iio (0 : ℝ)).indicator κ (t-v) := by
    funext v
    by_cases hv : t < v
    · have h1 : v ∈ Ioi t := hv
      have h2 : t-v ∈ Iio (0 : ℝ) := by simp only [mem_Iio]; linarith
      rw [indicator_of_mem h1, indicator_of_mem h2]
    · have h1 : v ∉ Ioi t := by simpa only [mem_Ioi] using hv
      have h2 : t-v ∉ Iio (0 : ℝ) := by simp only [mem_Iio, not_lt]; linarith
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  calc
    _ = ∫ v, (Ioi t).indicator (fun v => κ (t-v)) v := by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v, (Iio (0 : ℝ)).indicator κ (t-v) := by rw [hindicator]
    _ = ∫ q, (Iio (0 : ℝ)).indicator κ q := integral_sub_left_eq_self _ volume t
    _ = ∫ q in Iio (0 : ℝ), κ q := by rw [integral_indicator measurableSet_Iio]
    _ = 1 / 2 := hhalf

/-- If the integral of κ over Ioi 0 is one half, then the integral of v ↦ κ (t - v) over Iio t is one half. Source: `C10gPotentialEnergyFiniteBoxLower.c10g_integral_past_kernel_half`. -/
theorem integral_Iio_translate_reflect_eq_half (κ : ℝ → ℝ) (t : ℝ)
    (hhalf : (∫ q in Ioi (0 : ℝ), κ q) = 1 / 2) :
    (∫ v in Iio t, κ (t-v)) = 1 / 2 := by
  have hindicator :
      (Iio t).indicator (fun v => κ (t-v)) = fun v => (Ioi (0 : ℝ)).indicator κ (t-v) := by
    funext v
    by_cases hv : v < t
    · have h1 : v ∈ Iio t := hv
      have h2 : t-v ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
      rw [indicator_of_mem h1, indicator_of_mem h2]
    · have h1 : v ∉ Iio t := by simpa only [mem_Iio] using hv
      have h2 : t-v ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt]; linarith
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  calc
    _ = ∫ v, (Iio t).indicator (fun v => κ (t-v)) v := by
      rw [integral_indicator measurableSet_Iio]
    _ = ∫ v, (Ioi (0 : ℝ)).indicator κ (t-v) := by rw [hindicator]
    _ = ∫ q, (Ioi (0 : ℝ)).indicator κ q := integral_sub_left_eq_self _ volume t
    _ = ∫ q in Ioi (0 : ℝ), κ q := by rw [integral_indicator measurableSet_Ioi]
    _ = 1 / 2 := hhalf

/-- The cutoff-weighted double average lies in [1/4,1] when the unit plateau is sufficiently wide. Source: `C10gPotentialEnergyFiniteBoxLower.c10g_cutoff_double_average_bounds`. -/
theorem double_time_average_mul_mem_Icc_of_eq_one {κ f : ℝ → ℝ}
    {s T t r : ℝ} (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ q, 0 ≤ κ q) (hκmass : ∫ q, κ q = 1)
    (hsym : ∀ q, κ (-q) = κ q)
    (hκsupp : Function.support κ ⊆ Ioo (-r) r)
    (hf : Measurable f) (hfb : ∀ q, f q ∈ Icc (0 : ℝ) 1)
    (hcontact : ∀ q, s < q → q < T → f q = 1)
    (χ : ℝ → ℝ) (hχmeas : Measurable χ) (hχb : ∀ q, χ q ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ q, |q-t| < r → χ q = 1)
    (hst : s ≤ t) (htT : t ≤ T) (hr : 0 < r) (hwidth : 4*r < T-s) :
    (1/4 : ℝ) ≤ ∫ v, κ (t-v) * (χ v * (∫ q, κ (v-q) * f q)) ∧
      (∫ v, κ (t-v) * (χ v * (∫ q, κ (v-q) * f q))) ≤ 1 := by
  have hκint : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hhalf :=
    Capacity.Internal.Necessity.symmetric_time_kernel_half_mass κ hκint hsym hκmass
  have hstrictPositiveHalf : (∫ q in Ioi (0 : ℝ), κ q) = 1 / 2 := by
    have hzero : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
        (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {(0 : ℝ)} = 0)
    have hindicator : (Ioi (0 : ℝ)).indicator κ =ᵐ[volume]
        (Ici (0 : ℝ)).indicator κ := by
      filter_upwards [hzero] with q hq
      by_cases hqpos : 0 < q
      · have hIoi : q ∈ Ioi (0 : ℝ) := hqpos
        have hIci : q ∈ Ici (0 : ℝ) := hqpos.le
        rw [indicator_of_mem hIoi, indicator_of_mem hIci]
      · have hqnonpos : q ≤ 0 := le_of_not_gt hqpos
        have hqneg : q < 0 := lt_of_le_of_ne hqnonpos hq
        have hIoi : q ∉ Ioi (0 : ℝ) := not_lt.mpr hqnonpos
        have hIci : q ∉ Ici (0 : ℝ) := not_le_of_gt hqneg
        rw [indicator_of_notMem hIoi, indicator_of_notMem hIci]
    calc
      _ = ∫ q, (Ioi (0 : ℝ)).indicator κ q := by
        rw [integral_indicator measurableSet_Ioi]
      _ = ∫ q, (Ici (0 : ℝ)).indicator κ q := integral_congr_ae hindicator
      _ = ∫ q in Ici (0 : ℝ), κ q := by
        rw [integral_indicator measurableSet_Ici]
      _ = 1 / 2 := hhalf.2
  have hV := measurable_and_mem_Icc_integral_kernel_mul κ f hκc hκs hκnonneg hκmass hf hfb
  let V : ℝ → ℝ := fun v => ∫ q, κ (v-q) * f q
  have hVmeas : Measurable V := hV.1
  have hVb : ∀ v, V v ∈ Icc (0 : ℝ) 1 := hV.2
  have hFmeas : Measurable (fun v => χ v * V v) := hχmeas.mul hVmeas
  have hFb : ∀ v, χ v * V v ∈ Icc (0 : ℝ) 1 := by
    intro v
    rcases hχb v with ⟨hχ0,hχ1⟩
    rcases hVb v with ⟨hV0,hV1⟩
    constructor
    · exact mul_nonneg hχ0 hV0
    · calc
        χ v * V v ≤ 1 * 1 := mul_le_mul hχ1 hV1 hV0 (by norm_num)
        _ = 1 := by norm_num
  have hOuterKernelInt : Integrable (fun v => κ (t-v)) :=
    (volume.measurePreserving_sub_left t).integrable_comp_of_integrable hκint
  have hOuterInt : Integrable (fun v => κ (t-v) * (χ v * V v)) := by
    have hbound : ∀ᵐ v ∂volume, ‖χ v * V v‖ ≤ (1 : ℝ) := by
      filter_upwards with v
      rw [Real.norm_eq_abs, abs_of_nonneg (hFb v).1]
      exact (hFb v).2
    simpa only [mul_comm] using hOuterKernelInt.bdd_mul
      hFmeas.aestronglyMeasurable hbound
  have hOuterNonneg (v : ℝ) :
      0 ≤ κ (t-v) * (χ v * V v) :=
    mul_nonneg (hκnonneg (t-v)) (hFb v).1
  have hOuterLe :
      (∫ v, κ (t-v) * (χ v * V v)) ≤ 1 := by
    calc
      _ ≤ ∫ v, κ (t-v) * 1 := integral_mono hOuterInt
        (hOuterKernelInt.mul_const 1) (fun v =>
          mul_le_mul_of_nonneg_left (hFb v).2 (hκnonneg (t-v)))
      _ = 1 := by
        simp_rw [mul_one]
        rw [integral_sub_left_eq_self, hκmass]
  have hOuterFutureLower (v : ℝ) (hv : t < v) (hroom : 2*r < T-t) :
      (Ioi t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v ≤
        κ (t-v) * (χ v * V v) := by
    have hvMem : v ∈ Ioi t := hv
    rw [indicator_of_mem hvMem]
    by_cases hk : κ (t-v) = 0
    · simp [hk]
    · have hsupp : t-v ∈ Function.support κ := hk
      have hrange := hκsupp hsupp
      have hvabs : |v-t| < r := by
        rw [abs_lt]
        constructor <;> linarith [hrange.1, hrange.2]
      have hχ : χ v = 1 := hχone v hvabs
      have htime : s < v ∧ v+r < T := by
        constructor
        · linarith
        · linarith [hrange.1, hroom]
      have hVlower := half_le_integral_kernel_mul_of_eq_one_of_future_margin κ f hκc hκs
        hκnonneg hκmass hsym s T r hκsupp hf hfb hcontact v htime.1 htime.2
      rw [hχ]
      change (1 / 2 : ℝ) ≤ V v at hVlower
      rw [one_mul]
      calc
        (1 / 2 : ℝ) * κ (t-v) = κ (t-v) * (1 / 2) := by ring
        _ ≤ κ (t-v) * V v := mul_le_mul_of_nonneg_left hVlower (hκnonneg (t-v))
  have hOuterPastLower (v : ℝ) (hv : v < t) (hroom : 2*r < t-s) :
      (Iio t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v ≤
        κ (t-v) * (χ v * V v) := by
    have hvMem : v ∈ Iio t := hv
    rw [indicator_of_mem hvMem]
    by_cases hk : κ (t-v) = 0
    · simp [hk]
    · have hsupp : t-v ∈ Function.support κ := hk
      have hrange := hκsupp hsupp
      have hvabs : |v-t| < r := by
        rw [abs_lt]
        constructor <;> linarith [hrange.1, hrange.2]
      have hχ : χ v = 1 := hχone v hvabs
      have htime : s+r < v ∧ v < T := by
        constructor
        · linarith [hrange.2, hroom]
        · linarith
      have hVlower := half_le_integral_kernel_mul_of_eq_one_of_past_margin κ f hκc hκs
        hκnonneg hκmass hsym s T r hκsupp hf hfb hcontact v htime.1 htime.2
      rw [hχ]
      change (1 / 2 : ℝ) ≤ V v at hVlower
      rw [one_mul]
      calc
        (1 / 2 : ℝ) * κ (t-v) = κ (t-v) * (1 / 2) := by ring
        _ ≤ κ (t-v) * V v := mul_le_mul_of_nonneg_left hVlower (hκnonneg (t-v))
  have hside : t-s ≤ T-t ∨ T-t ≤ t-s := le_total (t-s) (T-t)
  rcases hside with hfuture | hpast
  · have hlong : 2*r < T-t := by
      have hw : 2 * r < (T-s) / 2 := by linarith
      linarith
    have hbaseInt : Integrable ((Ioi t).indicator
        (fun v => (1/2 : ℝ) * κ (t-v))) :=
      (hOuterKernelInt.const_mul (1/2 : ℝ)).indicator measurableSet_Ioi
    have hbaseLe : ∀ v,
        (Ioi t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v ≤
          κ (t-v) * (χ v * V v) := by
      intro v
      by_cases hv : t < v
      · exact hOuterFutureLower v hv hlong
      · have hv' : v ∉ Ioi t := by simpa only [mem_Ioi] using hv
        rw [indicator_of_notMem hv']
        exact hOuterNonneg v
    have hbaseMass :
        (∫ v, (Ioi t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v) = 1/4 := by
      rw [integral_indicator measurableSet_Ioi]
      have hhalfOuter := integral_Ioi_translate_reflect_eq_half κ t hhalf.1
      rw [integral_const_mul, hhalfOuter]
      norm_num
    constructor
    · calc
        (1/4 : ℝ) = ∫ v, (Ioi t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v :=
          hbaseMass.symm
        _ ≤ ∫ v, κ (t-v) * (χ v * V v) := integral_mono hbaseInt hOuterInt hbaseLe
    · exact hOuterLe
  · have hlong : 2*r < t-s := by
      have hw : 2*r < (T-s)/2 := by linarith
      linarith
    have hbaseInt : Integrable ((Iio t).indicator
        (fun v => (1/2 : ℝ) * κ (t-v))) :=
      (hOuterKernelInt.const_mul (1/2 : ℝ)).indicator measurableSet_Iio
    have hbaseLe : ∀ v,
        (Iio t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v ≤
          κ (t-v) * (χ v * V v) := by
      intro v
      by_cases hv : v < t
      · exact hOuterPastLower v hv hlong
      · have hv' : v ∉ Iio t := by simpa only [mem_Iio] using hv
        rw [indicator_of_notMem hv']
        exact hOuterNonneg v
    have hbaseMass :
        (∫ v, (Iio t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v) = 1/4 := by
      rw [integral_indicator measurableSet_Iio]
      have hhalfIoi := hstrictPositiveHalf
      have hhalfOuter := integral_Iio_translate_reflect_eq_half κ t hhalfIoi
      rw [integral_const_mul, hhalfOuter]
      norm_num
    constructor
    · calc
        (1/4 : ℝ) = ∫ v, (Iio t).indicator (fun v => (1/2 : ℝ) * κ (t-v)) v :=
          hbaseMass.symm
        _ ≤ ∫ v, κ (t-v) * (χ v * V v) := integral_mono hbaseInt hOuterInt hbaseLe
    · exact hOuterLe

/-- Integrating the pointwise probability Jensen inequality over space bounds the convolved square energy by the kernel average of the square energy. Source: `C10gPotentialEnergyFiniteWindowBound.c10gPotentialEnergySpatialConvolutionJensen`. -/
theorem integral_sq_timeKernelConvolution_le
    {n : ℕ} (D : Set (PParabolic.Space n)) (κ : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ s, 0 ≤ κ s) (hκmass : ∫ s, κ s = 1)
    (E : PParabolic.Space n × ℝ → ℝ) (hEmeas : Measurable E)
    (hEbound : ∀ z, |E z| ≤ 1) (t : ℝ)
    (hV : Integrable (fun x : PParabolic.Space n =>
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ E (x, t) ^ 2)
      (volume.restrict D))
    (hF : Integrable (fun z : PParabolic.Space n × ℝ =>
      κ z.2 * E (z.1, t - z.2) ^ 2)
      ((volume.restrict D).prod (volume : Measure ℝ))) :
    (1 / 2 : ℝ) *
        (∫ x in D,
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ E (x, t) ^ 2) ≤
      ∫ s : ℝ, κ s *
        ((1 / 2 : ℝ) * (∫ x in D, E (x, t - s) ^ 2)) := by
  let F : PParabolic.Space n × ℝ → ℝ := fun z => κ z.2 * E (z.1, t - z.2) ^ 2
  have hRight : Integrable
      (fun x : PParabolic.Space n => ∫ s : ℝ, F (x, s)) (volume.restrict D) :=
    hF.integral_prod_left
  have hpoint (x : PParabolic.Space n) :
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ E (x, t) ^ 2 ≤
        ∫ s : ℝ, F (x, s) := by
    let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (κ s))
    have : IsProbabilityMeasure ν :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability
        hκc hκs hκnonneg hκmass
    let f : ℝ → ℝ := fun s => E (x, t - s)
    have hfmeas : Measurable f := by
      apply hEmeas.comp
      fun_prop
    have hfb : ∀ᵐ s ∂ν, |f s| ≤ 1 :=
      ae_of_all _ (fun s => hEbound (x, t - s))
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const 1
    have hfi : Integrable f ν := by
      apply hconst.mono hfmeas.aestronglyMeasurable
      filter_upwards [hfb] with s hs
      simpa only [Real.norm_eq_abs, norm_one] using hs
    have hf2meas : Measurable (fun s => f s ^ 2) := hfmeas.pow_const 2
    have hf2i : Integrable (fun s => f s ^ 2) ν := by
      apply hconst.mono hf2meas.aestronglyMeasurable
      filter_upwards [hfb] with s hs
      rw [Real.norm_eq_abs, abs_pow]
      have hprod := mul_nonneg (sub_nonneg.mpr hs)
        (show 0 ≤ 1 + |f s| by positivity)
      have hsq : |f s| ^ 2 ≤ 1 := by nlinarith [hprod]
      simpa only [norm_one] using hsq
    have hconvex : ConvexOn ℝ Set.univ (fun y : ℝ => y ^ 2) := by
      simpa using (even_two.convexOn_pow :
        ConvexOn ℝ Set.univ (fun y : ℝ => y ^ 2))
    have hcontinuous : ContinuousOn (fun y : ℝ => y ^ 2) Set.univ := by
      fun_prop
    have hgi : Integrable ((fun y : ℝ => y ^ 2) ∘ f) ν := by
      change Integrable (fun s => f s ^ 2) ν
      exact hf2i
    have hjensen := hconvex.map_integral_le (f := f) hcontinuous isClosed_univ
      (ae_of_all _ fun s => Set.mem_univ (f s)) hfi hgi
    have hfirst : (∫ s, f s ∂ν) = ∫ s, κ s * f s := by
      simpa only [ν, smul_eq_mul] using
        PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral
          hκc hκnonneg f
    have hsecond : (∫ s, f s ^ 2 ∂ν) = ∫ s, κ s * f s ^ 2 := by
      simpa only [ν, smul_eq_mul] using
        PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral
          hκc hκnonneg (fun s => f s ^ 2)
    change (∫ s, f s ∂ν) ^ 2 ≤ ∫ s, f s ^ 2 ∂ν at hjensen
    calc
      _ = (∫ s, f s ∂ν) ^ 2 := by
        change (∫ s, κ s * E (x, t - s)) ^ 2 = _
        rw [← hfirst]
      _ ≤ ∫ s, f s ^ 2 ∂ν := hjensen
      _ = ∫ s, κ s * E (x, t - s) ^ 2 := by
        rw [hsecond]
  calc
    _ ≤ (1 / 2 : ℝ) *
        (∫ x : PParabolic.Space n, ∫ s : ℝ, F (x, s) ∂volume ∂(volume.restrict D)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact integral_mono hV hRight hpoint
    _ = (1 / 2 : ℝ) *
        (∫ s : ℝ, ∫ x : PParabolic.Space n, F (x, s) ∂(volume.restrict D) ∂volume) := by
      rw [← integral_prod F hF, integral_prod_symm F hF]
    _ = ∫ s : ℝ, κ s *
        ((1 / 2 : ℝ) * (∫ x in D, E (x, t - s) ^ 2)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      dsimp [F]
      calc
        (1 / 2 : ℝ) * (∫ x in D, κ s * E (x, t - s) ^ 2) =
            (1 / 2 : ℝ) *
              (κ s * (∫ x in D, E (x, t - s) ^ 2)) := by
          rw [integral_const_mul]
        _ = κ s *
            ((1 / 2 : ℝ) * (∫ x in D, E (x, t - s) ^ 2)) := by ring


/-- The canonical normalized time kernel is even. Source: `C10gPotentialEnergyTimePairing.c10g_timeKernel_even`. -/
theorem even_timeKernel (e : {r : ℝ // 0 < r}) (t : ℝ) :
    FunctionSpaces.Internal.Evolution.timeKernel e (-t) =
      FunctionSpaces.Internal.Evolution.timeKernel e t := by
  change FunctionSpaces.Internal.Evolution.timeBump e (-t) /
      (∫ s, FunctionSpaces.Internal.Evolution.timeBump e s) =
    FunctionSpaces.Internal.Evolution.timeBump e t /
      (∫ s, FunctionSpaces.Internal.Evolution.timeBump e s)
  unfold FunctionSpaces.Internal.Evolution.timeBump
  congr 1
  congr 1
  ring
end PParabolic.FunctionSpaces.Evolution
