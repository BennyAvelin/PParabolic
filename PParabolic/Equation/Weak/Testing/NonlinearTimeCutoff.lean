/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.ConjugateExponent
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Analysis.SmoothApproximation.TransitionPrimitive
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import PParabolic.Analysis.FiniteLpConvergence
import PParabolic.Comparison.DifferenceEnergy.SourcePairing
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedZeroTrace
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The nonlinear time cutoff test for the height-mass estimate.-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Equation.LocalEnergy.Weak

private theorem compact_time_support_enclosure {s t : ℝ} {θ : ℝ → ℝ}
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo s t)
    (hne : (tsupport θ).Nonempty) :
    ∃ a d : ℝ, s < a ∧ a < d ∧ d < t ∧ tsupport θ ⊆ Ioo a d := by
  obtain ⟨lo, hlo, hmin⟩ := hcθ.isCompact.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hcθ.isCompact.exists_isMaxOn hne continuous_id.continuousOn
  have hslo := (hsθ hlo).1
  have hhit := (hsθ hhi).2
  have hlohi : lo ≤ hi := hmin hhi
  refine ⟨(s + lo) / 2, (hi + t) / 2, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · intro r hr
    have hlor : lo ≤ r := hmin hr
    have hrhi : r ≤ hi := hmax hr
    constructor <;> linarith

/-- The shifted weak inequality gives a nonpositive sum of the time-primitive and flux
integrals for a nonnegative smooth time cutoff and the smooth transition of the
zero-trace profile.
-/
theorem height_mass_nonlinear_cutoff_test
    {n : ℕ} (p : Exponent) (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T h : ℝ) (_hh : 0 < h) (hht : h < (T - b) / 2)
    (w_h : Space n × ℝ → ℝ) (g_h A_h : Space n × ℝ → HilbertVec n)
    (H_h : Space n × ℝ → ℝ)
    (hwm : MemLp w_h p.q (volume.restrict (D ×ˢ Ioo (b + h) (T - h))))
    (hgm : MemLp g_h p.q (volume.restrict (D ×ˢ Ioo (b + h) (T - h))))
    (hAm : MemLp A_h p.dual.q (volume.restrict (D ×ˢ Ioo (b + h) (T - h))))
    (hwtop : MemLp w_h ⊤ (volume.restrict (D ×ˢ Ioo (b + h) (T - h))))
    (hHtop : MemLp H_h ⊤ (volume.restrict (D ×ˢ Ioo (b + h) (T - h))))
    (hZT : ∀ᵐ t ∂volume.restrict (Ioo (b + h) (T - h)),
      ∃ s : FunctionSpaces.W10pFunction D p.q,
        (fun x => w_h (x, t)) =ᵐ[FunctionSpaces.spatialMeasure D] s.toFun ∧
        (fun x => g_h (x, t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          fun x => HilbertVec.ofVec (s.grad x))
    (hderiv : ∀ᵐ x ∂FunctionSpaces.spatialMeasure D,
      (∀ t ∈ Ioo (b + h) (T - h), HasDerivAt (fun s => w_h (x, s)) (H_h (x, t)) t) ∧
      ContinuousOn (fun t => H_h (x, t)) (Ioo (b + h) (T - h)))
    (K_h : Set (Space n × ℝ))
    (hshift : ∀ f : Analysis.smoothTestSubmodule (spaceTimeCylinder D (b + h) (T - h)),
      (∀ z, 0 ≤ f.val z) → Disjoint (tsupport f.val) K_h →
      (∫ z, H_h z * f.val z ∂volume.restrict (D ×ˢ Ioo (b + h) (T - h))) +
        (∫ z, inner ℝ (A_h z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)
          ∂volume.restrict (D ×ˢ Ioo (b + h) (T - h))) ≤ 0)
    (χ : Space n × ℝ → ℝ)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχcompact : HasCompactSupport χ)
    (hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχnear : K_h ⊆ interior (χ ⁻¹' {1}))
    (hcut : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (b + h) (T - h)),
      z ∈ tsupport χ → w_h z ≤ 0)
    (θ : ℝ → ℝ) (hθsmooth : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθcompact : HasCompactSupport θ)
    (hθsupport : tsupport θ ⊆ Ioo (b + h) (T - h))
    (hθnonneg : ∀ t, 0 ≤ θ t) :
    (∫ z, -PParabolic.Analysis.smoothTransitionPrimitive (w_h z) * deriv θ z.2 ∂volume.restrict
        (D ×ˢ Ioo (b + h) (T - h))) +
      (∫ z, θ z.2 * inner ℝ (A_h z)
        (deriv Real.smoothTransition (w_h z) • g_h z)
        ∂volume.restrict (D ×ˢ Ioo (b + h) (T - h))) ≤ 0 := by
  classical
  let s := b + h
  let t := T - h
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo s t
  let μ : Measure (Space n × ℝ) := volume.restrict Q
  have hst : s < t := by dsimp [s, t]; linarith
  have hQbounded : Bornology.IsBounded Q := by
    exact hDb.prod (Metric.isBounded_Ioo s t)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hL := PParabolic.Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  obtain ⟨L, hL0, hL⟩ := hL
  obtain ⟨Mθ₀, hMθ₀⟩ := hθcompact.exists_bound_of_continuous hθsmooth.continuous
  let Mθ := max Mθ₀ 0
  have hMθ : 0 ≤ Mθ := le_max_right _ _
  have hθbound (r : ℝ) : |θ r| ≤ Mθ := by
    calc
      |θ r| = ‖θ r‖ := Real.norm_eq_abs _
      _ ≤ Mθ₀ := hMθ₀ r
      _ ≤ max Mθ₀ 0 := le_max_left _ _
  obtain ⟨a, c, hsa, hac, hct, hθac⟩ :
      ∃ a c : ℝ, s < a ∧ a < c ∧ c < t ∧ tsupport θ ⊆ Ioo a c := by
    by_cases hne : (tsupport θ).Nonempty
    · exact compact_time_support_enclosure hθcompact hθsupport hne
    · have hθzero : θ = 0 := by
        funext r
        by_contra hr
        exact hne ⟨r, subset_tsupport (f := θ) (Function.mem_support.mpr hr)⟩
      refine ⟨(2 * s + t) / 3, (s + 2 * t) / 3, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · simp [hθzero]
  let Θ : Space n × ℝ → ℝ := fun z => θ z.2
  have hΘtop : MemLp Θ ⊤ μ := by
    apply memLp_top_of_bound ((hθsmooth.continuous.comp continuous_snd).aestronglyMeasurable)
      Mθ
    filter_upwards with z
    change |θ z.2| ≤ Mθ
    exact hθbound z.2
  let Nw : Space n × ℝ → ℝ := fun z => Real.smoothTransition (w_h z)
  have hNwTop : MemLp Nw ⊤ μ := by
    apply memLp_top_of_bound (by
      simpa only [Nw, Real.smoothTransition] using
        Real.smoothTransition.continuous.comp_aestronglyMeasurable hwm.aestronglyMeasurable) 1
    filter_upwards with z
    change ‖Real.smoothTransition (w_h z)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hNwLp : MemLp Nw p.q μ := hNwTop.mono_exponent le_top
  have hNprimeTop : MemLp (fun z : Space n × ℝ => deriv Real.smoothTransition (w_h z)) ⊤ μ := by
    apply memLp_top_of_bound (by
      exact (by
        have hc : Continuous (deriv Real.smoothTransition) := by
          exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
            (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)))
        exact hc.comp_aestronglyMeasurable hwm.aestronglyMeasurable)) L
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact hL (w_h z)
  let C : Space n × ℝ → ℝ := fun z => θ z.2 * deriv Real.smoothTransition (w_h z)
  have hCTop : MemLp C ⊤ μ := by
    apply memLp_top_of_bound (by
      exact ((hθsmooth.continuous.comp continuous_snd).aestronglyMeasurable.mul
        hNprimeTop.aestronglyMeasurable)) (Mθ * L)
    filter_upwards with z
    change |θ z.2 * deriv Real.smoothTransition (w_h z)| ≤ Mθ * L
    rw [abs_mul]
    exact mul_le_mul (hθbound z.2) (hL _) (abs_nonneg _) hMθ
  let B : Space n × ℝ → ℝ := fun z => θ z.2 * Nw z
  let V : Space n × ℝ → HilbertVec n := fun z => C z • g_h z
  let R : Space n × ℝ → ℝ :=
    (fun z => deriv θ z.2) * Nw + H_h * C
  have hBmem : MemLp B p.q μ := by
    change MemLp (Θ * Nw) p.q μ
    exact hΘtop.mul hNwLp
  have hgm' : MemLp g_h p.q μ := by simpa [Q, μ, s, t] using hgm
  have hHtop' : MemLp H_h ⊤ μ := by simpa [Q, μ, s, t] using hHtop
  have hVmem : MemLp V p.q μ := by
    change MemLp (C • g_h) p.q μ
    exact hCTop.smul hgm'
  have hBbound : ∀ᵐ z ∂μ, |B z| ≤ Mθ := by
    filter_upwards with z
    change |θ z.2 * Real.smoothTransition (w_h z)| ≤ Mθ
    rw [abs_mul]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg (w_h z))]
    calc
      |θ z.2| * Real.smoothTransition (w_h z) ≤ Mθ * 1 :=
        mul_le_mul (hθbound z.2) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) hMθ
      _ = Mθ := mul_one _
  obtain ⟨Mθd0, hMθd⟩ := hθcompact.deriv.exists_bound_of_continuous
    (hθsmooth.continuous_deriv (by simp))
  let Mθd := max Mθd0 0
  have hθdTop : MemLp (fun z : Space n × ℝ => deriv θ z.2) ⊤ μ := by
    apply memLp_top_of_bound ((hθsmooth.continuous_deriv (by simp) |>.comp
      continuous_snd).aestronglyMeasurable) Mθd
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (hMθd z.2).trans (le_max_left _ _)
  have hNwInt : Integrable Nw μ :=
    memLp_one_iff_integrable.mp (hNwTop.mono_exponent (by norm_num))
  have hCInt : Integrable C μ :=
    memLp_one_iff_integrable.mp (hCTop.mono_exponent (by norm_num))
  have hR₁ : Integrable ((fun z : Space n × ℝ => deriv θ z.2) * Nw) μ := by
    have h := hNwInt.smul_of_top_right hθdTop
    simpa only [smul_eq_mul, Pi.smul_apply] using h
  have hR₂ : Integrable (H_h * C) μ := by
    have h := hCInt.smul_of_top_right hHtop'
    simpa only [smul_eq_mul, Pi.smul_apply] using h
  have hRint : Integrable R μ := by
    have hadd := hR₁.add hR₂
    simpa only [R] using hadd
  have hBnonneg : ∀ z, 0 ≤ B z := by
    intro z
    change 0 ≤ θ z.2 * Real.smoothTransition (w_h z)
    exact mul_nonneg (hθnonneg _) (Real.smoothTransition.nonneg _)
  have hBcut : ∀ᵐ z ∂μ, z ∈ tsupport χ → B z = 0 := by
    filter_upwards [hcut] with z hz hχz
    change θ z.2 * Real.smoothTransition (w_h z) = 0
    rw [Real.smoothTransition.zero_of_nonpos (hz hχz), mul_zero]
  have hVcut : ∀ᵐ z ∂μ, z ∈ tsupport χ → V z = 0 := by
    filter_upwards [hcut] with z hz hχz
    change C z • g_h z = 0
    have hN' : deriv Real.smoothTransition (w_h z) = 0 :=
      PParabolic.Analysis.deriv_smoothTransition_eq_zero_of_nonpos (hz hχz)
    simp [C, hN']
  have hBsupport : ∀ᵐ z ∂μ, z.2 ∉ Icc a c → B z = 0 := by
    filter_upwards with z
    intro hz
    have hθz : θ z.2 = 0 := by
      by_contra hneθ
      have hmem : z.2 ∈ tsupport θ :=
        subset_tsupport (f := θ) (Function.mem_support.mpr hneθ)
      exact hz ⟨(hθac hmem).1.le, (hθac hmem).2.le⟩
    simp [B, hθz]
  have hBtop : MemLp B ⊤ μ := by
    apply memLp_top_of_bound hBmem.aestronglyMeasurable Mθ
    filter_upwards with z
    rw [Real.norm_eq_abs]
    change |θ z.2 * Real.smoothTransition (w_h z)| ≤ Mθ
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc
      |θ z.2| * Real.smoothTransition (w_h z) ≤ Mθ * 1 :=
        mul_le_mul (hθbound z.2) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) hMθ
      _ = Mθ := mul_one _
  let μx : Measure (Space n) := FunctionSpaces.spatialMeasure D
  let ν : Measure ℝ := volume.restrict (Ioo s t)
  have hμprod : μ = μx.prod ν := by
    dsimp [μx, ν, μ, Q, s, t, FunctionSpaces.spatialMeasure]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have htime : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z, B z * fderiv ℝ φ z (0, 1) ∂μ) = -(∫ z, R z * φ z ∂μ) := by
    intro φ hφ hcφ hφsupport
    let φd : Space n × ℝ → ℝ := fun z => fderiv ℝ φ z (0, 1)
    have hφd : MemLp φd 1 μ := by
      have h := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
        hφ hcφ 1 (volume : Measure (Space n × ℝ))
      unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative at h
      change MemLp (fun z => fderiv ℝ φ z (0, 1)) 1 (volume.restrict Q)
      exact h.restrict Q
    have hφtop : MemLp φ ⊤ μ := by
      have h : MemLp φ ⊤ (volume : Measure (Space n × ℝ)) :=
        hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hcφ
      simpa [μ, Q, s, t] using h.restrict (D ×ˢ Ioo s t)
    have hFint : Integrable (fun z => B z * φd z) μ := by
      have h : Integrable (φd * B) μ := hφd.integrable_mul hBtop
      convert h using 1
      ext z
      simp [Pi.mul_apply, mul_comm]
    have hGint : Integrable (fun z => R z * φ z) μ := by
      have h : Integrable (φ * R) μ := hRint.smul_of_top_right hφtop
      convert h using 1
      ext z
      simp [Pi.mul_apply, mul_comm]
    have hFprod : Integrable (fun z => B z * φd z) (μx.prod ν) := hμprod ▸ hFint
    have hGprod : Integrable (fun z => R z * φ z) (μx.prod ν) := hμprod ▸ hGint
    have hRprod : Integrable R (μx.prod ν) := hμprod ▸ hRint
    have hθzero (r : ℝ) (hr : r ∉ Icc a c) : θ r = 0 := by
      by_contra hneθ
      have hmem : r ∈ tsupport θ :=
        subset_tsupport (f := θ) (Function.mem_support.mpr hneθ)
      exact hr ⟨(hθac hmem).1.le, (hθac hmem).2.le⟩
    have hderθzero (r : ℝ) (hr : r ∉ Icc a c) : deriv θ r = 0 := by
      apply deriv_of_notMem_tsupport
      intro hrθ
      exact hr ⟨(hθac hrθ).1.le, (hθac hrθ).2.le⟩
    have hIccSub : Icc a c ⊆ Ioo s t := by
      intro r hr
      exact ⟨lt_of_lt_of_le hsa hr.1, lt_of_le_of_lt hr.2 hct⟩
    have hFshrink (x : Space n) :
        (∫ r, B (x,r) * φd (x,r) ∂ν) =
          ∫ r in Icc a c, B (x,r) * φd (x,r) := by
      change (∫ r in Ioo s t, B (x,r) * φd (x,r)) = _
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIccSub
      intro r hr
      have hθr := hθzero r hr.2
      simp [B, Nw, φd, hθr]
    have hGshrink (x : Space n) :
        (∫ r, R (x,r) * φ (x,r) ∂ν) =
          ∫ r in Icc a c, R (x,r) * φ (x,r) := by
      change (∫ r in Ioo s t, R (x,r) * φ (x,r)) = _
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIccSub
      intro r hr
      have hθr := hθzero r hr.2
      have hθ'r := hderθzero r hr.2
      simp [R, C, Nw, hθr, hθ'r]
    have hFinterval (x : Space n) :
        (∫ r in a..c, B (x,r) * φd (x,r)) =
          ∫ r in Icc a c, B (x,r) * φd (x,r) := by
      rw [intervalIntegral.integral_of_le hac.le, ← integral_Icc_eq_integral_Ioc]
    have hGinterval (x : Space n) :
        (∫ r in a..c, R (x,r) * φ (x,r)) =
          ∫ r in Icc a c, R (x,r) * φ (x,r) := by
      rw [intervalIntegral.integral_of_le hac.le, ← integral_Icc_eq_integral_Ioc]
    have hfiber (x : Space n) (hx : (x ∈ D))
        (hRx : Integrable (fun r => R (x,r)) ν)
        (hderivx : (∀ r ∈ Ioo s t, HasDerivAt (fun u => w_h (x,u)) (H_h (x,r)) r) ∧
          ContinuousOn (fun r => H_h (x,r)) (Ioo s t)) :
        (∫ r, B (x,r) * φd (x,r) ∂ν) =
          -(∫ r, R (x,r) * φ (x,r) ∂ν) := by
      have hBderiv (r : ℝ) (hr : r ∈ Ioo s t) :
          HasDerivAt (fun u => B (x,u)) (R (x,r)) r := by
        have hwr := hderivx.1 r hr
        have hθr : HasDerivAt θ (deriv θ r) r :=
          (hθsmooth.differentiable (by norm_num) r).hasDerivAt
        have hNr : HasDerivAt Real.smoothTransition
            (deriv Real.smoothTransition (w_h (x,r))) (w_h (x,r)) := by
          exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
            (by norm_num) (w_h (x,r)) |>.hasDerivAt
        have hNw := hNr.comp r hwr
        have hmul := hθr.mul hNw
        have hRval : R (x,r) = deriv θ r * Real.smoothTransition (w_h (x,r)) +
            θ r * (deriv Real.smoothTransition (w_h (x,r)) * H_h (x,r)) := by
          simp [R, C, Nw, Pi.add_apply, Pi.mul_apply]
          ring
        change HasDerivAt (fun u => θ u * Real.smoothTransition (w_h (x,u))) (R (x,r)) r
        rw [hRval]
        exact hmul
      have hBcontIcc : ContinuousOn (fun r => B (x,r)) (Icc a c) := by
        intro r hr
        have hrst : r ∈ Ioo s t := ⟨lt_of_lt_of_le hsa hr.1,
          lt_of_le_of_lt hr.2 hct⟩
        exact (hBderiv r hrst).continuousAt.continuousWithinAt
      have hBcont : ContinuousOn (fun r => B (x,r)) (uIcc a c) := by
        simpa [uIcc_of_le hac.le] using hBcontIcc
      have hφcontIcc : ContinuousOn (fun r => φ (x,r)) (Icc a c) :=
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hφcont : ContinuousOn (fun r => φ (x,r)) (uIcc a c) := by
        simpa [uIcc_of_le hac.le] using hφcontIcc
      have hφdcont : Continuous (fun r => φd (x,r)) := by
        have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
        exact (hfd.clm_apply continuous_const).comp (continuous_const.prodMk continuous_id)
      have hRintOnSt : IntegrableOn (fun r => R (x,r)) (Ioo s t) volume := hRx
      have hRintOn : IntegrableOn (fun r => R (x,r)) (Icc a c) volume :=
        hRintOnSt.mono_set hIccSub
      have hRinterval : IntervalIntegrable (fun r => R (x,r)) volume a c := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hac.le]
        exact hRintOn
      have hφdinterval : IntervalIntegrable (fun r => φd (x,r)) volume a c :=
        hφdcont.intervalIntegrable a c
      have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hBcont hφcont (fun r hr => by
          have hrac : r ∈ Ioo a c := by
            simpa [min_eq_left hac.le, max_eq_right hac.le] using hr
          exact hBderiv r ⟨lt_trans hsa hrac.1, lt_trans hrac.2 hct⟩)
        (fun r _ => by
          let _ : NormedSpace ℝ ℝ := NormedAlgebra.toNormedSpace ℝ
          have hpath : HasDerivAt (fun u : ℝ => (x,u)) (0, 1) r := by
            exact HasDerivAt.prodMk (hasDerivAt_const r x) (hasDerivAt_id r)
          have hfderiv : HasFDerivAt φ (fderiv ℝ φ (x,r)) (x,r) :=
            (hφ.differentiable (by norm_num) (x,r)).hasFDerivAt
          have := hfderiv.comp_hasDerivAt r hpath
          simpa only [Function.comp_def, φd] using this)
        hRinterval hφdinterval
      have hθa : θ a = 0 := by
        by_contra hneθ
        have hmem : a ∈ tsupport θ :=
          subset_tsupport (f := θ) (Function.mem_support.mpr hneθ)
        exact (lt_irrefl a) (hθac hmem).1
      have hθc : θ c = 0 := by
        by_contra hneθ
        have hmem : c ∈ tsupport θ :=
          subset_tsupport (f := θ) (Function.mem_support.mpr hneθ)
        exact (lt_irrefl c) (hθac hmem).2
      have hBa : B (x,a) = 0 := by simp [B, Nw, hθa]
      have hBc : B (x,c) = 0 := by simp [B, Nw, hθc]
      have hIBP' : (∫ r in a..c, B (x,r) * φd (x,r)) =
          -(∫ r in a..c, R (x,r) * φ (x,r)) := by
        simpa [hBa, hBc] using hIBP
      rw [hFshrink, hGshrink, ← hFinterval, ← hGinterval]
      exact hIBP'
    rw [hμprod, integral_prod _ hFprod, integral_prod _ hGprod]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hRprod.prod_right_ae, hderiv,
      ae_restrict_mem hD.measurableSet] with x hRx hx hxD
    exact hfiber x hxD hRx hx
  have hslicesB : ∀ᵐ r ∂ν, ∃ u : FunctionSpaces.W10pFunction D p.q,
      (fun x => B (x,r)) =ᵐ[FunctionSpaces.spatialMeasure D] u.toFun ∧
      (fun x => V (x,r)) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => HilbertVec.ofVec (u.grad x) := by
    filter_upwards [hZT] with r hr
    rcases hr with ⟨u, hwu, hgu⟩
    obtain ⟨uN, huNval, huNgrad⟩ :=
      PParabolic.FunctionSpaces.Internal.exists_w10p_comp_smooth p u
        Real.smoothTransition.contDiff
        (Real.smoothTransition.zero_of_nonpos (by norm_num : (0 : ℝ) ≤ 0))
        (A := L) (fun r => by
          exact hL r)
    obtain ⟨uB, huBval, huBgrad⟩ :=
      PParabolic.FunctionSpaces.Internal.exists_w10p_smul p (θ r) uN
    refine ⟨uB, ?_, ?_⟩
    · filter_upwards [hwu] with x hx
      simp [B, Nw, huBval, huNval, Real.smoothTransition, hx]
    · filter_upwards [hwu, hgu] with x hxw hxg
      change C (x,r) • g_h (x,r) = HilbertVec.ofVec (uB.grad x)
      change (θ r * deriv Real.smoothTransition (w_h (x,r))) • g_h (x,r) = _
      rw [hxw, hxg]
      rw [huBgrad, huNgrad]
      ext i
      simp [smul_eq_mul, HilbertVec.ofVec]
      ring
  have hBnonnegAE : ∀ᵐ z ∂μ, 0 ≤ B z := Eventually.of_forall hBnonneg
  obtain ⟨a₀, c₀, va, hsa₀, ha₀c₀, hc₀t, hva, hvaconv, hgradconv,
    htimeconv, hpos⟩ :=
    PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation
      p hD hDb s t hst B V R Mθ hMθ hBmem hVmem hRint hBbound hslicesB
      ⟨a, c, hsa, hac, hct, hBsupport⟩ htime

  have hIcc : Icc a₀ c₀ ⊆ Ioo s t := by
    intro r hr
    exact ⟨lt_of_lt_of_le hsa₀ hr.1, lt_of_le_of_lt hr.2 hc₀t⟩
  let f : ℕ → Space n × ℝ → ℝ := fun k z => (1 - χ z) * va k z
  have hfdata (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f k) ∧ HasCompactSupport (f k) := by
    constructor
    · exact (contDiff_const.sub hχsmooth).mul (hva k).1
    · exact ((hva k).2.1).mul_left
  have hfsupport (k : ℕ) : tsupport (f k) ⊆ Q := by
    apply (tsupport_mul_subset_right).trans ((hva k).2.2.1.trans ?_)
    intro z hz
    exact Set.mem_prod.mpr ⟨hz.1, hIcc hz.2⟩
  have hfnn (k : ℕ) (z : Space n × ℝ) : 0 ≤ f k z := by
    dsimp [f]
    exact mul_nonneg (by linarith [(hχ01 z).2]) (hpos hBnonnegAE k z)
  let htest : ℕ → Analysis.smoothTestSubmodule Q := fun k =>
    ⟨f k, ⟨(hfdata k).1, (hfdata k).2, hfsupport k⟩⟩
  have htestmiss (k : ℕ) : Disjoint (tsupport (f k)) K_h := by
    apply Set.disjoint_left.mpr
    intro z hzf hzK
    have hzχ : z ∈ interior (χ ⁻¹' {1}) := hχnear hzK
    have hχinterior (y : Space n × ℝ) (hy : y ∈ interior (χ ⁻¹' {1})) : χ y = 1 := by
      have hpre : y ∈ χ ⁻¹' ({1} : Set ℝ) := interior_subset hy
      exact hpre
    have hsupp : Function.support (f k) ⊆ (interior (χ ⁻¹' {1}))ᶜ := by
      intro y hy
      by_contra hyi
      have hyi' : y ∈ interior (χ ⁻¹' {1}) := by simpa using hyi
      have hχy : χ y = 1 := hχinterior y hyi'
      have hfzero : f k y = 0 := by simp [f, hχy]
      exact (Function.mem_support.mp hy) hfzero
    have hclosed : IsClosed (interior (χ ⁻¹' {1}))ᶜ := isClosed_compl_iff.mpr isOpen_interior
    have hts : tsupport (f k) ⊆ (interior (χ ⁻¹' {1}))ᶜ := closure_minimal hsupp hclosed
    exact hts hzf hzχ

  have hBcut' : ∀ᵐ z ∂μ, (1 - χ z) * B z = B z := by
    filter_upwards [hBcut] with z hz
    by_cases hzχ : z ∈ tsupport χ
    · rw [hz hzχ]
      ring
    · have hχz : χ z = 0 := by
        by_contra hne
        exact hzχ (subset_tsupport (f := χ) (Function.mem_support.mpr hne))
      simp [hχz]
  have hfsLp (k : ℕ) : MemLp (f k) p.q μ :=
    ((hfdata k).1.continuous.memLp_of_hasCompactSupport (hfdata k).2).restrict Q
  have hvalconv : Tendsto (fun k => eLpNorm (f k - B) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvaconv
      (fun _ => zero_le)
    intro k
    have hpoint : ∀ᵐ z ∂μ, ‖(f k - B) z‖ ≤ ‖(va k - B) z‖ := by
      filter_upwards [hBcut'] with z hz
      calc
        ‖(f k - B) z‖ = |f k z - B z| := Real.norm_eq_abs _
        _ = |(1 - χ z) * va k z - (1 - χ z) * B z| := by rw [hz]
        _ = |(1 - χ z) * (va k z - B z)| := by rw [← mul_sub]
        _ ≤ |va k z - B z| := by
          rw [abs_mul]
          have hc : |1 - χ z| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [(hχ01 z).1, (hχ01 z).2]
          calc
            |1 - χ z| * |va k z - B z| ≤ 1 * |va k z - B z| :=
              mul_le_mul_of_nonneg_right hc (abs_nonneg _)
            _ = |va k z - B z| := one_mul _
        _ = ‖(va k - B) z‖ := (Real.norm_eq_abs _).symm
    exact eLpNorm_mono_ae ((hfsLp k).sub hBmem).aestronglyMeasurable hpoint

  have hHtop' : MemLp H_h ⊤ μ := by simpa [Q, μ, s, t] using hHtop
  have hAm' : MemLp A_h p.dual.q μ := by simpa [Q, μ, s, t] using hAm
  let gradf : ℕ → Space n × ℝ → HilbertVec n := fun k z =>
    Equation.LocalEnergy.Weak.testSpatialGradient (f k) z
  have hgradfLp (k : ℕ) : MemLp (gradf k) p.q μ := by
    exact (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hfdata k).1 (hfdata k).2 p.q volume).restrict Q
  have hvalueL1 : Tendsto (fun k => eLpNorm (f k - B) 1 μ) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent
      μ p (fun k z => f k z) B hfsLp hBmem hvalconv
  have hgradconv' : Tendsto (fun k => eLpNorm (gradf k - V) p.q μ) atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates
      p (fun k => ((hgradfLp k).sub hVmem).aestronglyMeasurable) (fun i => by
        let eχ : Space n × ℝ → ℝ := fun z => fderiv ℝ χ z
          (FunctionSpaces.Internal.basisVec i, 0)
        have heχc : Continuous eχ := by
          exact (hχsmooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
        have heχsupp : HasCompactSupport eχ :=
          hχcompact.fderiv_apply ℝ (FunctionSpaces.Internal.basisVec i, 0)
        obtain ⟨Mi₀, hMi₀⟩ := heχsupp.exists_bound_of_continuous heχc
        let Mi := max Mi₀ 0
        have heχbound (z : Space n × ℝ) : |eχ z| ≤ Mi := by
          calc
            |eχ z| = ‖eχ z‖ := Real.norm_eq_abs _
            _ ≤ Mi₀ := hMi₀ z
            _ ≤ Mi := le_max_left _ _
        have hextra : Tendsto (fun k => eLpNorm
            (fun z => eχ z * (va k z - B z)) p.q μ) atTop (𝓝 0) := by
          refine PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
            hvaconv (C := Mi) ?_ (fun k => heχc.aestronglyMeasurable.mul
              ((hva k).1.continuous.aestronglyMeasurable.sub hBmem.aestronglyMeasurable))
          intro k
          filter_upwards with z
          rw [Real.norm_eq_abs]
          calc
            |eχ z * (va k z - B z)| = |eχ z| * |va k z - B z| := abs_mul _ _
            _ ≤ Mi * |va k z - B z| := mul_le_mul_of_nonneg_right (heχbound z) (abs_nonneg _)
        have hcoordinate (k : ℕ) : ∀ᵐ z ∂μ,
            (gradf k z - V z).ofLp i =
              (1 - χ z) * (fderiv ℝ (va k) z (FunctionSpaces.Internal.basisVec i, 0) - V z i) -
                eχ z * (va k z - B z) := by
          filter_upwards [hBcut, hVcut] with z hBz hVz
          have hdf : fderiv ℝ (f k) z (FunctionSpaces.Internal.basisVec i, 0) =
              (1 - χ z) * fderiv ℝ (va k) z (FunctionSpaces.Internal.basisVec i, 0) -
                va k z * eχ z := by
            change fderiv ℝ ((fun y : Space n × ℝ => 1 - χ y) * va k) z
              (FunctionSpaces.Internal.basisVec i, 0) = _
            rw [fderiv_mul ((contDiff_const.sub hχsmooth).differentiable (by norm_num)).differentiableAt
              ((hva k).1.differentiable (by norm_num)).differentiableAt]
            rw [fderiv_const_sub]
            simp [eχ, smul_eq_mul]
            ring
          change fderiv ℝ (f k) z (FunctionSpaces.Internal.basisVec i, 0) - V z i = _
          rw [hdf]
          by_cases hzχ : z ∈ tsupport χ
          · have hBzero := hBz hzχ
            have hVzero := hVz hzχ
            have hVcoord : V z i = 0 := by rw [hVzero]; simp
            rw [hBzero, hVcoord]
            ring
          · have hχz : χ z = 0 := by
              by_contra hne
              exact hzχ (subset_tsupport (f := χ) (Function.mem_support.mpr hne))
            have heχz : eχ z = 0 := by
              dsimp [eχ]
              rw [fderiv_of_notMem_tsupport ℝ hzχ, zero_apply]
            simp [hχz, heχz]
        have hcoordBase := hgradconv i
        have hcoordBound (k : ℕ) :
            eLpNorm (fun z => (gradf k z - V z).ofLp i) p.q μ ≤
              eLpNorm (fun z => (1 - χ z) * (fderiv ℝ (va k) z
                (FunctionSpaces.Internal.basisVec i, 0) - V z i)) p.q μ +
                eLpNorm (fun z => eχ z * (va k z - B z)) p.q μ := by
          rw [eLpNorm_congr_ae (hcoordinate k)]
          exact eLpNorm_sub_le p.q_one_lt.le
        have hcoordBase' : Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (va k) z
            (FunctionSpaces.Internal.basisVec i, 0) - V z i) p.q μ) atTop (𝓝 0) := by
          simpa [μ] using hcoordBase
        have hfactor : Tendsto (fun k => eLpNorm (fun z => (1 - χ z) *
            (fderiv ℝ (va k) z (FunctionSpaces.Internal.basisVec i, 0) - V z i)) p.q μ) atTop (𝓝 0) := by
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcoordBase'
            (fun _ => zero_le)
          intro k
          have hfdcont : Continuous (fun z => fderiv ℝ (va k) z
              (FunctionSpaces.Internal.basisVec i, 0)) :=
            ((hva k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
          have hcoeffcont : Continuous (fun z : Space n × ℝ => 1 - χ z) :=
            continuous_const.sub hχsmooth.continuous
          apply eLpNorm_mono (hcoeffcont.aestronglyMeasurable.mul
            (hfdcont.aestronglyMeasurable.sub (hVmem.eval_piLp i).aestronglyMeasurable))
          intro z
          simp only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs, abs_mul]
          have hc : |1 - χ z| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [(hχ01 z).1, (hχ01 z).2]
          calc
            |1 - χ z| * |fderiv ℝ (va k) z (FunctionSpaces.Internal.basisVec i, 0) - V z i| ≤
                1 * |fderiv ℝ (va k) z (FunctionSpaces.Internal.basisVec i, 0) - V z i| :=
              mul_le_mul_of_nonneg_right hc (abs_nonneg _)
            _ = _ := one_mul _
        have hsum : Tendsto (fun k => eLpNorm (fun z => (1 - χ z) *
            (fderiv ℝ (va k) z (FunctionSpaces.Internal.basisVec i, 0) - V z i)) p.q μ +
              eLpNorm (fun z => eχ z * (va k z - B z)) p.q μ) atTop (𝓝 0) := by
          simpa only [add_zero] using hfactor.add hextra
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
          (fun _ => zero_le) (fun k => hcoordBound k)
    )

  have haction := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_coefficient_test_action_tendsto
    p hHtop' hAm' hBmem hVmem hfsLp hgradfLp hvalconv hgradconv'
  have htestsLE (k : ℕ) :
      (∫ z, H_h z * f k z ∂μ) +
        (∫ z, inner ℝ (A_h z) (gradf k z) ∂μ) ≤ 0 := by
    have hvtest : ((htest k : Analysis.smoothTestSubmodule Q) : Space n × ℝ → ℝ) = f k := by
      rfl
    have hnn : ∀ z, 0 ≤ ((htest k : Analysis.smoothTestSubmodule Q) : Space n × ℝ → ℝ) z := by
      intro z
      rw [hvtest]
      exact hfnn k z
    have hmiss : Disjoint
        (tsupport ((htest k : Analysis.smoothTestSubmodule Q) : Space n × ℝ → ℝ)) K_h := by
      simpa only [hvtest] using htestmiss k
    have hsign := hshift (htest k) hnn hmiss
    simpa [μ, Q, s, t, hvtest] using hsign
  have hlimitLE : (∫ z, H_h z * B z ∂μ) +
      (∫ z, inner ℝ (A_h z) (V z) ∂μ) ≤ 0 := by
    let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hHdual : MemLp H_h p.dual.q μ := hHtop'.mono_exponent le_top
    have htimeInt (k : ℕ) : Integrable (fun z => H_h z * f k z) μ := by
      exact (hHdual.norm.integrable_mul (hfsLp k).norm).mono' (hHdual.aestronglyMeasurable.mul (hfsLp k).aestronglyMeasurable)
        (ae_of_all μ fun z => by
          change |H_h z * f k z| ≤ ‖H_h z‖ * ‖f k z‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
    have hfluxInt (k : ℕ) : Integrable (fun z => inner ℝ (A_h z) (gradf k z)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p hAm' (hgradfLp k)
    have htimeInt0 : Integrable (fun z => H_h z * B z) μ := by
      exact (hHdual.norm.integrable_mul hBmem.norm).mono' (hHdual.aestronglyMeasurable.mul hBmem.aestronglyMeasurable)
        (ae_of_all μ fun z => by
          change |H_h z * B z| ≤ ‖H_h z‖ * ‖B z‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
    have hfluxInt0 : Integrable (fun z => inner ℝ (A_h z) (V z)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p hAm' hVmem
    have hsumTendsto := haction.2.2.2
    have hsumLE (k : ℕ) : (∫ z, H_h z * f k z + inner ℝ (A_h z) (gradf k z) ∂μ) ≤ 0 := by
      rw [integral_add (htimeInt k) (hfluxInt k)]
      exact htestsLE k
    have hsumLimit := le_of_tendsto hsumTendsto (Eventually.of_forall hsumLE)
    rw [integral_add htimeInt0 hfluxInt0] at hsumLimit
    exact hsumLimit

  --The remaining scalar time pairing is the chain rule for the primitive J.
  --Its proof is kept on the volume product carrier, so no Riesz measure enters.
  have htimeJ : (∫ z, H_h z * B z ∂μ) =
      ∫ z, -PParabolic.Analysis.smoothTransitionPrimitive (w_h z) * deriv θ z.2 ∂μ := by
    let J : ℝ → ℝ := PParabolic.Analysis.smoothTransitionPrimitive
    have hJd (r : ℝ) : HasDerivAt J (Real.smoothTransition r) r :=
      PParabolic.Analysis.hasDerivAt_smoothTransitionPrimitive r
    have hJlip : LipschitzWith 1 J := by
      apply lipschitzWith_of_nnnorm_deriv_le (fun r => (hJd r).differentiableAt)
      intro r
      rw [(hJd r).deriv]
      have hr : ‖Real.smoothTransition r‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg r)]
        exact Real.smoothTransition.le_one r
      exact_mod_cast hr
    have hJzero : J 0 = 0 := by simp [J, PParabolic.Analysis.smoothTransitionPrimitive]
    have hwtop' : MemLp w_h ⊤ μ := by simpa [Q, μ, s, t] using hwtop
    have hJwTop : MemLp (fun z => J (w_h z)) ⊤ μ := by
      simpa only [Function.comp_def] using hJlip.comp_memLp hJzero hwtop'
    have hJwL1 : MemLp (fun z => J (w_h z)) 1 μ :=
      hJwTop.mono_exponent (by norm_num)
    have hJwInt : Integrable (fun z => J (w_h z)) μ :=
      memLp_one_iff_integrable.mp hJwL1
    have hBInt : Integrable B μ :=
      memLp_one_iff_integrable.mp (hBmem.mono_exponent p.q_one_lt.le)
    have hHBInt : Integrable (fun z => H_h z * B z) μ :=
      hBInt.smul_of_top_right hHtop'
    have hHNwInt : Integrable (fun z => Nw z * H_h z) μ := by
      have h := hNwInt.smul_of_top_right hHtop'
      convert h using 1
      ext z
      simp [mul_comm]
    have hJθInt : Integrable (fun z => J (w_h z) * deriv θ z.2) μ := by
      have h := hJwInt.smul_of_top_right hθdTop
      convert h using 1
      ext z
      simp [mul_comm]
    have hJθnegInt : Integrable (fun z => -(J (w_h z) * deriv θ z.2)) μ := hJθInt.neg
    have hHBprod : Integrable (fun z => H_h z * B z) (μx.prod ν) := hμprod ▸ hHBInt
    have hHNwprod : Integrable (fun z => Nw z * H_h z) (μx.prod ν) := hμprod ▸ hHNwInt
    have hJθnegprod : Integrable (fun z => -(J (w_h z) * deriv θ z.2)) (μx.prod ν) :=
      hμprod ▸ hJθnegInt
    have hθzero (r : ℝ) (hr : r ∉ Icc a c) : θ r = 0 := by
      by_contra hneθ
      have hmem : r ∈ tsupport θ :=
        subset_tsupport (f := θ) (Function.mem_support.mpr hneθ)
      exact hr ⟨(hθac hmem).1.le, (hθac hmem).2.le⟩
    have hderθzero (r : ℝ) (hr : r ∉ Icc a c) : deriv θ r = 0 := by
      apply deriv_of_notMem_tsupport
      intro hrθ
      exact hr ⟨(hθac hrθ).1.le, (hθac hrθ).2.le⟩
    have hIccSub : Icc a c ⊆ Ioo s t := by
      intro r hr
      exact ⟨lt_of_lt_of_le hsa hr.1, lt_of_le_of_lt hr.2 hct⟩
    have hFshrink (x : Space n) :
        (∫ r, H_h (x,r) * B (x,r) ∂ν) =
          ∫ r in Icc a c, H_h (x,r) * B (x,r) := by
      change (∫ r in Ioo s t, H_h (x,r) * B (x,r)) = _
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIccSub
      intro r hr
      simp [B, Nw, hθzero r hr.2]
    have hGshrink (x : Space n) :
        (∫ r, -(J (w_h (x,r)) * deriv θ r) ∂ν) =
          ∫ r in Icc a c, -(J (w_h (x,r)) * deriv θ r) := by
      change (∫ r in Ioo s t, -(J (w_h (x,r)) * deriv θ r)) = _
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIccSub
      intro r hr
      simp [hderθzero r hr.2]
    have hFinterval (x : Space n) :
        (∫ r in a..c, H_h (x,r) * B (x,r)) =
          ∫ r in Icc a c, H_h (x,r) * B (x,r) := by
      rw [intervalIntegral.integral_of_le hac.le, ← integral_Icc_eq_integral_Ioc]
    have hGinterval (x : Space n) :
        (∫ r in a..c, -(J (w_h (x,r)) * deriv θ r)) =
          ∫ r in Icc a c, -(J (w_h (x,r)) * deriv θ r) := by
      rw [intervalIntegral.integral_of_le hac.le, ← integral_Icc_eq_integral_Ioc]
    have hfiber (x : Space n) (hx : x ∈ D)
        (hHBx : Integrable (fun r => H_h (x,r) * B (x,r)) ν)
        (hHNwx : Integrable (fun r => Nw (x,r) * H_h (x,r)) ν)
        (hJθx : Integrable (fun r => -(J (w_h (x,r)) * deriv θ r)) ν)
        (hderivx : (∀ r ∈ Ioo s t,
          HasDerivAt (fun u => w_h (x,u)) (H_h (x,r)) r) ∧
          ContinuousOn (fun r => H_h (x,r)) (Ioo s t)) :
        (∫ r, H_h (x,r) * B (x,r) ∂ν) =
          ∫ r, -(J (w_h (x,r)) * deriv θ r) ∂ν := by
      have hJwderiv (r : ℝ) (hr : r ∈ Ioo s t) :
          HasDerivAt (fun u => J (w_h (x,u)))
            (Real.smoothTransition (w_h (x,r)) * H_h (x,r)) r := by
        exact (hJd (w_h (x,r))).comp r (hderivx.1 r hr)
      have hJwcontIcc : ContinuousOn (fun r => J (w_h (x,r))) (Icc a c) := by
        intro r hr
        have hrst : r ∈ Ioo s t := ⟨lt_of_lt_of_le hsa hr.1,
          lt_of_le_of_lt hr.2 hct⟩
        exact (hJwderiv r hrst).continuousAt.continuousWithinAt
      have hJwcont : ContinuousOn (fun r => J (w_h (x,r))) (uIcc a c) := by
        simpa [uIcc_of_le hac.le] using hJwcontIcc
      have hθcontIcc : ContinuousOn θ (Icc a c) := hθsmooth.continuous.continuousOn
      have hθcont : ContinuousOn θ (uIcc a c) := by
        simpa [uIcc_of_le hac.le] using hθcontIcc
      have hHNwintOnSt : IntegrableOn (fun r => Nw (x,r) * H_h (x,r)) (Ioo s t) volume :=
        hHNwx
      have hHNwintOn : IntegrableOn (fun r => Nw (x,r) * H_h (x,r)) (Icc a c) volume :=
        hHNwintOnSt.mono_set hIccSub
      have hJwderivInterval :
          IntervalIntegrable (fun r => Nw (x,r) * H_h (x,r)) volume a c := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hac.le]
        exact hHNwintOn
      have hθdinterval : IntervalIntegrable (fun r => deriv θ r) volume a c :=
        (hθsmooth.continuous_deriv (by simp)).intervalIntegrable a c
      have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hJwcont hθcont
        (fun r hr => by
          have hrac : r ∈ Ioo a c := by
            simpa [min_eq_left hac.le, max_eq_right hac.le] using hr
          have hrst : r ∈ Ioo s t :=
            ⟨lt_trans hsa hrac.1, lt_trans hrac.2 hct⟩
          simpa [Nw] using hJwderiv r hrst)
        (fun r _ => (hθsmooth.differentiable (by norm_num) r).hasDerivAt)
        hJwderivInterval hθdinterval
      have hθa : θ a = 0 := by
        by_contra hne
        have hmem : a ∈ tsupport θ :=
          subset_tsupport (f := θ) (Function.mem_support.mpr hne)
        exact (lt_irrefl a) (hθac hmem).1
      have hθc : θ c = 0 := by
        by_contra hne
        have hmem : c ∈ tsupport θ :=
          subset_tsupport (f := θ) (Function.mem_support.mpr hne)
        exact (lt_irrefl c) (hθac hmem).2
      have hIBP' : (∫ r in a..c, J (w_h (x,r)) * deriv θ r) =
          -(∫ r in a..c, H_h (x,r) * B (x,r)) := by
        simpa [hθa, hθc, B, Nw, mul_assoc, mul_comm, mul_left_comm] using hIBP
      rw [hFshrink, hGshrink, ← hFinterval, ← hGinterval, intervalIntegral.integral_neg]
      linarith
    simp only [neg_mul]
    rw [hμprod]
    rw [integral_prod _ hHBprod]
    rw [integral_prod _ hJθnegprod]
    apply integral_congr_ae
    filter_upwards [hHBprod.prod_right_ae, hHNwprod.prod_right_ae,
      hJθnegprod.prod_right_ae, hderiv, ae_restrict_mem hD.measurableSet]
      with x hHBx hHNwx hJθx hderivx hxD
    exact hfiber x hxD hHBx hHNwx hJθx hderivx
  rw [htimeJ] at hlimitLE
  simpa [μ, Q, s, t, V, C, neg_mul, inner_smul_right, mul_assoc, mul_comm, mul_left_comm] using hlimitLE


end PParabolic.Equation.LocalEnergy.Weak
end
