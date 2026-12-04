/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SmoothSliceEmbedding
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Comparison.DifferenceEnergy.L2Sections
import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Regularity.Power.JointCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Finite-horizon trace remainder for smooth zero-lateral-trace competitors. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

private theorem smooth_slice_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : ∀ t, tsupport (fun x => v (x, t)) ⊆ D.carrier) :
    ∃ Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1,
      Continuous Z ∧
      ∀ t, Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        (fun x => v (x, t))
        (hv.comp (contDiff_id.prodMk contDiff_const))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
          hcv t)
        (hsv t) := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => v (y, t)) x
  have hGcont : Continuous G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hv.of_le (by norm_num))
  have hGcompact : HasCompactSupport G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcv
  obtain ⟨C, hC⟩ := hGcont.bounded_above_of_compact_support hGcompact
  have hslice (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => v (x, t)) :=
    hv.comp (contDiff_id.prodMk contDiff_const)
  have hsliceC (t : ℝ) : HasCompactSupport (fun x => v (x, t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcv t
  have hsliceS (t : ℝ) : tsupport (fun x => v (x, t)) ⊆ D.carrier := hsv t
  have hg (t : ℝ) : MemLp (g t) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hslice t) (hsliceC t)
  have hbound (t : ℝ) (x : PParabolic.Space n) : ‖g t x‖ ≤ max C 0 := by
    rw [show g t x = G (x, t) from by
      dsimp [g, G]
      exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
        ((hv.differentiable (by simp)) (x, t))]
    exact (hC (x, t)).trans (le_max_left _ _)
  have hcont : ∀ᵐ x ∂μ, Continuous (fun t => g t x) := by
    filter_upwards with x
    convert hGcont.comp (continuous_const.prodMk continuous_id) using 1
    funext t
    dsimp [g, G]
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      ((hv.differentiable (by simp)) (x, t))
  let η : ℝ → PParabolic.FunctionSpaces.GradientLp p D.carrier := fun t => (hg t).toLp (g t)
  have hηcont : Continuous η :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded
      μ p g hg (max C 0) (le_max_right _ _)
      (fun t => Filter.Eventually.of_forall (hbound t)) hcont
  let rangeIso := PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
  have hηmem (t : ℝ) : η t ∈
      PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.mem_gradientRangeSubmodule]
    refine ⟨PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (fun x => v (x, t)) (hslice t) (hsliceC t) (hsliceS t), ?_⟩
    exact PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
      (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (fun x => v (x, t)) (hslice t) (hsliceC t) (hsliceS t)
  let ηrange : ℝ → PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) := fun t =>
    ⟨η t, hηmem t⟩
  let Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => rangeIso.symm (ηrange t)
  have hηrangeCont : Continuous ηrange := continuous_induced_rng.mpr hηcont
  have hZcont : Continuous Z := rangeIso.symm.continuous.comp hηrangeCont
  refine ⟨Z, hZcont, ?_⟩
  intro t
  apply (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_symm_eq_iff
    (ηrange t) _).2
  exact (PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
    (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    (fun x => v (x, t)) (hslice t) (hsliceC t) (hsliceS t)).symm

private def intervalCutoff (a b T δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a + δ) / δ) *
    Real.smoothTransition ((b + δ - t) / δ) *
    Real.smoothTransition ((t - δ / 2) / (δ / 2)) *
    Real.smoothTransition ((T - δ / 2 - t) / (δ / 2))

private theorem interval_cutoff_smooth (a b T δ : ℝ) (_hδ : 0 < δ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun t => intervalCutoff a b T δ t) := by
  unfold intervalCutoff
  fun_prop (disch := norm_num [_hδ.ne'])

private theorem interval_cutoff_range (a b T δ t : ℝ) :
    0 ≤ intervalCutoff a b T δ t ∧
      intervalCutoff a b T δ t ≤ 1 := by
  simp only [intervalCutoff]
  have h₁ : 0 ≤ Real.smoothTransition ((t - a + δ) / δ) ∧
      Real.smoothTransition ((t - a + δ) / δ) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₂ : 0 ≤ Real.smoothTransition ((b + δ - t) / δ) ∧
      Real.smoothTransition ((b + δ - t) / δ) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₃ : 0 ≤ Real.smoothTransition ((t - δ / 2) / (δ / 2)) ∧
      Real.smoothTransition ((t - δ / 2) / (δ / 2)) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₄ : 0 ≤ Real.smoothTransition ((T - δ / 2 - t) / (δ / 2)) ∧
      Real.smoothTransition ((T - δ / 2 - t) / (δ / 2)) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h12 := mul_le_one₀ h₁.2 h₂.1 h₂.2
  have h123 := mul_le_one₀ h12 h₃.1 h₃.2
  constructor
  · exact mul_nonneg (mul_nonneg (mul_nonneg h₁.1 h₂.1) h₃.1) h₄.1
  · exact mul_le_one₀ h123 h₄.1 h₄.2

private theorem interval_cutoff_support (a b T δ : ℝ) (hδ : 0 < δ) :
    Function.support (intervalCutoff a b T δ) ⊆ Set.Icc (δ / 2) (T - δ / 2) := by
  intro t ht
  rw [Function.mem_support] at ht
  constructor
  · by_contra h
    have hlt : t < δ / 2 := not_le.mp h
    have hzero : Real.smoothTransition ((t - δ / 2) / (δ / 2)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact (half_pos hδ).le
    simp [intervalCutoff, hzero] at ht
  · by_contra h
    have hlt : T - δ / 2 < t := not_le.mp h
    have hzero : Real.smoothTransition ((T - δ / 2 - t) / (δ / 2)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact (half_pos hδ).le
    simp [intervalCutoff, hzero] at ht


private theorem interval_cutoff_tsupport (a b T δ : ℝ) (hδ : 0 < δ) :
    tsupport (intervalCutoff a b T δ) ⊆ Set.Icc (δ / 2) (T - δ / 2) := by
  apply closure_minimal (interval_cutoff_support a b T δ hδ)
  exact isClosed_Icc

private def intervalCutoffDelta (T : ℝ) (k : ℕ) : ℝ :=
  T / (4 * ((k : ℝ) + 1))

private theorem interval_cutoff_delta_pos (T : ℝ) (hT : 0 < T) (k : ℕ) :
    0 < intervalCutoffDelta T k := by
  unfold intervalCutoffDelta
  positivity


private theorem interval_cutoff_delta_tendsto (T : ℝ) :
    Tendsto (intervalCutoffDelta T) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hmul := hinv.const_mul (T / 4)
  convert hmul using 1
  · ext k
    simp [intervalCutoffDelta, div_eq_mul_inv]
    ring
  · simp

private theorem interval_cutoff_tendsto_one (a b T t : ℝ)
    (hT : 0 < T) (ht0 : 0 < t) (htT : t < T) (habInside : a < t ∧ t < b) :
    Tendsto (fun k => intervalCutoff a b T
      (intervalCutoffDelta T k) t) atTop (𝓝 1) := by
  have hδ := interval_cutoff_delta_tendsto T
  have hevent : ∀ᶠ k : ℕ in atTop,
      intervalCutoffDelta T k < min t (T - t) :=
    hδ.eventually (Iio_mem_nhds (lt_min ht0 (by linarith)))
  apply tendsto_const_nhds.congr'
  filter_upwards [hevent] with k hk
  have hδpos := interval_cutoff_delta_pos T hT k
  have hδt : intervalCutoffDelta T k < t := lt_of_lt_of_le hk (min_le_left _ _)
  have hδTt : intervalCutoffDelta T k < T - t :=
    lt_of_lt_of_le hk (min_le_right _ _)
  have h₁ : 1 ≤ (t - a + intervalCutoffDelta T k) /
      intervalCutoffDelta T k := by
    rw [le_div_iff₀ hδpos]
    linarith [habInside.1]
  have h₂ : 1 ≤ (b + intervalCutoffDelta T k - t) /
      intervalCutoffDelta T k := by
    rw [le_div_iff₀ hδpos]
    linarith [habInside.2]
  have h₃ : 1 ≤ (t - intervalCutoffDelta T k / 2) /
      (intervalCutoffDelta T k / 2) := by
    rw [le_div_iff₀ (half_pos hδpos)]
    linarith
  have h₄ : 1 ≤ (T - intervalCutoffDelta T k / 2 - t) /
      (intervalCutoffDelta T k / 2) := by
    rw [le_div_iff₀ (half_pos hδpos)]
    linarith
  simp [intervalCutoff, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂,
    Real.smoothTransition.one_of_one_le h₃,
    Real.smoothTransition.one_of_one_le h₄]

private theorem interval_cutoff_tendsto_zero_left (a b T t : ℝ)
    (hT : 0 < T) (hta : t < a) :
    Tendsto (fun k => intervalCutoff a b T
      (intervalCutoffDelta T k) t) atTop (𝓝 0) := by
  have hδ := interval_cutoff_delta_tendsto T
  have hevent : ∀ᶠ k : ℕ in atTop,
      intervalCutoffDelta T k < a - t :=
    hδ.eventually (Iio_mem_nhds (by linarith))
  apply tendsto_const_nhds.congr'
  filter_upwards [hevent] with k hk
  have hδpos := interval_cutoff_delta_pos T hT k
  have hzero : Real.smoothTransition
      ((t - a + intervalCutoffDelta T k) /
        intervalCutoffDelta T k) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le
  simp [intervalCutoff, hzero]

private theorem interval_cutoff_tendsto_zero_right (a b T t : ℝ)
    (hT : 0 < T) (htb : b < t) :
    Tendsto (fun k => intervalCutoff a b T
      (intervalCutoffDelta T k) t) atTop (𝓝 0) := by
  have hδ := interval_cutoff_delta_tendsto T
  have hevent : ∀ᶠ k : ℕ in atTop,
      intervalCutoffDelta T k < t - b :=
    hδ.eventually (Iio_mem_nhds (by linarith))
  apply tendsto_const_nhds.congr'
  filter_upwards [hevent] with k hk
  have hδpos := interval_cutoff_delta_pos T hT k
  have hzero : Real.smoothTransition
      ((b + intervalCutoffDelta T k - t) /
        intervalCutoffDelta T k) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le
  simp [intervalCutoff, hzero]

private theorem finite_cutoff_spatialGradient_le
    {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρ1 : ∀ t, ρ t ≤ 1)
    (x : PParabolic.Space n) (t : ℝ) :
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun z => ρ z.2 * v z) (x, t)‖ ≤
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v (x, t)‖ := by
  have hρd : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => ρ z.2) (x, t) :=
    (hρ.differentiable (by simp)).differentiableAt.comp (x, t) differentiableAt_snd
  have hvd : DifferentiableAt ℝ v (x, t) :=
    (hv.differentiable (by simp)).differentiableAt
  have hρf : fderiv ℝ (fun z : PParabolic.Space n × ℝ => ρ z.2) (x, t) =
      (fderiv ℝ ρ t).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp (x, t) ((hρ.differentiable (by simp)).differentiableAt)
        differentiableAt_snd)
  have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (fun z => ρ z.2 * v z) (x, t) =
      ρ t • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v (x, t) := by
    apply PiLp.ext
    intro i
    unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
    simp only [PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
    change fderiv ℝ ((fun z : PParabolic.Space n × ℝ => ρ z.2) * v)
      (x, t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [fderiv_mul hρd hvd, hρf]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply]
    simp
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 t)

private abbrev finiteTraceGradientEnergy
    {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (T : ℝ) (v : PParabolic.Space n × ℝ → ℝ) : ENNReal :=
  ∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
      (z.1, z.2.val)‖ ^ p.val
    ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T

private abbrev finiteTraceSourceAction
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v) :=
  PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
    (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    0 T v hv hcv

set_option linter.style.haveILetI false in
private theorem finite_trace_cutoff_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ) (hT : 0 < T)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : tsupport v ⊆ D.carrier ×ˢ (Set.univ : Set ℝ))
    (a b δ : ℝ) (hδ : 0 < δ) :
    |∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (z.1, z.2.val) *
        intervalCutoff a b T δ z.2.val * v (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T| ≤
      ‖finiteTraceSourceAction hn p D T v hv hcv‖ *
        (finiteTraceGradientEnergy p D.carrier T v).toReal ^ (1 / p.val) := by
  classical
  let ρ : ℝ → ℝ := intervalCutoff a b T δ
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => ρ z.2 * v z
  have hρsmooth : ContDiff ℝ (∞ : ℕ∞ω) ρ :=
    interval_cutoff_smooth a b T δ hδ
  have hρrange (t : ℝ) : 0 ≤ ρ t ∧ ρ t ≤ 1 := by
    exact interval_cutoff_range a b T δ t
  have hψsmooth : ContDiff ℝ (∞ : ℕ∞ω) ψ := by
    dsimp [ψ, ρ]
    exact (interval_cutoff_smooth a b T δ hδ).comp contDiff_snd |>.mul hv
  have hψcompact : HasCompactSupport ψ := by
    apply hcv.mono'
    intro z hz
    rw [Function.mem_support] at hz
    apply subset_tsupport v
    rw [Function.mem_support]
    intro hvzero
    apply hz
    simp [ψ, hvzero]
  have hρproductSupport : tsupport (fun z : PParabolic.Space n × ℝ => ρ z.2) ⊆
      Set.univ ×ˢ Set.Icc (δ / 2) (T - δ / 2) := by
    intro z hz
    have hz' : z.2 ∈ tsupport ρ :=
      tsupport_comp_subset_preimage ρ continuous_snd hz
    exact ⟨Set.mem_univ _, interval_cutoff_tsupport a b T δ hδ hz'⟩
  have hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioo 0 T := by
    intro z hz
    change z ∈ tsupport ((fun z : PParabolic.Space n × ℝ => ρ z.2) * v) at hz
    have hzv := tsupport_mul_subset_right hz
    have hzρ := tsupport_mul_subset_left hz
    rcases hsv hzv with ⟨hx, _⟩
    have hztime := hρproductSupport hzρ
    have hδhalf : 0 < δ / 2 := half_pos hδ
    exact ⟨hx, ⟨lt_of_lt_of_le hδhalf hztime.2.1,
      lt_of_le_of_lt hztime.2.2 (by linarith [hδ])⟩⟩
  have hψenergy :
      (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T) ≤
      ∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T := by
    apply lintegral_mono
    intro z
    change ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
        (z.1, z.2.val)‖ ^ p.val ≤
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
        (z.1, z.2.val)‖ ^ p.val
    have hgrad := finite_cutoff_spatialGradient_le v hv ρ hρsmooth
      (fun t => (hρrange t).1) (fun t => (hρrange t).2) z.1 z.2.val
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa [ψ] using hgrad) p.pos.le)
  obtain ⟨U, _hU, hEnergy, hAction⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_finite_profile_of_smooth_test (n := n) (hn := hn) (p := p)
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      0 T hT v hv hcv ψ hψsmooth hψcompact hψsupport
  let E := finiteTraceGradientEnergy p D.carrier T v
  have hEfinite : E < ⊤ := by
    let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
    have hGcont : Continuous G :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
        (hv.of_le (by norm_num))
    have hGcompact : HasCompactSupport G :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcv
    obtain ⟨C, hC⟩ := hGcont.bounded_above_of_compact_support hGcompact
    let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
    let M := max C 0
    letI : IsFiniteMeasure μ :=
      PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
        D.geometry.2.2.1 0 T
    have hbound (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T) :
        ‖G (z.1, z.2.val)‖ ≤ M := by
      exact (hC (z.1, z.2.val)).trans (le_max_left _ _)
    have htop :
        (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ENNReal.ofReal (M ^ p.val)
          ∂μ) < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (measure_lt_top μ Set.univ)
    have hEbound : E ≤ ∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ENNReal.ofReal (M ^ p.val) ∂μ := by
      unfold E finiteTraceGradientEnergy
      apply lintegral_mono
      intro z
      change ENNReal.ofReal ‖G (z.1, z.2.val)‖ ^ p.val ≤
        ENNReal.ofReal (M ^ p.val)
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) (hbound z) p.pos.le)
    exact lt_of_le_of_lt hEbound htop
  have hEreal : ‖U‖ ^ p.val ≤ E.toReal := by
    have hmono := ENNReal.toReal_mono hEfinite.ne (hEnergy.trans_le hψenergy)
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg U) p.pos.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg U) _)] at hmono
    exact hmono
  have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  have hUnorm : ‖U‖ ≤ E.toReal ^ (1 / p.val) := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg U)
      (Real.rpow_nonneg hE0 _) p.pos).mp
    calc
      ‖U‖ ^ p.val ≤ E.toReal := hEreal
      _ = (E.toReal ^ (1 / p.val)) ^ p.val := by
        rw [← Real.rpow_mul hE0]
        rw [show (1 / p.val) * p.val = 1 by field_simp [ne_of_gt p.pos],
          Real.rpow_one]
  have hActionBound :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
        (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        0 T v hv hcv U‖ ≤
      ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
        (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        0 T v hv hcv‖ * ‖U‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hparts := PParabolic.FunctionSpaces.Internal.Evolution.finite_integral_by_parts_of_product_support
    (D := D.carrier) 0 T v ψ hv hcv hψsmooth hψcompact
    (tsupport_mul_subset_right.trans hψsupport)
  calc
    _ = |∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
          (z.1, z.2.val) * ψ (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T| := by
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp only [ψ, ρ]
      ring
    _ = |∫ z, v (z.1, z.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T| := by
      rw [hparts]
    _ = ‖finiteTraceSourceAction hn p D T v hv hcv U‖ := by
      rw [hAction, Real.norm_eq_abs]
    _ ≤ ‖finiteTraceSourceAction hn p D T v hv hcv‖ * ‖U‖ := hActionBound
    _ ≤ _ := mul_le_mul_of_nonneg_left hUnorm (norm_nonneg _)

set_option linter.style.haveILetI false in
private theorem finite_trace_interval_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ) (hT : 0 < T)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : tsupport v ⊆ D.carrier ×ˢ (Set.univ : Set ℝ))
    (a b : ℝ) (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : b ≤ T) :
    |∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) z.2.val *
        (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (z.1, z.2.val)) *
        v (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T| ≤
      ‖finiteTraceSourceAction hn p D T v hv hcv‖ *
        (finiteTraceGradientEnergy p D.carrier T v).toReal ^ (1 / p.val) := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
    fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
        (z.1, z.2.val) * v (z.1, z.2.val)
  let bound : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
    fun z => ‖F z‖
  let target : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
    fun z => (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) z.2.val * F z
  haveI : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 0 T
  have hDcont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v) := by
    change Continuous (fun z : PParabolic.Space n × ℝ => fderiv ℝ v z (0, 1))
    exact (hv.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hDcompact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v) := by
    change HasCompactSupport (fun z => fderiv ℝ v z (0, 1))
    exact hcv.fderiv_apply ℝ (0, 1)
  obtain ⟨CD, hCD⟩ := hDcont.bounded_above_of_compact_support hDcompact
  have hVcont : Continuous v := hv.continuous
  obtain ⟨CV, hCV⟩ := hVcont.bounded_above_of_compact_support hcv
  let M : ℝ := max CD 0 * max CV 0
  have hFcont : Continuous F := by
    fun_prop (disch := norm_num)
  have hbound_le (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      bound z ≤ M := by
    dsimp [bound, F, M]
    rw [abs_mul, abs_neg]
    have hdt : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
        (z.1, z.2.val)| ≤ max CD 0 := by
      rw [← Real.norm_eq_abs]
      exact (hCD (z.1, z.2.val)).trans (le_max_left _ _)
    have hvt : |v (z.1, z.2.val)| ≤ max CV 0 := by
      rw [← Real.norm_eq_abs]
      exact (hCV (z.1, z.2.val)).trans (le_max_left _ _)
    exact mul_le_mul hdt hvt (abs_nonneg _) (le_max_right _ _)
  have hbound_norm (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      ‖bound z‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound_le z
  have hboundMem : MemLp bound 1 μ :=
    MemLp.of_bound hFcont.norm.aestronglyMeasurable M (Eventually.of_forall hbound_norm)
  have hboundInt : Integrable bound μ := hboundMem.integrable le_rfl
  have hseqMeas (k : ℕ) : AEStronglyMeasurable
      (fun z => intervalCutoff a b T
        (intervalCutoffDelta T k) z.2.val * F z) μ := by
    have hcont : Continuous (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        intervalCutoff a b T (intervalCutoffDelta T k) z.2.val * F z) := by
      have hcut : Continuous (intervalCutoff a b T
          (intervalCutoffDelta T k)) :=
        (interval_cutoff_smooth a b T
          (intervalCutoffDelta T k)
          (interval_cutoff_delta_pos T hT k)).continuous
      exact (hcut.comp (continuous_subtype_val.comp continuous_snd)).mul hFcont
    exact hcont.aestronglyMeasurable
  have hseqBound (k : ℕ) : ∀ᵐ z ∂μ,
      ‖intervalCutoff a b T
        (intervalCutoffDelta T k) z.2.val * F z‖ ≤ bound z := by
    filter_upwards with z
    rw [norm_mul]
    have hr := interval_cutoff_range a b T
      (intervalCutoffDelta T k) z.2.val
    rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  have htimeNe (c : ℝ) :
      ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂ν, t.val ≠ c := by
    apply ae_iff.mpr
    have hs : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | t.val = c} :=
      (measurableSet_singleton c).preimage measurable_subtype_coe
    rw [show {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | ¬ t.val ≠ c} =
      {t | t.val = c} by ext t; simp]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply 0 T _ hs]
    have himage : (Subtype.val ''
        {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | t.val = c}) ⊆ {c} := by
      rintro x ⟨t, ht, rfl⟩
      exact Set.mem_singleton_iff.mpr ht
    exact measure_mono_null himage (by simp)
  let goodTimes : Set (PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    {z | z.2.val ≠ a ∧ z.2.val ≠ b}
  have hgoodMeas : MeasurableSet goodTimes := by
    dsimp [goodTimes]
    exact ((measurableSet_singleton a).compl.preimage
        (measurable_subtype_coe.comp measurable_snd)).inter
      ((measurableSet_singleton b).compl.preimage
        (measurable_subtype_coe.comp measurable_snd))
  have hgoodAE : ∀ᵐ z ∂μ, z ∈ goodTimes := by
    apply (Measure.ae_prod_iff_ae_ae hgoodMeas).2
    have htimeGood : ∀ᵐ t ∂ν, t.val ≠ a ∧ t.val ≠ b := by
      filter_upwards [htimeNe a, htimeNe b] with t hta htb
      exact ⟨hta, htb⟩
    exact Eventually.of_forall fun x => by
      filter_upwards [htimeGood] with t ht
      exact ht
  have hlimit (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      z.2.val ≠ a → z.2.val ≠ b →
      Tendsto (fun k => intervalCutoff a b T
        (intervalCutoffDelta T k) z.2.val * F z) atTop (𝓝 (target z)) := by
    intro hta htb
    by_cases hI : z.2.val ∈ Set.Icc a b
    · have habInside : a < z.2.val ∧ z.2.val < b := by
        exact ⟨lt_of_le_of_ne hI.1 hta.symm, lt_of_le_of_ne hI.2 htb⟩
      have hcut := interval_cutoff_tendsto_one a b T z.2.val
        hT z.2.property.1 z.2.property.2 habInside
      have hprod := hcut.mul_const (F z)
      have hI' : a ≤ z.2.val ∧ z.2.val ≤ b := by simpa using hI
      simpa [target, Set.indicator, hI'] using hprod
    · have hleft : z.2.val < a ∨ b < z.2.val := by
        by_cases hlt : z.2.val < a
        · exact Or.inl hlt
        · right
          have hle : a ≤ z.2.val := le_of_not_gt hlt
          have hnle : ¬ z.2.val ≤ b := by
            intro hle'
            exact hI ⟨hle, hle'⟩
          exact lt_of_not_ge hnle
      rcases hleft with hleft | hright
      · have hcut := interval_cutoff_tendsto_zero_left a b T z.2.val hT hleft
        have hnot : ¬ (a ≤ z.2.val ∧ z.2.val ≤ b) := by simpa using hI
        simpa [target, Set.indicator, hnot] using hcut.mul_const (F z)
      · have hcut := interval_cutoff_tendsto_zero_right a b T z.2.val hT hright
        have hnot : ¬ (a ≤ z.2.val ∧ z.2.val ≤ b) := by simpa using hI
        simpa [target, Set.indicator, hnot] using hcut.mul_const (F z)
  have hlimitAE : ∀ᵐ z ∂μ, Tendsto (fun k =>
      intervalCutoff a b T
        (intervalCutoffDelta T k) z.2.val * F z) atTop (𝓝 (target z)) := by
    filter_upwards [hgoodAE] with z hz
    exact hlimit z hz.1 hz.2
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    bound hseqMeas hboundInt hseqBound hlimitAE
  have hcutBound (k : ℕ) :
      |∫ z, intervalCutoff a b T
        (intervalCutoffDelta T k) z.2.val * F z ∂μ| ≤
      ‖finiteTraceSourceAction hn p D T v hv hcv‖ *
        (finiteTraceGradientEnergy p D.carrier T v).toReal ^ (1 / p.val) := by
    let δ := intervalCutoffDelta T k
    have hδ := interval_cutoff_delta_pos T hT k
    have hraw := finite_trace_cutoff_pairing hn p D T hT v hv hcv hsv a b δ hδ
    have hEq : (∫ z, intervalCutoff a b T δ z.2.val * F z ∂μ) =
        ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
          (z.1, z.2.val) * intervalCutoff a b T δ z.2.val *
          v (z.1, z.2.val) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      dsimp [F]
      ring
    change |∫ z, intervalCutoff a b T δ z.2.val * F z ∂μ| ≤ _
    rw [hEq]
    exact hraw
  have hlimitNorm : Tendsto (fun k =>
      ‖∫ z, intervalCutoff a b T
        (intervalCutoffDelta T k) z.2.val * F z ∂μ‖) atTop
      (𝓝 ‖∫ z, target z ∂μ‖) := hDCT.norm
  have htargetEq : (∫ z, target z ∂μ) =
      ∫ z, (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) z.2.val *
        (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
          (z.1, z.2.val)) * v (z.1, z.2.val) ∂μ := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [target, F]
    ring
  calc
    _ = ‖∫ z, target z ∂μ‖ := by
      rw [htargetEq, Real.norm_eq_abs]
    _ ≤ _ := le_of_tendsto_of_tendsto' hlimitNorm tendsto_const_nhds
      (fun k => by
        rw [Real.norm_eq_abs]
        exact hcutBound k)

set_option linter.style.haveILetI false in
private theorem finite_trace_slice_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ) (hT : 0 < T)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : tsupport v ⊆ D.carrier ×ˢ (Set.univ : Set ℝ)) :
    ∃ s : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
        (x, s.val)) p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier)).toReal ^ p.val ≤
        T⁻¹ * (finiteTraceGradientEnergy p D.carrier T v).toReal := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
  let μst := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
  let Gst : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T →
      PParabolic.HilbertVec n := fun z => G (z.1, z.2.val)
  let rawEnergy : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
      fun z => ‖Gst z‖ ^ p.val
  have hGcont : Continuous G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hv.of_le (by norm_num))
  have hGcompact : HasCompactSupport G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcv
  obtain ⟨C, hC⟩ := hGcont.bounded_above_of_compact_support hGcompact
  letI : IsFiniteMeasure μst :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 0 T
  have hGstcont : Continuous Gst := by
    exact hGcont.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hGstbound (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      ‖Gst z‖ ≤ max C 0 := (hC (z.1, z.2.val)).trans (le_max_left _ _)
  have hGmem : MemLp Gst p.q μst :=
    MemLp.of_bound hGstcont.aestronglyMeasurable (max C 0)
      (Eventually.of_forall hGstbound)
  have hrawEnergyInt : Integrable rawEnergy μst := by
    have hr := hGmem.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
      ENNReal.ofReal_ne_top
    have hmem : MemLp rawEnergy 1 μst := by
      simpa only [rawEnergy, PParabolic.Exponent.q_toReal] using hr
    exact memLp_one_iff_integrable.mp hmem
  have hErepr : finiteTraceGradientEnergy p D.carrier T v =
      ENNReal.ofReal (∫ z, rawEnergy z ∂μst) := by
    unfold finiteTraceGradientEnergy
    calc
      _ = ∫⁻ z, ENNReal.ofReal (rawEnergy z) ∂μst := by
        congr 1
        funext z
        dsimp [rawEnergy, Gst, G]
        exact (ENNReal.ofReal_rpow_of_nonneg
          (norm_nonneg (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
            (z.1, z.2.val))) p.pos.le)
      _ = ENNReal.ofReal (∫ z, rawEnergy z ∂μst) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrawEnergyInt
          (Eventually.of_forall fun _ => by positivity)).symm
  have htotal0 : 0 ≤ ∫ z, rawEnergy z ∂μst :=
    integral_nonneg fun _ => by positivity
  have hEreal : (finiteTraceGradientEnergy p D.carrier T v).toReal =
      ∫ z, rawEnergy z ∂μst := by
    rw [hErepr, ENNReal.toReal_ofReal htotal0]
  have hFubini :
      ∫ z, rawEnergy z ∂μst =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ∫ x, rawEnergy (x, t) ∂μ ∂ν := by
    change ∫ z, rawEnergy z ∂(μ.prod ν) = _
    exact MeasureTheory.integral_prod_symm rawEnergy hrawEnergyInt
  have hslicesupport (t : ℝ) :
      tsupport (fun x : PParabolic.Space n => v (x, t)) ⊆ D.carrier := by
    intro x hx
    exact (hsv (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
      v t hx)).1
  obtain ⟨Z, hZcont, hZeq⟩ :=
    smooth_slice_path hn p D v hv hcv hslicesupport
  let Zt : PParabolic.FunctionSpaces.Evolution.Time 0 T →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => Z t.val
  let energy : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
    fun t => ‖Zt t‖ ^ p.val
  have henergyCont : Continuous energy := by
    exact (Real.continuous_rpow_const p.pos.le).comp
      ((hZcont.comp continuous_subtype_val).norm)
  have hZsliceNorm (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      ‖Zt t‖ = (eLpNorm (fun x =>
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => v (y, t.val)) x)
          p.q μ).toReal := by
    let φ : PParabolic.Space n → ℝ := fun x => v (x, t.val)
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hv.comp (contDiff_id.prodMk contDiff_const)
    have hcφ : HasCompactSupport φ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        hcv t.val
    have hsφ : tsupport φ ⊆ D.carrier := hslicesupport t.val
    have hgradLp := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
      (D := D.carrier) p hφ hcφ
    calc
      ‖Zt t‖ = ‖(Zt t).gradientLp‖ :=
        PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient _
      _ = ‖PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
            (D := D.carrier) p hφ hcφ |>.toLp
              (PParabolic.FunctionSpaces.smoothSpatialGradient φ)‖ := by
        change ‖(Z t.val).gradientLp‖ = _
        rw [hZeq t.val]
        rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
          (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          φ hφ hcφ hsφ]
      _ = (eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q μ).toReal :=
        Lp.norm_toLp _ hgradLp
  have hsliceEnergy (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      energy t = ∫ x, rawEnergy (x, t) ∂μ := by
    let φ : PParabolic.Space n → ℝ := fun x => v (x, t.val)
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hv.comp (contDiff_id.prodMk contDiff_const)
    have hcφ : HasCompactSupport φ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        hcv t.val
    have hsφ : tsupport φ ⊆ D.carrier := hslicesupport t.val
    have hgradLp := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
      (D := D.carrier) p hφ hcφ
    have hgradientEq (x : PParabolic.Space n) :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v (x, t.val) =
          PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
      exact (PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
        ((hv.differentiable (by simp)) (x, t.val))).symm
    have hLpPower := PParabolic.Analysis.Internal.lp_norm_rpow_integral p
      (hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ))
    have hLpIntegral :
        ‖hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)‖ ^ p.val =
          ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val ∂μ := by
      calc
        _ = ∫ x, ‖(hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) :
            PParabolic.Space n → PParabolic.HilbertVec n) x‖ ^ p.val ∂μ := hLpPower
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hgradLp.coeFn_toLp] with x hx
          rw [hx]
    calc
      energy t = ‖hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)‖ ^ p.val := by
        rw [show energy t = ‖Zt t‖ ^ p.val from rfl, hZsliceNorm t,
          Lp.norm_toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) hgradLp]
      _ = ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val ∂μ :=
        hLpIntegral
      _ = ∫ x, rawEnergy (x, t) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [rawEnergy, Gst, G, φ]
        rw [hgradientEq x]
  have htimeInt : Integrable energy ν := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image hZcont |>.isBounded.exists_norm_le
    have hbound (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
        ‖energy t‖ ≤ (max B 0) ^ p.val := by
      have hz : ‖Z t.val‖ ≤ max B 0 := by
        apply (hB (Z t.val) ?_).trans (le_max_left _ _)
        exact ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩, rfl⟩
      have he0 : 0 ≤ energy t := by
        dsimp [energy]
        exact Real.rpow_nonneg (norm_nonneg _) _
      rw [Real.norm_of_nonneg he0]
      dsimp [energy, Zt]
      exact Real.rpow_le_rpow (norm_nonneg _) hz p.pos.le
    have hmem : MemLp energy 1 ν :=
      MemLp.of_bound henergyCont.aestronglyMeasurable ((max B 0) ^ p.val)
        (Eventually.of_forall hbound)
    exact memLp_one_iff_integrable.mp hmem
  have htimeEnergyEq :
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, energy t ∂ν =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ∫ x, rawEnergy (x, t) ∂μ ∂ν := by
    apply integral_congr_ae
    filter_upwards with t
    exact hsliceEnergy t
  have hsliceAvgMeasure : ν ≠ 0 := by
    intro hzero
    have hνuniv : ν Set.univ ≠ 0 := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,
        Real.volume_Ioo]
      simpa using (ENNReal.ofReal_pos.mpr hT).ne'
    exact hνuniv (by rw [hzero]; rfl)
  obtain ⟨s, hsavg⟩ := exists_le_average hsliceAvgMeasure htimeInt
  rw [average_eq, smul_eq_mul] at hsavg
  have hνreal : ν.real Set.univ = T := by
    rw [Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hT).le]
    ring
  rw [hνreal] at hsavg
  have hsBound : energy s ≤ T⁻¹ *
      (finiteTraceGradientEnergy p D.carrier T v).toReal := by
    calc
      energy s ≤ T⁻¹ * (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          energy t ∂ν) := hsavg
      _ = T⁻¹ * (finiteTraceGradientEnergy p D.carrier T v).toReal := by
        rw [htimeEnergyEq, ← hFubini, ← hEreal]
  have hgradEq (x : PParabolic.Space n) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v (x, s.val) =
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => v (y, s.val)) x := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      ((hv.differentiable (by simp)) (x, s.val))).symm
  have hgradNorm :
      eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
        (x, s.val)) p.q μ =
      eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient
        (fun y => v (y, s.val)) x) p.q μ := by
    apply eLpNorm_congr_ae
    exact Eventually.of_forall hgradEq
  have henergyEq : energy s =
      (eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
        (x, s.val)) p.q μ).toReal ^ p.val := by
    calc
      energy s = ‖Zt s‖ ^ p.val := rfl
      _ = (eLpNorm (fun x =>
          PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => v (y, s.val)) x)
          p.q μ).toReal ^ p.val := by rw [hZsliceNorm s]
      _ = _ := by rw [hgradNorm]
  exact ⟨s, henergyEq.symm ▸ hsBound⟩

set_option linter.style.haveILetI false in
private theorem finite_trace_slice_energy_integrable
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v) (t : ℝ) :
    Integrable (fun x : PParabolic.Space n => v (x, t) ^ 2)
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  let φ : PParabolic.Space n → ℝ := fun x => v (x, t)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hv.comp (contDiff_id.prodMk contDiff_const)
  have hcφ : HasCompactSupport φ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
      hcv t
  have hsqcont : Continuous (fun x => φ x * φ x) := hφ.continuous.mul hφ.continuous
  have hsqcompact : HasCompactSupport (fun x => φ x * φ x) := hcφ.mul_right
  simpa [φ, pow_two] using hsqcont.integrable_of_hasCompactSupport hsqcompact

set_option linter.style.haveILetI false in
private theorem finite_trace_energy_increment
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (_hT : 0 < T) (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ x, v (x, b) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) -
      ∫ x, v (x, a) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
      -2 * ∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) z.2.val *
          (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
            (z.1, z.2.val)) * v (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
  let μst := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
    fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
      (z.1, z.2.val) * v (z.1, z.2.val)
  let S : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    {z | z.2.val ∈ Set.Icc a b}
  let H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
    fun z => (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) z.2.val * F z
  haveI : IsFiniteMeasure μst :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 0 T
  have hDcont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v) := by
    change Continuous (fun z : PParabolic.Space n × ℝ => fderiv ℝ v z (0, 1))
    exact (hv.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hDcompact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v) := by
    change HasCompactSupport (fun z => fderiv ℝ v z (0, 1))
    exact hcv.fderiv_apply ℝ (0, 1)
  obtain ⟨CD, hCD⟩ := hDcont.bounded_above_of_compact_support hDcompact
  obtain ⟨CV, hCV⟩ := hv.continuous.bounded_above_of_compact_support hcv
  let M : ℝ := max CD 0 * max CV 0
  have hFcont : Continuous F := by fun_prop (disch := norm_num)
  have hFbound (z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T) : ‖F z‖ ≤ M := by
    dsimp [F, M]
    rw [abs_mul, abs_neg]
    exact mul_le_mul
      ((hCD (z.1, z.2.val)).trans (le_max_left _ _))
      ((hCV (z.1, z.2.val)).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hFmem : MemLp F 1 μst :=
    MemLp.of_bound hFcont.aestronglyMeasurable M
      (Eventually.of_forall fun z => hFbound z)
  have hFint : Integrable F μst := hFmem.integrable le_rfl
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_Icc.preimage
      (measurable_subtype_coe.comp measurable_snd)
  have hHEq (z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      H z = S.indicator F z := by
    by_cases hz : z.2.val ∈ Set.Icc a b
    · dsimp [H, S, Set.indicator]
      simp [hz]
    · dsimp [H, S, Set.indicator]
      simp [hz]
  have hHint : Integrable H μst :=
    (hFint.indicator hSmeas).congr
      (Eventually.of_forall fun z => (hHEq z).symm)
  have hHprod :
      (∫ z, H z ∂μst) = ∫ x, ∫ t, H (x, t) ∂ν ∂μ := by
    change (∫ z, H z ∂μ.prod ν) = _
    exact MeasureTheory.integral_prod H hHint
  let s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := ⟨a, ha, le_trans hab hb⟩
  let t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := ⟨b, le_trans ha hab, hb⟩
  have hst : s.val ≤ t.val := hab
  have hslicemeas :=
    PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t
  have htimeNe (c : ℝ) : ∀ᵐ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂ν,
      τ.val ≠ c := by
    apply ae_iff.mpr
    have hs : MeasurableSet {τ : PParabolic.FunctionSpaces.Evolution.Time 0 T | τ.val = c} :=
      (measurableSet_singleton c).preimage measurable_subtype_coe
    rw [show {τ : PParabolic.FunctionSpaces.Evolution.Time 0 T | ¬ τ.val ≠ c} =
      {τ | τ.val = c} by ext τ; simp]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply 0 T _ hs]
    have himage : (Subtype.val ''
        {τ : PParabolic.FunctionSpaces.Evolution.Time 0 T | τ.val = c}) ⊆ {c} := by
      rintro x ⟨τ, hτ, rfl⟩
      exact Set.mem_singleton_iff.mpr hτ
    exact measure_mono_null himage (by simp)
  have hinner (x : PParabolic.Space n) :
      (∫ τ, H (x, τ) ∂ν) =
        ∫ r in a..b, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r) * v (x, r) := by
    have hAE : (fun τ => H (x, τ)) =ᵐ[ν]
        fun τ => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator
          (fun τ => F (x, τ)) τ := by
      filter_upwards [htimeNe a] with τ hτa
      have hiff : τ.val ∈ Set.Icc a b ↔
          τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t := by
        change a ≤ τ.val ∧ τ.val ≤ b ↔ a < τ.val ∧ τ.val ≤ b
        constructor
        · rintro ⟨hle, hge⟩
          exact ⟨lt_of_le_of_ne hle hτa.symm, hge⟩
        · rintro ⟨hlt, hge⟩
          exact ⟨hlt.le, hge⟩
      dsimp [H]
      simp only [Set.indicator]
      change (if τ.val ∈ Set.Icc a b then 1 else 0) * F (x, τ) =
        (if τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t then
          F (x, τ) else 0)
      by_cases hI : τ.val ∈ Set.Icc a b
      · have hslice := hiff.mp hI
        simp [hI, hslice]
      · have hnslice : τ ∉ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t :=
          fun hs => hI (hiff.mpr hs)
        simp [hI, hnslice]
    rw [integral_congr_ae hAE]
    rw [integral_indicator hslicemeas]
    change (∫ τ, F (x, τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = _
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral
      s t hst (fun r => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r) * v (x, r))]
  have hEnergyFTC (x : PParabolic.Space n) :
      ∫ r in a..b, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r) *
        v (x, r) = -((v (x, b) ^ 2 - v (x, a) ^ 2) / 2) := by
    let q : ℝ → ℝ := fun r => v (x, r) ^ 2
    have hq : ContDiff ℝ (∞ : ℕ∞ω) q :=
      (hv.comp (contDiff_const.prodMk contDiff_id)).pow 2
    have hderiv (r : ℝ) : HasDerivAt q
        (2 * v (x, r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r)) r := by
      have hsection := PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section
        hv x r
      have hvSection : ContDiff ℝ (∞ : ℕ∞ω) (fun y => v (x, y)) :=
        hv.comp (contDiff_const.prodMk contDiff_id)
      have hsec := (hvSection.differentiable (by simp) r).hasDerivAt
      have hsec' : HasDerivAt (fun y => v (x, y))
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r)) r := by
        rw [hsection]
        exact hsec
      have hpow := hsec'.pow 2
      have hqfun : (fun y => v (x, y) ^ 2) = (fun y => v (x, y)) ^ 2 := by
        funext y
        rfl
      change HasDerivAt (fun y => v (x, y) ^ 2) _ _
      rw [hqfun]
      simpa [Nat.cast_ofNat, Nat.reduceSub] using hpow
    have hcont : Continuous (fun r =>
        2 * v (x, r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r)) := by
      fun_prop (disch := norm_num)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hderiv r) (hcont.intervalIntegrable a b)
    have hFTC' : ∫ r in a..b,
        2 * v (x, r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r) =
        v (x, b) ^ 2 - v (x, a) ^ 2 := by
      simpa [q] using hFTC
    have hmult : ∫ r in a..b, (-(1 / 2 : ℝ)) *
        (2 * v (x, r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r)) =
        -(1 / 2 : ℝ) * (v (x, b) ^ 2 - v (x, a) ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun z : ℝ => (-(1 / 2 : ℝ)) * z) hFTC'
    have hfun : (fun r => (-(1 / 2 : ℝ)) *
        (2 * v (x, r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r))) =
        fun r => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v (x, r) * v (x, r) := by
      funext r
      ring
    rw [hfun] at hmult
    convert hmult using 1
    ring
  have hIntEnergy := finite_trace_slice_energy_integrable D v hv hcv b
  have hIntEnergyA := finite_trace_slice_energy_integrable D v hv hcv a
  calc
    _ = ∫ x, (v (x, b) ^ 2 - v (x, a) ^ 2) ∂μ := by
      rw [integral_sub hIntEnergy hIntEnergyA]
    _ = ∫ x, (-2) * (∫ τ, H (x, τ) ∂ν) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change v (x, b) ^ 2 - v (x, a) ^ 2 =
          -2 * (∫ τ, H (x, τ) ∂ν)
        rw [hinner x, hEnergyFTC x]
        ring
    _ = -2 * ∫ x, ∫ τ, H (x, τ) ∂ν ∂μ := by
      rw [integral_const_mul]
    _ = -2 * ∫ z, H z ∂μst := by rw [hHprod]
    _ = _ := by
      apply congrArg (fun r : ℝ => -2 * r)
      apply integral_congr_ae
      filter_upwards with z
      simp [H, F]
      ring

private theorem finite_trace_slice_power_bound
    (p : PParabolic.Exponent) (hp : 2 < p.val) (T G A : ℝ)
    (hT : 0 < T) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hgrad : A ^ p.val ≤ T⁻¹ * G) :
    A ^ 2 ≤ T ^ (-(2 / p.val)) * G ^ (2 / p.val) := by
  have hexp : 0 < 2 / p.val := div_pos (by norm_num) p.pos
  have hprod : 0 ≤ T⁻¹ * G := mul_nonneg (inv_nonneg.mpr hT.le) hG
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hgrad hexp.le
  have hleft : (A ^ p.val) ^ (2 / p.val) = A ^ 2 := by
    rw [← Real.rpow_mul hA]
    have he : p.val * (2 / p.val) = 2 := by field_simp [p.pos.ne']
    rw [he]
    norm_num [Real.rpow_natCast]
  have hright : (T⁻¹ * G) ^ (2 / p.val) =
      T ^ (-(2 / p.val)) * G ^ (2 / p.val) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hT.le) hG,
      Real.inv_rpow hT.le]
    rw [← Real.rpow_neg hT.le]
  rw [hleft, hright] at hpow
  exact hpow

private theorem finite_trace_young_bound
    (p : PParabolic.Exponent) (G N : ℝ) (hG : 0 ≤ G) (hN : 0 ≤ N) :
    2 * N * G ^ (1 / p.val) ≤
      2 ^ p.dual.val * (G + N ^ p.dual.val) := by
  let q : ℝ := p.dual.val
  have hq : 1 < q := p.dual.one_lt
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hA : (G ^ (1 / p.val)) ^ p.val = G := by
    rw [← Real.rpow_mul hG]
    have he : (1 / p.val) * p.val = 1 := by field_simp [p.pos.ne']
    rw [he, Real.rpow_one]
  have hB : (2 * N) ^ q = 2 ^ q * N ^ q :=
    Real.mul_rpow (by norm_num) hN
  have hcoeffPow : p.val ^ (-(q / p.val)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos p.one_lt.le
      (neg_nonpos.mpr (div_nonneg hq0.le p.pos.le))
  have hcoeff : 0 ≤ p.val ^ (-(q / p.val)) / q ∧
      p.val ^ (-(q / p.val)) / q ≤ 1 := by
    constructor
    · exact div_nonneg (Real.rpow_nonneg (le_trans zero_le_one p.one_lt.le) _) hq0.le
    · exact (div_le_one hq0).2 (hcoeffPow.trans (le_of_lt hq))
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
    p.val q 1 (G ^ (1 / p.val)) (2 * N) p.real_holder_conjugate
    (by norm_num) (Real.rpow_nonneg hG _) (mul_nonneg (by norm_num) hN)
  have hy' : G ^ (1 / p.val) * (2 * N) ≤ G +
      (p.val ^ (-(q / p.val)) / q) * (2 ^ q * N ^ q) := by
    have hy0 := hy
    rw [one_mul, hA, hB] at hy0
    have hcoeffEq : (p.val * 1) ^ (-q / p.val) / q =
        p.val ^ (-(q / p.val)) / q := by
      rw [mul_one]
      congr 1
      rw [neg_div]
    rw [hcoeffEq] at hy0
    exact hy0
  have h2q : 1 ≤ (2 : ℝ) ^ q := Real.one_le_rpow (by norm_num) hq0.le
  have hfactor : 0 ≤ (2 : ℝ) ^ q * N ^ q :=
    mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
      (Real.rpow_nonneg hN q)
  calc
    _ = G ^ (1 / p.val) * (2 * N) := by
      rw [mul_comm (2 * N) (G ^ (1 / p.val))]
    _ ≤ G + (p.val ^ (-(q / p.val)) / q) * (2 ^ q * N ^ q) := hy'
    _ ≤ G + 2 ^ q * N ^ q := by
      calc
        G + (p.val ^ (-(q / p.val)) / q) * (2 ^ q * N ^ q) =
            (p.val ^ (-(q / p.val)) / q) * (2 ^ q * N ^ q) + G := by
          rw [add_comm]
        _ ≤ 2 ^ q * N ^ q + G := by
          calc
            _ ≤ 1 * (2 ^ q * N ^ q) + G :=
              add_le_add_left
                (mul_le_mul_of_nonneg_right hcoeff.2 hfactor) G
            _ = 2 ^ q * N ^ q + G := by rw [one_mul]
        _ = G + 2 ^ q * N ^ q := by rw [add_comm]
    _ ≤ 2 ^ q * G + 2 ^ q * N ^ q := by
      calc
        G + 2 ^ q * N ^ q = 1 * G + 2 ^ q * N ^ q := by rw [one_mul]
        _ ≤ 2 ^ q * G + 2 ^ q * N ^ q :=
          add_le_add_left
            (show (1 : ℝ) * G ≤ (2 : ℝ) ^ q * G from
              mul_le_mul_of_nonneg_right h2q hG)
            (2 ^ q * N ^ q)
    _ = 2 ^ p.dual.val * (G + N ^ p.dual.val) := by
      dsimp [q]
      rw [mul_add]


/-- AKP: the literal
finite-horizon variational cost, using the same gradient and smooth-source
dual norms as the variational capacity. -/
noncomputable def finiteTraceCost
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v) : ℝ :=
  (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
    ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
        (z.1, z.2.val)‖ ^ p.val
    ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T).toReal +
    ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      0 T v hv hcv‖ ^ p.dual.val

set_option linter.style.haveILetI false in
/-- AKP: one spatial
constant, fixed before the horizon and competitor, and the finite-horizon
source cost control every closed-time slice of each smooth competitor. -/
theorem slice_energy_le_finiteTraceCost_add_remainder
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧
      ∀ (T : ℝ) (_hT : 0 < T)
        (v : PParabolic.Space n × ℝ → ℝ)
        (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
        (_hsv : tsupport v ⊆ D.carrier ×ˢ (Set.univ : Set ℝ)),
        ∀ t : Set.Icc (0 : ℝ) T,
          (∫ x, v (x, t.1) ^ 2
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
            (2 : ℝ) ^ p.dual.val *
                finiteTraceCost hn p D T v hv hcv +
              C_D ^ 2 * T ^ (-(2 / p.val)) *
                (finiteTraceCost hn p D T v hv hcv) ^ (2 / p.val) := by
  classical
  obtain ⟨C_D, hCD, hEmbed⟩ := PParabolic.FunctionSpaces.Internal.exists_smooth_slice_L2_le_gradient hn p hp D
  refine ⟨C_D, hCD, ?_⟩
  intro T hT v hv hcv hsv t
  obtain ⟨s, hsGrad⟩ := finite_trace_slice_bound hn p D T hT v hv hcv hsv
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let φ : PParabolic.Space n → ℝ := fun x => v (x, s.val)
  let G : ℝ := (finiteTraceGradientEnergy p D.carrier T v).toReal
  let N : ℝ := ‖finiteTraceSourceAction hn p D T v hv hcv‖
  let W : ℝ := finiteTraceCost hn p D T v hv hcv
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := norm_nonneg _
  have hWrepr : W = G + N ^ p.dual.val := by
    dsimp [W, G, N, finiteTraceCost,
      finiteTraceGradientEnergy, finiteTraceSourceAction]
  have hW : 0 ≤ W := by rw [hWrepr]; positivity
  have hGleW : G ≤ W := by rw [hWrepr]; nlinarith [Real.rpow_nonneg hN p.dual.val]
  have hWpower : G ^ (2 / p.val) ≤ W ^ (2 / p.val) :=
    Real.rpow_le_rpow hG hGleW (div_nonneg (by norm_num) p.pos.le)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hv.comp (contDiff_id.prodMk contDiff_const)
  have hcφ : HasCompactSupport φ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
      hcv s.val
  have hsφ : tsupport φ ⊆ D.carrier := by
    intro x hx
    exact (hsv (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
      v s.val hx)).1
  haveI : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hL2 : MemLp φ 2 μ :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D.carrier
  have hL2normsq :
      (eLpNorm φ 2 μ).toReal ^ 2 = ∫ x, φ x ^ 2 ∂μ := by
    have hnormsq : ‖hL2.toLp φ‖ ^ 2 = ∫ x, φ x ^ 2 ∂μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (PParabolic.Comparison.Internal.norm_sq_toLp_two μ hL2)
    rw [← Lp.norm_toLp φ hL2]
    exact hnormsq
  have hgradEq :
      (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
        (fun i => (fderiv ℝ φ x)
          (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q μ) =
      eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
        (x, s.val)) p.q μ := by
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun x => by
      change PParabolic.FunctionSpaces.smoothSpatialGradient φ x = _
      exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
        ((hv.differentiable (by simp)) (x, s.val))
  have hEmbedSlice := hEmbed φ hφ hcφ hsφ
  rw [hgradEq] at hEmbedSlice
  let A : ℝ := (eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
      (x, s.val)) p.q μ).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hL2bound : (eLpNorm φ 2 μ).toReal ≤ C_D * A := by
    simpa [A] using hEmbedSlice
  have hL2boundSq : (eLpNorm φ 2 μ).toReal ^ 2 ≤ C_D ^ 2 * A ^ 2 := by
    have hprod : 0 ≤ C_D * A := mul_nonneg hCD hA
    have hsum : 0 ≤ C_D * A + (eLpNorm φ 2 μ).toReal :=
      add_nonneg hprod ENNReal.toReal_nonneg
    have hsq := mul_nonneg (sub_nonneg.mpr hL2bound) hsum
    nlinarith [hsq]
  have hAsq : A ^ 2 ≤ T ^ (-(2 / p.val)) * G ^ (2 / p.val) :=
    finite_trace_slice_power_bound p hp T G A hT hG hA hsGrad
  have hEs :
      (∫ x, v (x, s.val) ^ 2 ∂μ) ≤
        C_D ^ 2 * T ^ (-(2 / p.val)) * W ^ (2 / p.val) := by
    have hCoef : 0 ≤ C_D ^ 2 * T ^ (-(2 / p.val)) := by positivity
    calc
      _ = (eLpNorm φ 2 μ).toReal ^ 2 := by
        rw [← hL2normsq]
      _ ≤ C_D ^ 2 * A ^ 2 := hL2boundSq
      _ ≤ C_D ^ 2 * (T ^ (-(2 / p.val)) * G ^ (2 / p.val)) :=
        mul_le_mul_of_nonneg_left hAsq (sq_nonneg C_D)
      _ = C_D ^ 2 * T ^ (-(2 / p.val)) * G ^ (2 / p.val) := by ring
      _ ≤ C_D ^ 2 * T ^ (-(2 / p.val)) * W ^ (2 / p.val) :=
        mul_le_mul_of_nonneg_left hWpower hCoef
  have hYoung := finite_trace_young_bound p G N hG hN
  have hYoungCost : 2 * N * G ^ (1 / p.val) ≤ (2 : ℝ) ^ p.dual.val * W := by
    rw [hWrepr]
    exact hYoung
  let sliceEnergy (r : ℝ) : ℝ :=
    ∫ x, v (x, r) ^ 2 ∂μ
  let pairing (a b : ℝ) : ℝ :=
    ∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) z.2.val *
        (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v
          (z.1, z.2.val)) * v (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
  have hTrace : abs (sliceEnergy t.1 - sliceEnergy s.val) ≤
      2 * N * G ^ (1 / p.val) := by
    by_cases hst : s.val ≤ t.val
    · have hpair := finite_trace_interval_pairing hn p hp D T hT v hv hcv hsv
        s.val t.val s.property.1.le hst t.property.2
      have hinc := finite_trace_energy_increment D T hT v hv hcv
        s.val t.val s.property.1.le hst t.property.2
      have hinc' : sliceEnergy t.val - sliceEnergy s.val = -2 * pairing s.val t.val := by
        simpa [sliceEnergy, pairing, μ] using hinc
      have hpair' : abs (pairing s.val t.val) ≤ N * G ^ (1 / p.val) := by
        simpa [pairing, G, N, finiteTraceGradientEnergy,
          finiteTraceSourceAction] using hpair
      rw [hinc']
      calc
        abs ((-2 : ℝ) * pairing s.val t.val) =
            2 * abs (pairing s.val t.val) := by
          rw [abs_mul]
          norm_num
        _ ≤ 2 * (N * G ^ (1 / p.val)) :=
          mul_le_mul_of_nonneg_left hpair' (by norm_num)
        _ = 2 * N * G ^ (1 / p.val) := by ring
    · have hts : t.val ≤ s.val := le_of_not_ge hst
      have hpair := finite_trace_interval_pairing hn p hp D T hT v hv hcv hsv
        t.val s.val t.property.1 hts s.property.2.le
      have hinc := finite_trace_energy_increment D T hT v hv hcv
        t.val s.val t.property.1 hts s.property.2.le
      have hinc' : sliceEnergy s.val - sliceEnergy t.val = -2 * pairing t.val s.val := by
        simpa [sliceEnergy, pairing, μ] using hinc
      have hpair' : abs (pairing t.val s.val) ≤ N * G ^ (1 / p.val) := by
        simpa [pairing, G, N, finiteTraceGradientEnergy,
          finiteTraceSourceAction] using hpair
      rw [abs_sub_comm, hinc']
      calc
        abs ((-2 : ℝ) * pairing t.val s.val) =
            2 * abs (pairing t.val s.val) := by
          rw [abs_mul]
          norm_num
        _ ≤ 2 * (N * G ^ (1 / p.val)) :=
          mul_le_mul_of_nonneg_left hpair' (by norm_num)
        _ = 2 * N * G ^ (1 / p.val) := by ring
  have hEnergyAt : sliceEnergy t.val ≤ sliceEnergy s.val +
      2 * N * G ^ (1 / p.val) := by
    have habs : sliceEnergy t.val - sliceEnergy s.val ≤
        |sliceEnergy t.val - sliceEnergy s.val| := le_abs_self _
    linarith [hTrace]
  calc
    _ = sliceEnergy t.val := by rfl
    _ ≤ sliceEnergy s.val + 2 * N * G ^ (1 / p.val) := hEnergyAt
    _ ≤ C_D ^ 2 * T ^ (-(2 / p.val)) * W ^ (2 / p.val) +
          (2 : ℝ) ^ p.dual.val * W := by
      exact add_le_add hEs hYoungCost
    _ = (2 : ℝ) ^ p.dual.val * W +
          C_D ^ 2 * T ^ (-(2 / p.val)) * W ^ (2 / p.val) := by ring


end PParabolic.GeneralReference

end
