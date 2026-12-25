/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.FunctionSpaces.TimeDependent.KernelConvolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Joint continuity of time convolution on spatial sets and the full time line. -/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff Convolution

namespace PParabolic.FunctionSpaces.Evolution

private theorem tendsto_timeKernel_translation_L1 {κ : ℝ → ℝ}
    (hκcont : Continuous κ) (hκcompact : HasCompactSupport κ) (t₀ : ℝ) :
    Tendsto (fun t : ℝ => ∫ s : ℝ, |κ (t-s) - κ (t₀-s)|)
      (𝓝 t₀) (𝓝 0) := by
  have hκint : Integrable κ := hκcont.integrable_of_hasCompactSupport hκcompact
  let hκLp : MemLp κ (1 : ℝ≥0∞) volume := memLp_one_iff_integrable.mpr hκint
  let φ : ℝ → C(ℝ, ℝ) := fun t => ContinuousMap.const ℝ t - ContinuousMap.id ℝ
  have hφ : ContinuousAt φ t₀ := by
    have hφc : Continuous φ := by
      change Continuous (fun t => ContinuousMap.const ℝ t - ContinuousMap.id ℝ)
      fun_prop
    exact hφc.continuousAt
  let hmp (t : ℝ) : MeasurePreserving (φ t) volume volume := by
    change MeasurePreserving (fun s : ℝ => t - s) volume volume
    exact volume.measurePreserving_sub_left t
  let A : ℝ → Lp ℝ (1 : ℝ≥0∞) volume := fun t =>
    Lp.compMeasurePreserving (φ t) (hmp t) (hκLp.toLp κ)
  have hA : ContinuousAt A t₀ := by
    dsimp [A]
    exact ContinuousAt.compMeasurePreservingLp
      (continuousAt_const : ContinuousAt (fun _ : ℝ => hκLp.toLp κ) t₀)
      hφ hmp ENNReal.one_ne_top
  have hdist (t : ℝ) : edist (A t) (A t₀) =
      eLpNorm (fun s : ℝ => κ (t-s) - κ (t₀-s)) 1 volume := by
    dsimp [A]
    rw [Lp.toLp_compMeasurePreserving hκLp (hmp t),
      Lp.toLp_compMeasurePreserving hκLp (hmp t₀), Lp.edist_toLp_toLp]
    congr 1
  have hdistlim : Tendsto (fun t : ℝ => edist (A t) (A t₀)) (𝓝 t₀) (𝓝 0) := by
    have hcont : ContinuousAt (fun q : Lp ℝ (1 : ℝ≥0∞) volume => edist q (A t₀)) (A t₀) := by
      fun_prop
    have hcont' : ContinuousAt (fun t : ℝ => edist (A t) (A t₀)) t₀ := by
      change ContinuousAt ((fun q : Lp ℝ (1 : ℝ≥0∞) volume => edist q (A t₀)) ∘ A) t₀
      exact hcont.comp hA
    simpa using hcont'.tendsto
  have hdiffInt (t : ℝ) : Integrable
      (fun s : ℝ => κ (t-s) - κ (t₀-s)) := by
    have hfirst : Integrable (fun s : ℝ => κ (t-s)) := by
      exact (hκcont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hκcompact.comp_homeomorph (Homeomorph.subLeft t))
    have hsecond : Integrable (fun s : ℝ => κ (t₀-s)) := by
      exact (hκcont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hκcompact.comp_homeomorph (Homeomorph.subLeft t₀))
    exact hfirst.sub hsecond
  have hnorm (t : ℝ) : eLpNorm (fun s : ℝ => κ (t-s) - κ (t₀-s)) 1 volume =
      ENNReal.ofReal (∫ s : ℝ, |κ (t-s) - κ (t₀-s)|) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hdiffInt t).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hdiffInt t)]
    simp only [Real.norm_eq_abs]
  have hlim : Tendsto
      (fun t : ℝ => ENNReal.ofReal (∫ s : ℝ, |κ (t-s) - κ (t₀-s)|))
      (𝓝 t₀) (𝓝 0) := by
    exact hdistlim.congr' (Filter.Eventually.of_forall fun t => (hdist t).trans (hnorm t))
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hlt_eventually := (ENNReal.tendsto_nhds_zero.mp hlim)
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr hε2)
  filter_upwards [hlt_eventually] with t ht
  have hnonneg : 0 ≤ ∫ s : ℝ, |κ (t-s) - κ (t₀-s)| :=
    integral_nonneg fun _ => abs_nonneg _
  have hle : (∫ s : ℝ, |κ (t-s) - κ (t₀-s)|) ≤ ε / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (le_of_lt hε2)).mp ht
  have hlt : (∫ s : ℝ, |κ (t-s) - κ (t₀-s)|) < ε := by
    linarith
  simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hlt

/-- A bounded measurable profile with almost-everywhere continuous spatial
sections becomes jointly continuous after convolution with the standard time
kernel. -/
theorem continuousOn_timeKernelConvolution_of_ae_continuous_spatial
    {n : ℕ} {D : Set (Space n)} {e : {r : ℝ // 0 < r}}
    {f : Space n × ℝ → ℝ}
    (hfmeas : Measurable f) (hfbound : ∀ z, ‖f z‖ ≤ 1)
    (hfsections : ∀ᵐ t ∂(volume : Measure ℝ),
      ContinuousOn (fun x => f (x,t)) D) :
    ContinuousOn (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e) f) (D ×ˢ (Set.univ : Set ℝ)) := by
  let κ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e
  let V := PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e) f
  have hκcont : Continuous κ :=
    (FunctionSpaces.Internal.Evolution.contDiff_timeKernel e).continuous
  have hκcompact : HasCompactSupport κ :=
    FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel e
  have hκint : Integrable κ := hκcont.integrable_of_hasCompactSupport hκcompact
  have hκnormInt : Integrable (fun s => ‖κ s‖) := hκint.norm
  have hfsectionMeas (x : Space n) : Measurable (fun s : ℝ => f (x,s)) :=
    hfmeas.comp (measurable_const.prodMk measurable_id)
  have hconv' (x : Space n) (t : ℝ) : V (x,t) =
      ∫ s : ℝ, κ (t-s) * f (x,s) := by
    dsimp [V, PParabolic.FunctionSpaces.Evolution.timeKernelConvolution, κ]
    simpa only [sub_sub_cancel] using (integral_sub_left_eq_self
        (fun s : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e s * f (x,t-s)) volume t).symm
  have hconvInt (x : Space n) (t : ℝ) :
      Integrable (fun s : ℝ => κ (t-s) * f (x,s)) := by
    have hkcont : Continuous (fun s : ℝ => κ (t-s)) :=
      hκcont.comp (continuous_const.sub continuous_id)
    have hkcompact : HasCompactSupport (fun s : ℝ => κ (t-s)) :=
      hκcompact.comp_homeomorph (Homeomorph.subLeft t)
    have hk : Integrable (fun s : ℝ => κ (t-s)) :=
      hkcont.integrable_of_hasCompactSupport hkcompact
    have hprodmeas : AEStronglyMeasurable (fun s : ℝ => κ (t-s) * f (x,s)) :=
      hkcont.aestronglyMeasurable.mul (hfsectionMeas x).aestronglyMeasurable
    apply hk.norm.mono' hprodmeas
    filter_upwards with s
    rw [norm_mul]
    calc
      ‖κ (t-s)‖ * ‖f (x,s)‖ ≤ ‖κ (t-s)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hfbound (x,s)) (norm_nonneg _)
      _ = ‖κ (t-s)‖ := mul_one _
  have hVdiff (x : Space n) (t t₀ : ℝ) :
      V (x,t) - V (x,t₀) =
        ∫ s : ℝ, (κ (t-s) - κ (t₀-s)) * f (x,s) := by
    rw [hconv' x t, hconv' x t₀]
    rw [← integral_sub (hconvInt x t) (hconvInt x t₀)]
    congr 1
    funext s
    ring
  have hVdiffBound (x : Space n) (t t₀ : ℝ) :
      |V (x,t) - V (x,t₀)| ≤
        ∫ s : ℝ, |κ (t-s) - κ (t₀-s)| := by
    rw [hVdiff]
    have hkernel : Integrable (fun s : ℝ => κ (t-s) - κ (t₀-s)) := by
      have hk1 : Integrable (fun s : ℝ => κ (t-s)) := by
        exact (hκcont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (hκcompact.comp_homeomorph (Homeomorph.subLeft t))
      have hk2 : Integrable (fun s : ℝ => κ (t₀-s)) := by
        exact (hκcont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (hκcompact.comp_homeomorph (Homeomorph.subLeft t₀))
      exact hk1.sub hk2
    have hprod : Integrable (fun s : ℝ =>
        (κ (t-s) - κ (t₀-s)) * f (x,s)) := by
      have hmeas : AEStronglyMeasurable
          (fun s : ℝ => (κ (t-s) - κ (t₀-s)) * f (x,s)) :=
        ((hκcont.comp (continuous_const.sub continuous_id)).sub
          (hκcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          (hfsectionMeas x).aestronglyMeasurable
      apply hkernel.norm.mono' hmeas
      filter_upwards with s
      rw [norm_mul]
      calc
        ‖κ (t-s) - κ (t₀-s)‖ * ‖f (x,s)‖ ≤
            ‖κ (t-s) - κ (t₀-s)‖ * 1 :=
          mul_le_mul_of_nonneg_left (hfbound (x,s)) (norm_nonneg _)
        _ = ‖κ (t-s) - κ (t₀-s)‖ := mul_one _
    have hle : ∫ s : ℝ,
        ‖(κ (t-s) - κ (t₀-s)) * f (x,s)‖ ≤
          ∫ s : ℝ, ‖κ (t-s) - κ (t₀-s)‖ := by
      apply integral_mono_ae hprod.norm hkernel.norm
      filter_upwards with s
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hfbound (x,s))
    calc
      |∫ s : ℝ, (κ (t-s) - κ (t₀-s)) * f (x,s)| =
          ‖∫ s : ℝ, (κ (t-s) - κ (t₀-s)) * f (x,s)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ s : ℝ,
          ‖(κ (t-s) - κ (t₀-s)) * f (x,s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, ‖κ (t-s) - κ (t₀-s)‖ := hle
      _ = ∫ s : ℝ, |κ (t-s) - κ (t₀-s)| := by simp [Real.norm_eq_abs]
  have hVspatial (t : ℝ) : ContinuousOn (fun x : Space n => V (x,t)) D := by
    intro x hx
    have hsectionsShift : ∀ᵐ s ∂(volume : Measure ℝ),
        ContinuousOn (fun y : Space n => f (y,t-s)) D := by
      exact (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hfsections
    have hlim : ∀ᵐ s ∂(volume : Measure ℝ), Tendsto
        (fun y : Space n => κ s * f (y,t-s)) (𝓝[D] x) (𝓝 (κ s * f (x,t-s))) := by
      filter_upwards [hsectionsShift] with s hs
      exact tendsto_const_nhds.mul (hs.continuousWithinAt hx)
    have hmeas : ∀ᶠ y in 𝓝[D] x, AEStronglyMeasurable
        (fun s : ℝ => κ s * f (y,t-s)) := by
      filter_upwards with y
      exact (hκcont.aestronglyMeasurable.mul
        (hfmeas.comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable)
    have hbound : ∀ᶠ y in 𝓝[D] x, ∀ᵐ s ∂(volume : Measure ℝ),
        ‖κ s * f (y,t-s)‖ ≤ ‖κ s‖ := by
      filter_upwards with y
      filter_upwards with s
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hfbound (y,t-s))
    have hDCT := tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖κ s‖) hmeas hbound hκnormInt hlim
    change Tendsto (fun y : Space n => V (y,t)) (𝓝[D] x) (𝓝 (V (x,t)))
    simpa [V, PParabolic.FunctionSpaces.Evolution.timeKernelConvolution, κ] using hDCT
  intro z hz
  rcases z with ⟨x₀,t₀⟩
  simp only [mem_prod, mem_univ, and_true] at hz
  have hL1 := tendsto_timeKernel_translation_L1 (κ := κ) hκcont hκcompact t₀
  change ContinuousWithinAt V (D ×ˢ (Set.univ : Set ℝ)) (x₀,t₀)
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨δx, hδx, hxclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hVspatial t₀ x₀ hz) (ε / 2) hε2
  have hsmall : ∀ᶠ t in 𝓝 t₀,
      ∫ s : ℝ, |κ (t-s) - κ (t₀-s)| < ε / 2 :=
    hL1.eventually (Iio_mem_nhds hε2)
  obtain ⟨δt, hδt, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨min δx δt, lt_min hδx hδt, ?_⟩
  intro y hy hydist
  have hyD : y.1 ∈ D := hy.1
  have hyx : dist y.1 x₀ < δx := by
    exact (lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _)
      (lt_of_lt_of_le hydist (min_le_left _ _)))
  have hyt : dist y.2 t₀ < δt := by
    exact (lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _)
      (lt_of_lt_of_le hydist (min_le_right _ _)))
  have hnear := hxclose hyD hyx
  have htime : y.2 ∈ Metric.ball t₀ δt := Metric.mem_ball.mpr hyt
  have hsmall' := hball htime
  have hvar : |V (y.1,y.2) - V (y.1,t₀)| < ε / 2 :=
    (hVdiffBound y.1 y.2 t₀).trans_lt hsmall'
  have hdist1 : dist (V (y.1,y.2)) (V (y.1,t₀)) < ε / 2 := by
    simpa [Real.dist_eq] using hvar
  have hdist2 : dist (V (y.1,t₀)) (V (x₀,t₀)) < ε / 2 := hnear
  have hsum := dist_triangle (V (y.1,y.2)) (V (y.1,t₀)) (V (x₀,t₀))
  calc
    dist (V (y.1,y.2)) (V (x₀,t₀)) ≤
        dist (V (y.1,y.2)) (V (y.1,t₀)) + dist (V (y.1,t₀)) (V (x₀,t₀)) := hsum
    _ < ε := by linarith


/-- Convolution by a continuous compactly supported kernel preserves joint
continuity on a spatial set times the full time line. -/
theorem continuousOn_joint_time_convolution
    {n : ℕ} {D : Set (Space n)} {κ : ℝ → ℝ}
    (hκcont : Continuous κ) (hκcompact : HasCompactSupport κ)
    {g : Space n × ℝ → ℝ}
    (hg : ContinuousOn g (D ×ˢ (Set.univ : Set ℝ))) :
    ContinuousOn (fun z : Space n × ℝ =>
      ∫ s : ℝ, κ s * g (z.1,z.2-s)) (D ×ˢ (Set.univ : Set ℝ)) := by
  let K : Set ℝ := tsupport κ
  let F : Space n × ℝ → ℝ → ℝ := fun z s => κ s * g (z.1,z.2-s)
  have hK : IsCompact K := hκcompact
  have hmap : ContinuousOn
      (fun w : (Space n × ℝ) × ℝ => (w.1.1,w.1.2-w.2))
      ((D ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
    fun_prop
  have hmaps : ∀ w ∈ (D ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ),
      (w.1.1,w.1.2-w.2) ∈ D ×ˢ (Set.univ : Set ℝ) := by
    rintro ⟨z,s⟩ hz
    exact ⟨hz.1.1, mem_univ _⟩
  have hgpull : ContinuousOn (fun w : (Space n × ℝ) × ℝ => g (w.1.1,w.1.2-w.2))
      ((D ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
    hg.comp hmap hmaps
  have hκpull : ContinuousOn (fun w : (Space n × ℝ) × ℝ => κ w.2)
      ((D ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
    (hκcont.comp continuous_snd).continuousOn
  have hFcont : ContinuousOn F.uncurry
      ((D ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
    exact hκpull.mul hgpull
  have hFzero : ∀ z : Space n × ℝ, ∀ s : ℝ,
      z ∈ D ×ˢ (Set.univ : Set ℝ) → s ∉ K → F z s = 0 := by
    intro z s hz hs
    have hκzero : κ s = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact hs
    simp [F, hκzero]
  exact continuousOn_integral_of_compact_support hK hFcont hFzero


end PParabolic.FunctionSpaces.Evolution
