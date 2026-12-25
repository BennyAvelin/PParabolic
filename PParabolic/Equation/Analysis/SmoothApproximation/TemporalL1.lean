/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.MixedSupport
public import PParabolic.Equation.Analysis.SmoothApproximation.JointTimeDerivative
public import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Density
open Wiener.SpatialLpMollification
open scoped ENNReal Topology
namespace Wiener

private theorem integrable_of_compact_time_support_and_integrable_timeDerivative {n : ℕ}
    {u : PParabolic.Space n × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (a c : ℝ) (hac : a ≤ c)
    (hs : ∀ x t, t ∉ Icc a c → u (x,t) = 0)
    (hd : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u) volume) :
    Integrable u volume ∧
      (∫ z, ‖u z‖) ≤ (c-a)*(∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u z‖) := by
  let H := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u
  let B : PParabolic.Space n → ℝ := fun x => ∫ t, ‖H (x,t)‖
  let w : ℝ → ℝ := (Icc a c).indicator (fun _ => 1)
  have hdp : Integrable H ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hd
  have hB : Integrable B volume := hdp.norm.integral_prod_left
  have hw : Integrable w volume := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact continuous_const.integrableOn_Icc
  have hdom : Integrable (fun z : PParabolic.Space n × ℝ => B z.1*w z.2) volume := by
    simpa only [Measure.volume_eq_prod] using hB.mul_prod hw
  have hbound : ∀ᵐ z ∂volume, ‖u z‖ ≤ B z.1*w z.2 := by
    rw [Measure.volume_eq_prod]
    have hHc : Continuous H :=
      (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hBm : Measurable B := hHc.norm.stronglyMeasurable.integral_prod_right.measurable
    have hwm : Measurable w := measurable_const.indicator measurableSet_Icc
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hu.continuous.norm.measurable
        ((hBm.comp measurable_fst).mul (hwm.comp measurable_snd)))).mpr
    filter_upwards [hdp.prod_right_ae] with x hx
    apply Eventually.of_forall
    intro t
    change ‖u (x,t)‖ ≤ B x*w t
    by_cases ht : t ∈ Icc a c
    · have hat : a-1 ≤ t := by linarith only [ht.1]
      have hbottom : u (x,a-1) = 0 := hs x (a-1) (by intro ht'; linarith only [ht'.1])
      have hder (s : ℝ) : HasDerivAt (fun t => u (x,t)) (H (x,s)) s :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasDerivAt_time_section_C1 hu x s
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hder s) (hx.intervalIntegrable (a := a-1) (b := t))
      have heq : u (x,t) = ∫ s in (a-1)..t, H (x,s) := by
        simpa only [hbottom,sub_zero] using hFTC.symm
      rw [heq]
      change _ ≤ B x*w t
      rw [show w t = 1 from indicator_of_mem ht _,mul_one]
      calc
        _ ≤ ∫ s in (a-1)..t, ‖H (x,s)‖ := intervalIntegral.norm_integral_le_integral_norm hat
        _ = ∫ s in Ioc (a-1) t, ‖H (x,s)‖ := intervalIntegral.integral_of_le hat
        _ ≤ B x := setIntegral_le_integral hx.norm (Eventually.of_forall (fun _ => norm_nonneg _))
    · rw [hs x t ht,norm_zero,show w t = 0 from indicator_of_notMem ht _,mul_zero]
  have hui : Integrable u volume := hdom.mono' hu.continuous.aestronglyMeasurable hbound
  refine ⟨hui,?_⟩
  have hi := integral_mono_ae hui.norm hdom hbound
  have hwint : (∫ t, w t) = c-a := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const]
    simp only [smul_eq_mul,mul_one]
    rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hac)]
  have hBint : (∫ x, B x) = ∫ z, ‖H z‖ := (integral_prod _ hdp.norm).symm
  have hdomint : (∫ z : PParabolic.Space n × ℝ, B z.1*w z.2) = (c-a)*(∫ z, ‖H z‖) := by
    calc
      _ = (∫ x, B x)*(∫ t, w t) := by rw [Measure.volume_eq_prod,integral_prod_mul]
      _ = _ := by rw [hwint,hBint,mul_comm]
  exact hi.trans_eq hdomint

theorem _root_.PParabolic.Equation.Internal.support_jointSmooth_time_strip {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    (a c : ℝ) (hs : Function.support f ⊆ univ ×ˢ Icc a c) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    Function.support (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) ⊆ univ ×ˢ Icc (a-r.val) (c+r.val) := by
  intro z hz
  let fc : PParabolic.Space (n+1) → ℝ := fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)
  have hz' : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z ∈ Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r fc) := hz
  obtain ⟨v,hv,y,hy,heq⟩ := support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hz'
  have hys : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y ∈ Function.support f := hy
  have hyt : a ≤ y 0 ∧ y 0 ≤ c := by
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symm_apply,mem_Icc] using (hs hys).2
  have hvn := PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hv
  have hv0 : |v 0| ≤ r.val := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans hvn
  have hh : v 0+y 0=z.2 := by
    simpa only [Pi.add_apply,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_zero] using
      congrArg (fun q : PParabolic.Space (n+1) => q 0) heq
  exact ⟨mem_univ _,by constructor <;> linarith only [hyt.1,hyt.2,(abs_le.mp hv0).1,(abs_le.mp hv0).2,hh]⟩

theorem _root_.PParabolic.Equation.Internal.integrable_of_global_weak_timeDerivative_and_compact_time_support {n : ℕ}
    (p : PParabolic.Exponent) {f h : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume)
    (hh : Integrable h volume) (a c : ℝ) (hac : a ≤ c)
    (hs : Function.support f ⊆ univ ×ˢ Icc a c)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z*fderiv ℝ φ z (0,1)) = -(∫ z, h z*φ z)) :
    Integrable f volume ∧ eLpNorm f 1 volume ≤
      ENNReal.ofReal (c-a+2) * eLpNorm h 1 volume := by
  let A : ℕ → PParabolic.Space n × ℝ → ℝ := fun k => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f
  have hA (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (A k) := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hf _
  have hAs (k : ℕ) (x : PParabolic.Space n) (t : ℝ) (ht : t ∉ Icc (a-1) (c+1)) : A k (x,t) = 0 := by
    apply Function.notMem_support.mp
    intro hz
    have hstrip := (PParabolic.Equation.Internal.support_jointSmooth_time_strip a c hs (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) hz).2
    have hr1 : (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val ≤ 1 := by
      change 1/((k : ℝ)+1) ≤ 1
      exact (div_le_one (by positivity : 0 < (k : ℝ)+1)).mpr
        (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    apply ht
    constructor <;> linarith only [hstrip.1,hstrip.2,hr1]
  have hH1 : MemLp h 1 volume := memLp_one_iff_integrable.mpr hh
  have hHc : MemLp (fun y : PParabolic.Space (n+1) => h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) 1 volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hH1
  have hAtime (k : ℕ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (A k) = PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) h := by
    funext z
    exact PParabolic.Equation.Internal.testTimeDerivative_jointSmooth_of_distributional_identity p hf htime _ z
  have hdtmem (k : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (A k)) 1 volume := by
    rw [hAtime]
    exact (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hHc (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).comp_measurePreserving
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  have hdtbound (k : ℕ) : eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (A k)) 1 volume ≤ eLpNorm h 1 volume := by
    rw [hAtime]
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := 1)
      (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hHc (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).aestronglyMeasurable
    have hle := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_convolution_le_l1 hHc
      (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).continuous
      (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
      (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)) (PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
    change eLpNorm (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (fun y => h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))) 1 volume ≤ _ at hle
    have hcoord : eLpNorm (fun y : PParabolic.Space (n+1) => h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) 1 volume = eLpNorm h 1 volume :=
      eLpNorm_comp_measurePreserving hh.1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving.symm PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph.toMeasurableEquiv)
    change eLpNorm (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (fun y => h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) 1 volume ≤ _
    rw [he]
    exact hle.trans_eq hcoord
  let C : ℝ≥0∞ := ENNReal.ofReal (c-a+2)*eLpNorm h 1 volume
  have hAbound (k : ℕ) : eLpNorm (A k) 1 volume ≤ C := by
    obtain ⟨hi,hbound⟩ := Wiener.integrable_of_compact_time_support_and_integrable_timeDerivative
      ((hA k).of_le (by norm_num)) (a-1) (c+1) (by linarith only [hac]) (hAs k)
      (memLp_one_iff_integrable.mp (hdtmem k))
    calc
      _ = ENNReal.ofReal (∫ z, ‖A k z‖) := by
        rw [ofReal_integral_norm_eq_lintegral_enorm hi,eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
      _ ≤ ENNReal.ofReal (((c+1)-(a-1))*(∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (A k) z‖)) :=
        ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (c-a+2)*eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (A k)) 1 volume := by
        rw [ENNReal.ofReal_mul (by linarith only [hac]),
          ofReal_integral_norm_eq_lintegral_enorm (memLp_one_iff_integrable.mp (hdtmem k)),
          ← eLpNorm_one_eq_lintegral_eNorm (hdtmem k).aestronglyMeasurable]
        congr 2
        ring
      _ ≤ C := by
        dsimp [C]
        gcongr
        exact hdtbound k
  have hfc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hconv := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hfc
  have hlim : Tendsto (fun k => eLpNorm (fun z => A k z-f z) p.q volume) atTop (𝓝 0) := by
    apply hconv.congr
    intro k
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q) ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hfc (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).sub hfc).aestronglyMeasurable
    change eLpNorm (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)-f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z))) p.q volume =
      eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) y-
        f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) p.q volume at he
    simpa only [A,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he.symm
  obtain ⟨σ,_hσ,hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    p.q_ne_zero hlim).exists_seq_tendsto_ae
  have hFatou : eLpNorm f 1 volume ≤ C := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    have he : (fun z => ‖f z‖ₑ) =ᵐ[volume] fun z =>
        Filter.liminf (fun k => ‖A (σ k) z‖ₑ) atTop := by
      filter_upwards [hae] with z hz
      exact (hz.enorm.liminf_eq).symm
    rw [lintegral_congr_ae he]
    calc
      _ ≤ Filter.liminf (fun k => ∫⁻ z, ‖A (σ k) z‖ₑ) atTop :=
        lintegral_liminf_le (fun k => (hA (σ k)).continuous.enorm.measurable)
      _ ≤ C := by
        apply Filter.liminf_le_of_frequently_le
        · exact Frequently.of_forall (fun k => by
            simpa only [eLpNorm_one_eq_lintegral_eNorm (hA (σ k)).continuous.aestronglyMeasurable] using hAbound (σ k))
        · exact ⟨0,Eventually.of_forall (fun _ => zero_le)⟩
  have hCtop : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH1.eLpNorm_lt_top
  exact ⟨memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hFatou.trans_lt hCtop)),hFatou⟩

end Wiener
end
