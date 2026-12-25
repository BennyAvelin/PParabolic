/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Equation.Analysis.SmoothApproximation.BallMollifierSupport
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Weak.Density
open Wiener.SpatialLpMollification
namespace Wiener

theorem _root_.PParabolic.Equation.Internal.exists_ball_smooth_mixed_locally_uniform_approximation
    {n : ℕ} (p : PParabolic.Exponent) (x0 : PParabolic.Space n) (R : ℝ) (hR : 0 < R)
    (b T : ℝ) (hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T)))
    (hh : Integrable h (volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (hfcont : ContinuousOn f ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T))
    (hhcont : ContinuousOn h ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T))
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0, 1) ∂volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T))) :
    ∃ (a c : ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ), b < a ∧ a < c ∧ c < T ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Icc a c ∧ ∀ z, |v k z| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun z => v k z - f z) p.q
        (volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i) p.q
        (volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (v k) z (0, 1) - h z) 1
        (volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      ((∀ᵐ z ∂volume.restrict ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T), 0 ≤ f z) → ∀ k z, 0 ≤ v k z) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
        K ⊆ (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ×ˢ Ioo b T →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun k z => fderiv ℝ (v k) z (0, 1)) h atTop K := by
  have _hinterval : b < T := hbt
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R
  let U := B ×ˢ Ioo b T
  have hB : IsOpen B := PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R
  have hU : IsOpen U := hB.prod isOpen_Ioo
  let F := U.indicator f
  let G := U.indicator g
  let H := U.indicator h
  have hF : MemLp F p.q volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hf
  have hG : MemLp G p.q volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hg
  have hH : MemLp H 1 volume := memLp_one_iff_integrable.mpr
    ((integrable_indicator_iff hU.measurableSet).mpr hh)
  obtain ⟨a,c,hba,hac,hcT,hfs⟩ := htsupport
  have hspace : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient F G :=
    PParabolic.Equation.Internal.spatial_distribution_zeroExtension_of_zeroTrace_slices p hB b T hf hg hslices
  have htimeG := PParabolic.Equation.Internal.compact_time_weak_derivative_zeroExtension p hB b T a c hba hac.le hcT hf hh hfs htime
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n+1) → ℝ := fun y => F (e.symm y)
  let gc : Fin n → PParabolic.Space (n+1) → ℝ := fun i y => G (e.symm y) i
  let hc : PParabolic.Space (n+1) → ℝ := fun y => H (e.symm y)
  have hfcm : MemLp fc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hF
  have hgcm (i : Fin n) : MemLp (gc i) p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp (hG.eval_piLp i)
  have hhcm : MemLp hc 1 volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hH
  let δ := min (a-b) (T-c)/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ < a-b := by
    have hd := min_le_left (a-b) (T-c)
    dsimp [δ]
    linarith
  have hδc : δ < T-c := by
    have hd := min_le_right (a-b) (T-c)
    dsimp [δ]
    linarith
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius := fun k => ⟨min δ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val,
    lt_min hδ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property⟩
  have hrδ (k : ℕ) : (r k).val ≤ δ := min_le_left _ _
  have hr : Tendsto (fun k => (r k).val) atTop (𝓝 0) := by
    simpa only [min_eq_right hδ.le] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).min PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
  let C := ‖PParabolic.HilbertVec.ofVecL n‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  let scale : ℕ → ℝ := fun k => 1+2*C*(r k).val/R
  have hs1 (k : ℕ) : 1 ≤ scale k := by
    have he : 0 ≤ 2*C*(r k).val/R :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (r k).property.le) hR.le
    change 1 ≤ 1+2*C*(r k).val/R
    linarith only [he]
  have hs0 (k : ℕ) : 0 < scale k := zero_lt_one.trans_le (hs1 k)
  have hsR (k : ℕ) : scale k*R = R+2*C*(r k).val := by dsimp [scale]; field_simp
  have hs : Tendsto scale atTop (𝓝 1) := by
    have he : Tendsto (fun k => 2*C*(r k).val/R) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_div] using (tendsto_const_nhds.mul hr).div_const R
    simpa only [scale,add_zero] using tendsto_const_nhds.add he
  let z0 : PParabolic.Space n × ℝ := (x0,(a+c)/2)
  let D : ℕ → PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun k z => z0+scale k • (z-z0)
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun k z => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) F (D k z)
  have hcoord (k : ℕ) (z : PParabolic.Space n × ℝ) : e (D k z) = e z0+scale k • (e z-e z0) := by
    simp only [D,map_add,map_smul,map_sub]
  have hv (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v k) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hF (r k)).comp (by dsimp only [D]; fun_prop)
  have hd (k : ℕ) (z w : PParabolic.Space n × ℝ) :
      fderiv ℝ (v k) z w = scale k*fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) F) (D k z) w :=
    PParabolic.Equation.Internal.fderiv_comp_centered_dilation z0 (scale k)
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hF (r k)).differentiable (by norm_num)) z w
  have hgrad (k : ℕ) (z : PParabolic.Space n × ℝ) (i : Fin n) :
      fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
        scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) (gc i) (e z0+scale k • (e z-e z0)) := by
    rw [hd]
    have he : fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) F) (D k z) (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) (gc i) (e (D k z)) := by
      change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) fc (e z)) (D k z) i = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_pullback (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfcm (r k)),
        PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hfcm (hspace.coordinate i)]
    rw [he,hcoord]
  have htm (k : ℕ) (z : PParabolic.Space n × ℝ) :
      fderiv ℝ (v k) z (0,1) = scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) hc (e z0+scale k • (e z-e z0)) := by
    rw [hd]
    have he : fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) F) (D k z) (0,1) = PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) H (D k z) :=
      PParabolic.Equation.Internal.testTimeDerivative_jointSmooth_of_distributional_identity p hF htimeG (r k) (D k z)
    rw [he]
    change scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) hc (e (D k z)) = _
    rw [hcoord]
  have hlimp {w : PParabolic.Space (n+1) → ℝ} (hw : MemLp w p.q volume) :
      Tendsto (fun k => eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) w (e z0+scale k • (y-e z0))-w y) p.q volume) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun y => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) w (e z0+scale k • (y-e z0))-w y) p.q volume) atTop (𝓝 0) := by
    apply PParabolic.Analysis.Internal.tendsto_eLpNorm_scaled_centered_dilation_approximation Fact.out (e z0) hw
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hw (r k)) ?_ scale hs1 hs
      (PParabolic.Analysis.Internal.tendsto_eLpNorm_centered_dilation_sub p (e z0) hw scale hs0 hs)
    exact PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hw
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) (r k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1) (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1) (r k)) hr
      (fun k _y hy => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hy)
  have hlim1 : Tendsto (fun k => eLpNorm
      (fun y => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) hc (e z0+scale k • (y-e z0))-hc y) 1 volume) atTop (𝓝 0) := by
    apply (PParabolic.Analysis.Internal.tendsto_eLpNorm_scaled_centered_dilation_approximation le_rfl (e z0) hhcm
      (fun k => PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hhcm (r k)) ?_ scale hs1 hs
      (PParabolic.Analysis.Internal.tendsto_eLpNorm_centered_dilation_sub_l1 (e z0) hhcm scale hs0 hs)).2
    exact PParabolic.FunctionSpaces.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub_l1 hhcm
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) (r k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1) (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1) (r k)) hr
      (fun k _y hy => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hy)
  have hvalGlobal : Tendsto (fun k => eLpNorm (fun z => v k z-F z) p.q volume) atTop (𝓝 0) := by
    apply (hlimp hfcm).1.congr
    intro k
    have hm : AEStronglyMeasurable (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) fc (e z0+scale k • (y-e z0))) volume := ((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfcm (r k)).continuous.comp
      (show Continuous (fun y : PParabolic.Space (n+1) => e z0+scale k • (y-e z0)) by fun_prop)).aestronglyMeasurable
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q) (hm.sub hfcm.aestronglyMeasurable)
    change eLpNorm (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) fc (e z0+scale k • (e z-e z0))-fc (e z)) p.q volume =
      eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) fc (e z0+scale k • (y-e z0))-fc y) p.q volume at he
    simpa only [v,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,hcoord,fc,e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,Pi.sub_apply] using he.symm
  have hgradGlobal (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G z i) p.q volume) atTop (𝓝 0) := by
    apply (hlimp (hgcm i)).2.congr
    intro k
    have hm : AEStronglyMeasurable (fun y => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) (gc i) (e z0+scale k • (y-e z0))) volume := ((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p (hgcm i) (r k)).continuous.comp
      (show Continuous (fun y : PParabolic.Space (n+1) => e z0+scale k • (y-e z0)) by fun_prop)).aestronglyMeasurable.const_mul (scale k)
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q) (hm.sub (hgcm i).aestronglyMeasurable)
    change eLpNorm (fun z => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) (gc i) (e z0+scale k • (e z-e z0))-gc i (e z)) p.q volume =
      eLpNorm (fun y => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) (gc i) (e z0+scale k • (y-e z0))-gc i y) p.q volume at he
    simp_rw [hgrad]
    simpa only [gc,e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,Pi.sub_apply] using he.symm
  have htimeGlobal : Tendsto (fun k => eLpNorm
      (fun z => fderiv ℝ (v k) z (0,1)-H z) 1 volume) atTop (𝓝 0) := by
    apply hlim1.congr
    intro k
    have hm : AEStronglyMeasurable (fun y => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) hc (e z0+scale k • (y-e z0))) volume := ((PParabolic.FunctionSpaces.Internal.contDiff_smooth_of_integrable (memLp_one_iff_integrable.mp hhcm) (r k)).continuous.comp
      (show Continuous (fun y : PParabolic.Space (n+1) => e z0+scale k • (y-e z0)) by fun_prop)).aestronglyMeasurable.const_mul (scale k)
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := 1) (hm.sub hhcm.aestronglyMeasurable)
    change eLpNorm (fun z => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) hc (e z0+scale k • (e z-e z0))-hc (e z)) 1 volume =
      eLpNorm (fun y => scale k*PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) hc (e z0+scale k • (y-e z0))-hc y) 1 volume at he
    simp_rw [htm]
    simpa only [hc,e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,Pi.sub_apply] using he.symm
  have hFae : (B ×ˢ Icc a c).indicator f =ᵐ[volume] F := by
    have hsg := (ae_restrict_iff' hU.measurableSet).mp hfs
    filter_upwards [hsg] with z hz
    by_cases hzU : z ∈ U
    · by_cases ht : z.2 ∈ Icc a c
      · simp only [F,indicator_of_mem hzU,indicator_of_mem (show z ∈ B ×ˢ Icc a c from ⟨hzU.1,ht⟩)]
      · simp only [F,indicator_of_mem hzU,indicator_of_notMem (show z ∉ B ×ˢ Icc a c from fun he => ht he.2),hz hzU ht]
    · have hzC : z ∉ B ×ˢ Icc a c := fun hc => hzU ⟨hc.1,hba.trans_le hc.2.1,hc.2.2.trans_lt hcT⟩
      simp only [F,indicator_of_notMem hzU,indicator_of_notMem hzC]
  have hvc (k : ℕ) : HasCompactSupport (v k) ∧ tsupport (v k) ⊆ B ×ˢ Icc (a-δ) (c+δ) := by
    have he := PParabolic.Equation.Internal.compact_support_jointSmooth_centered_dilation x0 R a c δ (scale k) hR hac.le hδ
      (hs1 k) (r k) (hrδ k) (hsR k)
      (f := (B ×ˢ Icc a c).indicator f) (fun z hz => by
        by_contra hn
        exact hz (indicator_of_notMem hn _))
    simpa only [PParabolic.Equation.Internal.jointSmooth_congr_ae hFae (r k)] using he
  have hFbound : ∀ᵐ z ∂volume, |F z| ≤ M := by
    have hfMg := (ae_restrict_iff' hU.measurableSet).mp hfM
    filter_upwards [hfMg] with z hz
    by_cases hzU : z ∈ U
    · simpa only [F,indicator_of_mem hzU] using hz hzU
    · simpa only [F,indicator_of_notMem hzU,abs_zero] using hM
  have hfcbound : ∀ᵐ y ∂volume, |fc y| ≤ M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving.symm e.toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving.ae hFbound
  have hFcont : ContinuousOn F U := (show ContinuousOn f U from hfcont).congr (fun z hz => indicator_of_mem hz f)
  have hHcont : ContinuousOn H U := (show ContinuousOn h U from hhcont).congr (fun z hz => indicator_of_mem hz h)
  have hFcOn : ContinuousOn fc (e '' U) := by
    have he := hFcont.comp e.symm.continuous.continuousOn (show MapsTo e.symm (e '' U) U from fun y hy => by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [e.symm_apply_apply] using hz)
    exact he
  have hHcOn : ContinuousOn hc (e '' U) := by
    exact hHcont.comp e.symm.continuous.continuousOn (fun y hy => by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [e.symm_apply_apply] using hz)
  have hUnif (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      TendstoUniformlyOn v f atTop K ∧
      TendstoUniformlyOn (fun k z => fderiv ℝ (v k) z (0,1)) h atTop K := by
    have hUc : IsOpen (e '' U) := e.toHomeomorph.isOpenMap _ hU
    have hKc := hK.image e.continuous
    have hKcU := image_mono hKU (f := e)
    have hmap := PParabolic.Analysis.Internal.eventually_centered_dilation_maps_compact_into_open (e z0) hUc hKc hKcU scale hs
    have huf := PParabolic.Analysis.Internal.tendstoUniformlyOn_smooth_centeredDilation_of_continuousOn (e z0) hUc hKc hKcU hfcm hFcOn hr scale hs hmap
    have huh := PParabolic.Analysis.Internal.tendstoUniformlyOn_smooth_centeredDilation_of_continuousOn (e z0) hUc hKc hKcU hhcm hHcOn hr scale hs hmap
    have huth := PParabolic.Analysis.Internal.tendstoUniformlyOn_mul_of_tendsto_one hKc (hHcOn.mono hKcU) huh hs
    constructor
    · rw [Metric.tendstoUniformlyOn_iff] at huf ⊢
      intro ε hε
      filter_upwards [huf ε hε] with k hk
      intro z hz
      have he := hk (e z) (mem_image_of_mem e hz)
      simpa only [v,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,hcoord,PParabolic.Analysis.Internal.bga8DilationForApproximation,fc,e,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,F,indicator_of_mem (hKU hz)] using he
    · rw [Metric.tendstoUniformlyOn_iff] at huth ⊢
      intro ε hε
      filter_upwards [huth ε hε] with k hk
      intro z hz
      have he := hk (e z) (mem_image_of_mem e hz)
      rw [htm]
      simpa only [PParabolic.Analysis.Internal.bga8DilationForApproximation,hc,e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,H,indicator_of_mem (hKU hz)] using he
  have hFlocal : F =ᵐ[volume.restrict U] f := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact indicator_of_mem hz _
  have hGlocal : G =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact indicator_of_mem hz _
  have hHlocal : H =ᵐ[volume.restrict U] h := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact indicator_of_mem hz _
  refine ⟨a-δ,c+δ,v,by linarith,by linarith,by linarith,?_,?_,?_,?_,?_,hUnif⟩
  · intro k
    exact ⟨hv k,(hvc k).1,(hvc k).2,fun z =>
      PParabolic.Analysis.Internal.spatial_mollification_preserves_ae_abs_bound p hfcm hfcbound (r k) (e (D k z))⟩
  · have ht : Tendsto (fun k => eLpNorm (fun z => v k z-F z) p.q (volume.restrict U)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalGlobal (fun _ => zero_le)
      exact fun k => eLpNorm_restrict_le _ _ _ _
    exact ht.congr (fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hFlocal))
  · intro i
    have ht : Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G z i) p.q (volume.restrict U)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgradGlobal i) (fun _ => zero_le)
      exact fun k => eLpNorm_restrict_le _ _ _ _
    exact ht.congr (fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub (hGlocal.fun_comp (fun w : PParabolic.HilbertVec n => w i))))
  · have ht : Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (v k) z (0,1)-H z) 1 (volume.restrict U)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htimeGlobal (fun _ => zero_le)
      exact fun k => eLpNorm_restrict_le _ _ _ _
    exact ht.congr (fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub hHlocal))
  · intro hnonneg k z
    have hng := (ae_restrict_iff' hU.measurableSet).mp hnonneg
    have hFn : ∀ᵐ z ∂volume, 0 ≤ F z := by
      filter_upwards [hng] with z hz
      by_cases hzU : z ∈ U
      · simpa only [F,indicator_of_mem hzU] using hz hzU
      · simp only [F,indicator_of_notMem hzU,le_refl]
    have hfcn : ∀ᵐ y ∂volume, 0 ≤ fc y :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving.symm e.toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving.ae hFn
    exact PParabolic.Analysis.Internal.spatial_mollification_preserves_ae_nonneg p hfcm hfcn (r k) (e (D k z))

end Wiener
end
