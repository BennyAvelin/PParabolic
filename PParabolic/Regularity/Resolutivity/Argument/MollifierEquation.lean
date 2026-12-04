/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction
namespace Wiener.Resolutivity
open Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.local_mollified_difference_equation {n : ℕ} (p : PParabolic.Exponent)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 : ℝ}
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : MemLp u p.q (volume.restrict C')) (hJ : MemLp J p.dual.q (volume.restrict C'))
    (heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) (φ : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    let wh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) * (U.indicator u) (z.1,z.2-s)
    let Jh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s)
    Integrable (fun z => -(wh z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (Jh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
    (∫ z in C, -(wh z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (Jh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0 := by
  dsimp only
  let k : ℝ → ℝ := fun s => h⁻¹ * κ (s/h)
  let v := C'.indicator u
  let F := C'.indicator J
  let V := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s*v (z.1,z.2-s)
  let A := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s • F (z.1,z.2-s)
  let : IsFiniteMeasure (volume.restrict C') := isFiniteMeasure_restrict.mpr hC'.measure_lt_top.ne
  have hv : Integrable v volume :=
    (integrable_indicator_iff hC'.measurableSet).2 (hu.integrable p.q_one_lt.le)
  have hF : Integrable F volume :=
    (integrable_indicator_iff hC'.measurableSet).2 (hJ.integrable p.dual.q_one_lt.le)
  have hkprops := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh.1
  have hk : Integrable k volume := hkprops.1.integrable_of_hasCompactSupport hkprops.2.1
  have hct : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcgt : Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (φ.property.1.of_le (by simp))
  have hsct : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0,1)
  have hscg : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient φ.property.2.1
  obtain ⟨Bt,hBt⟩ := hct.bounded_above_of_compact_support hsct
  obtain ⟨Bg,hBg⟩ := hcgt.bounded_above_of_compact_support hscg
  let qt := BoundedContinuousFunction.ofNormedAddCommGroup _ hct Bt hBt
  let qg := BoundedContinuousFunction.ofNormedAddCommGroup _ hcgt Bg hBg
  obtain ⟨hit,hirt,het⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_mul hv hk qt
  obtain ⟨hig,hirg,heg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_inner hF hk qg
  simp only [qt,qg,BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hit hirt het hig hirg heg
  change Integrable (fun z => V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume at hit
  change Integrable (fun z => inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) volume at hig
  have hpair : Integrable (fun z => -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
      inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) volume := by
    simpa only [neg_mul] using! hit.neg.add hig
  have hpint : (∫ z, -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      ∫ s : ℝ, k s * ∫ z : PParabolic.Space n × ℝ, -v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)+
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s)) := by
    have hitn : Integrable (fun z => -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume := by
      simpa only [neg_mul] using! hit.neg
    rw [integral_add hitn hig]
    simp_rw [neg_mul,integral_neg]
    have hirtn : Integrable (fun s : ℝ => -(k s*(∫ z : PParabolic.Space n × ℝ, v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)))) volume := by
      simpa only [Pi.neg_apply] using! hirt.neg
    rw [het,heg,← integral_neg,← integral_add hirtn hirg]
    apply integral_congr_ae
    filter_upwards [] with s
    have ht : Integrable (fun z : PParabolic.Space n × ℝ => v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)) volume := by
      have htop : MemLp (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)) ∞ volume :=
        memLp_top_of_bound (hct.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).aestronglyMeasurable
          Bt (Eventually.of_forall fun z => hBt _)
      simpa only [smul_eq_mul,mul_comm] using! hv.smul_of_top_right htop
    have hg : Integrable (fun z : PParabolic.Space n × ℝ => inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s))) volume := by
      apply (hF.norm.mul_const Bg).mono'
        (hF.1.inner (hcgt.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).aestronglyMeasurable)
      exact Eventually.of_forall fun z => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hBg _) (norm_nonneg _))
    have htn : Integrable (fun z : PParabolic.Space n × ℝ => -(v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s))) volume := by
      simpa only [Pi.neg_apply] using! ht.neg
    rw [integral_add htn hg,integral_neg]
    ring
  have hsrc : (∫ s : ℝ, k s * ∫ z : PParabolic.Space n × ℝ, -v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)+
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with s
    by_cases hz : k s = 0
    · simp only [hz,zero_mul,Pi.zero_apply]
    · have hbs := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks (Function.mem_support.mpr hz)
      obtain ⟨ψ,_,hsψ,hdt,hdg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_time_shifted_source_test hC'U hbuffer φ
        ((abs_le.mpr hbs).trans hh.2.le)
      have hpoint (z : PParabolic.Space n × ℝ) :
          -v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)+inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s)) =
          -u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z+inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z) := by
        rw [← hdt, ← hdg]
        by_cases hzC : z ∈ C'
        · simp only [v,F,indicator_of_mem hzC]
        · have hnot : z ∉ tsupport ψ.val := fun hm => hzC (hsψ hm)
          have hfd := fderiv_of_notMem_tsupport ℝ hnot
          have hg0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z = 0 := by
            apply PiLp.ext
            intro i
            change fderiv ℝ ψ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
            rw [hfd,zero_apply]
          simp only [v,F,indicator_of_notMem hzC,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hfd,zero_apply,hg0,
            neg_zero,mul_zero,add_zero,inner_zero_right]
      simp_rw [hpoint]
      have hUzero (z : PParabolic.Space n × ℝ) (hzU : z ∉ U) :
          -u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z+inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z) = 0 := by
        have hnot : z ∉ tsupport ψ.val := fun hm => hzU (ψ.property.2.2 hm)
        have hfd := fderiv_of_notMem_tsupport ℝ hnot
        have hg0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z = 0 := by
          apply PiLp.ext
          intro i
          change fderiv ℝ ψ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
          rw [hfd,zero_apply]
        simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hfd,zero_apply,hg0,mul_zero,inner_zero_right,add_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hUzero, heq ψ, mul_zero]
      rfl
  have hloc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (f : PParabolic.Space n × ℝ → X) (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, k s • (C'.indicator f) (z.1,z.2-s)) =
      ∫ s : ℝ, k s • (U.indicator f) (z.1,z.2-s) := by
    have hwin : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h → (z.1,z.2-s) ∈ C' :=
      fun z hz s hs => hbuffer z hz s (hs.trans hh.2.le)
    have he1 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin f z hz
    have he2 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C')
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin f z hz
    exact he2.trans he1.symm
  have hEq : (fun z => -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =ᵐ[volume.restrict C]
      (fun z => -(∫ s : ℝ, k s*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
        inner ℝ (∫ s : ℝ, k s • (U.indicator J) (z.1,z.2-s)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    have he := hloc u z hz
    simp only [smul_eq_mul] at he
    rw [show V z = _ from he,show A z = _ from hloc J z hz]
  refine ⟨(hpair.restrict (s := C)).congr hEq, ?_⟩
  rw [← integral_congr_ae hEq]
  have hext : (∫ z in C, -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      ∫ z, -(V z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnφ : z ∉ tsupport φ.val := fun hm => hz (interior_subset (φ.property.2.2 hm))
    have hfd := fderiv_of_notMem_tsupport ℝ hnφ
    have hgr : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
      rw [hfd,zero_apply]
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hfd,zero_apply,hgr,mul_zero,inner_zero_right,add_zero]
  exact hext.trans (hpint.trans hsrc)
end Wiener.Resolutivity
