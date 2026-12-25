/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Equation.Weak.Testing.TestDerivatives
public import PParabolic.Capacity.Coefficient.Measure

/-! Riesz-measure gradient, flux and mass bounds for bounded supersolutions, split out of
`Penalty/Basic` so that they sit below `Comparison/StoppedCylinders`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces
open FunctionSpaces.Evolution
open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox)

noncomputable section
open scoped BoundedContinuousFunction CompactlySupported

open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)
open Regularity.Internal.LocalEnergy.Weak

/-- Ambient space–time points for the compact-test argument. -/
private abbrev Point (n : ℕ) := Space n × ℝ

/-- Ambient space–time points for the Riesz bounds. -/
abbrev _root_.PParabolic.Coefficient.Internal.RieszPoint (n : ℕ) := Space n × ℝ

/-- Physical spatial fields on the ambient space–time carrier. -/
private abbrev VectorField (n : ℕ) := Point n → HilbertVec n

/-- Physical spatial fields on the Riesz space–time carrier. -/
abbrev _root_.PParabolic.Coefficient.Internal.RieszVectorField (n : ℕ) :=
  Internal.RieszPoint n → HilbertVec n

/-- Shifting a test transports both source measures with the
actual flux density. -/
private theorem shifted_residual_pairing {n : ℕ}
    {U C C' : Set (Space n × ℝ)} (hC'U : C' ⊆ U) {h0 : ℝ}
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {u : Space n × ℝ → ℝ} {F : VectorField n} (μ ν : Measure U)
    (hrep : ∀ ψ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand (fun z _ => F z) u 0 ψ z) = (∫ z : U, ψ.val z.val ∂μ) - ∫ z : U, ψ.val z.val ∂ν)
    (φ : Analysis.smoothTestSubmodule (interior C)) {s : ℝ} (hs : |s| ≤ h0) :
    (∫ z : Space n × ℝ, -(C'.indicator u z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s) +
      inner ℝ (C'.indicator F z)
        (Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s))) =
      (∫ z : U, φ.val (z.val.1,z.val.2+s) ∂μ) -
      ∫ z : U, φ.val (z.val.1,z.val.2+s) ∂ν := by
  obtain ⟨ψ,heq,hsψ,hdt,hdg⟩ := Regularity.Internal.LocalEnergy.Weak.exists_time_shifted_source_test hC'U hbuffer φ hs
  have he (z : Space n × ℝ) :
      -(C'.indicator u z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s) +
      inner ℝ (C'.indicator F z)
        (Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s)) = weakIntegrand (fun z _ => F z) u 0 ψ z := by
    rw [← hdt,← hdg]
    by_cases hz : z ∈ C'
    · simp only [indicator_of_mem hz,weakIntegrand]
    · have hnot : z ∉ tsupport ψ.val := fun h => hz (hsψ h)
      have hfd : fderiv ℝ ψ.val z = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hgrad : Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ ψ.val z (FunctionSpaces.Internal.basisVec i,0) = 0
        rw [hfd,zero_apply]
      simp only [indicator_of_notMem hz,Equation.LocalEnergy.Weak.testTimeDerivative,hfd,zero_apply,hgrad,
        neg_zero,mul_zero,add_zero,weakIntegrand,inner_zero_right]
  simp_rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun z hz => weakIntegrand_eq_zero_of_notMem_tsupport (fun h => hz (ψ.property.2.2 h))),hrep ψ]
  exact congrArg₂ (· - ·) (integral_congr_ae (Eventually.of_forall fun z : U => heq z.val))
    (integral_congr_ae (Eventually.of_forall fun z : U => heq z.val))

/-- Positive time smoothing of the signed residual preserves
the actual flux pairing and convolves the two source measures separately. -/
private theorem time_convolution_residual {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    {u : Point n → ℝ} {G F₀ : VectorField n}
    (hu : HasEnergyOnOpen p U u G)
    (μ ν : Measure U) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hrep : ∀ ψ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand (fun z _ => F₀ z) u 0 ψ z) =
        (∫ z : U, ψ.val z.val ∂μ) - ∫ z : U, ψ.val z.val ∂ν)
    {C C' : Set (Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) (hF₀ : MemLp F₀ p.dual.q (volume.restrict C')) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    :
    ∀ h ∈ Ioo 0 h0,
    let wh := fun z : Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h))*(U.indicator u) (z.1,z.2-s)
    let Fh := fun z : Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator F₀) (z.1,z.2-s)
    let mh := fun ρ : Measure U => Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
      (ρ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h⁻¹*κ (t/h)))))
    ∀ φ : Analysis.smoothTestSubmodule (interior C),
      Integrable (fun z => -(wh z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
        inner ℝ (Fh z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
      (∫ z in C, -(wh z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
        inner ℝ (Fh z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = (∫ z, φ.val z ∂mh μ) - ∫ z, φ.val z ∂mh ν := by
  intro h hh
  dsimp only
  intro φ
  let k : ℝ → ℝ := fun s => h⁻¹*κ (s/h)
  let v := C'.indicator u
  let F := C'.indicator F₀
  let V := fun z : Space n × ℝ => ∫ s : ℝ, k s*v (z.1,z.2-s)
  let A := fun z : Space n × ℝ => ∫ s : ℝ, k s • F (z.1,z.2-s)
  let : IsFiniteMeasure (volume.restrict C') :=
    isFiniteMeasure_restrict.mpr hC'.measure_lt_top.ne
  have hum := (hu.memLp_compact hU hC' hC'U).1
  have hv : Integrable v volume :=
    (integrable_indicator_iff hC'.measurableSet).2 (hum.integrable p.q_one_lt.le)
  have hF : Integrable F volume :=
    (integrable_indicator_iff hC'.measurableSet).2
      (hF₀.integrable p.dual.q_one_lt.le)
  have hkprops := Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc hs hn hi hh.1
  have hk : Integrable k volume := hkprops.1.integrable_of_hasCompactSupport hkprops.2.1
  have hct : Continuous (Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcgt : Continuous (Equation.LocalEnergy.Weak.testSpatialGradient φ.val) :=
    Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (φ.property.1.of_le (by simp))
  have hsct : HasCompactSupport (Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0,1)
  have hscg : HasCompactSupport (Equation.LocalEnergy.Weak.testSpatialGradient φ.val) :=
    Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient φ.property.2.1
  obtain ⟨Bt,hBt⟩ := hct.bounded_above_of_compact_support hsct
  obtain ⟨Bg,hBg⟩ := hcgt.bounded_above_of_compact_support hscg
  let qt := BoundedContinuousFunction.ofNormedAddCommGroup _ hct Bt hBt
  let qg := BoundedContinuousFunction.ofNormedAddCommGroup _ hcgt Bg hBg
  obtain ⟨hit,hirt,het⟩ := Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_mul hv hk qt
  obtain ⟨hig,hirg,heg⟩ := Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_inner hF hk qg
  simp only [qt,qg,BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hit hirt het hig hirg heg
  change Integrable (fun z => V z*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume at hit
  change Integrable (fun z => inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) volume at hig
  have hpair : Integrable (fun z => -(V z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
      inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) volume := by
    simpa only [qt,qg,BoundedContinuousFunction.coe_ofNormedAddCommGroup,neg_mul] using! hit.neg.add hig
  have hpint : (∫ z, -(V z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      ∫ s : ℝ, k s * ∫ z : Space n × ℝ, -v z*Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)+
        inner ℝ (F z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s)) := by
    have hitn : Integrable (fun z => -(V z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume := by
      simpa only [neg_mul] using! hit.neg
    rw [integral_add hitn hig]
    simp_rw [neg_mul,integral_neg]
    have hirtn : Integrable (fun s : ℝ => -(k s*(∫ z : Space n × ℝ, v z*Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)))) volume := by
      simpa only [Pi.neg_apply] using! hirt.neg
    rw [het,heg,← integral_neg,← integral_add hirtn hirg]
    apply integral_congr_ae
    filter_upwards [] with s
    have ht : Integrable (fun z : Space n × ℝ => v z*Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)) volume := by
      have htop : MemLp (fun z : Space n × ℝ => Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s)) ∞ volume :=
        memLp_top_of_bound (hct.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).aestronglyMeasurable
          Bt (Eventually.of_forall fun z => hBt _)
      simpa only [smul_eq_mul,mul_comm] using! hv.smul_of_top_right htop
    have hg : Integrable (fun z : Space n × ℝ => inner ℝ (F z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val (z.1,z.2+s))) volume := by
      apply (hF.norm.mul_const Bg).mono'
        (hF.1.inner (hcgt.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).aestronglyMeasurable)
      exact Eventually.of_forall fun z => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hBg _) (norm_nonneg _))
    have htn : Integrable (fun z : Space n × ℝ => -(v z*Equation.LocalEnergy.Weak.testTimeDerivative φ.val (z.1,z.2+s))) volume := by
      simpa only [Pi.neg_apply] using! ht.neg
    rw [integral_add htn hg,integral_neg]
    ring
  have hφb (z : Point n) : |φ.val z| ≤ ‖Analysis.Internal.PotentialTheory.smoothTestToBCF φ‖ := by
    simpa only [Real.norm_eq_abs, Analysis.Internal.PotentialTheory.smoothTestToBCF_apply] using
      (Analysis.Internal.PotentialTheory.smoothTestToBCF φ).norm_coe_le_norm z
  let km := (volume : Measure ℝ).withDensity (fun s => ENNReal.ofReal (k s))
  let : IsProbabilityMeasure km := compact_scalar_kernel_probability hkprops.1 hkprops.2.1
    hkprops.2.2.1 hkprops.2.2.2
  let τ : U × ℝ → Point n := fun z => (z.1.val.1,z.1.val.2+z.2)
  have hτ : Measurable τ := by fun_prop
  have hmeasure (ρ : Measure U) [IsLocallyFiniteMeasure ρ] :
      (∫ z, φ.val z ∂Measure.map τ (ρ.prod km)) =
        (∫ s : ℝ, k s*(∫ z : U, φ.val (z.val.1,z.val.2+s) ∂ρ)) ∧
        Integrable (fun s : ℝ => k s*(∫ z : U, φ.val (z.val.1,z.val.2+s) ∂ρ)) volume := by
    obtain ⟨hm,he,_⟩ := scaled_time_convolved_measure_action hC hC' hC'U ρ hh0 hbuffer
      hc hs hks hn hi hh φ hφb
    have hm' : Integrable φ.val (Measure.map τ (ρ.prod km)) := hm
    have hip := (integrable_map_measure hm'.aestronglyMeasurable hτ.aemeasurable).mp hm'
    have hmeas : Measurable (fun s => ENNReal.ofReal (k s)) := hkprops.1.measurable.ennreal_ofReal
    have htop : ∀ᵐ s ∂(volume : Measure ℝ), ENNReal.ofReal (k s) < (∞ : ℝ≥0∞) :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have h := (integrable_withDensity_iff_integrable_smul' hmeas htop).1 hip.integral_prod_right
    refine ⟨he, h.congr (Eventually.of_forall fun s => ?_)⟩
    change (ENNReal.ofReal (k s)).toReal * (∫ z : U, φ.val (τ (z,s)) ∂ρ) = _
    rw [ENNReal.toReal_ofReal (hkprops.2.2.1 s)]
  obtain ⟨hmact,hμi⟩ := hmeasure μ
  obtain ⟨hnact,hνi⟩ := hmeasure ν
  have hsrc : (∫ s : ℝ, k s * ∫ z : Point n, -v z*testTimeDerivative φ.val (z.1,z.2+s)+
        inner ℝ (F z) (testSpatialGradient φ.val (z.1,z.2+s))) =
      (∫ s : ℝ, k s*(∫ z : U, φ.val (z.val.1,z.val.2+s) ∂μ)) -
        ∫ s : ℝ, k s*(∫ z : U, φ.val (z.val.1,z.val.2+s) ∂ν) := by
    rw [← integral_sub hμi hνi]
    apply integral_congr_ae
    filter_upwards [] with s
    by_cases hzero : k s = 0
    · simp only [hzero,zero_mul,sub_self]
    · have hbs := scaledCompactKernel_support_subset hh.1 hks (Function.mem_support.mpr hzero)
      rw [shifted_residual_pairing hC'U hbuffer μ ν hrep φ ((abs_le.mpr hbs).trans hh.2.le)]
      simp only [mul_sub]
  have hloc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (f : Space n × ℝ → X) (z : Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, k s • (C'.indicator f) (z.1,z.2-s)) =
      ∫ s : ℝ, k s • (U.indicator f) (z.1,z.2-s) := by
    have hwin : ∀ z ∈ C, ∀ s : ℝ, |s| ≤ h → (z.1,z.2-s) ∈ C' :=
      fun z hz s hs => hbuffer z hz s (hs.trans hh.2.le)
    have he1 := Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
      (Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin f z hz
    have he2 := Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C')
      (Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin f z hz
    exact he2.trans he1.symm
  have hEq : (fun z => -(V z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =ᵐ[volume.restrict C]
      (fun z => -(∫ s : ℝ, k s*(U.indicator u) (z.1,z.2-s))*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
        inner ℝ (∫ s : ℝ, k s • (U.indicator F₀) (z.1,z.2-s))
          (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    have he := hloc u z hz
    simp only [smul_eq_mul] at he
    rw [show V z = _ from he,show A z = _ from hloc F₀ z hz]
  refine ⟨(hpair.restrict (s := C)).congr hEq,?_⟩
  rw [← integral_congr_ae hEq]
  have hext : (∫ z in C, -(V z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      ∫ z, -(V z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnφ : z ∉ tsupport φ.val := fun h => hz (interior_subset (φ.property.2.2 h))
    have hfd := fderiv_of_notMem_tsupport ℝ hnφ
    have hgr : Equation.LocalEnergy.Weak.testSpatialGradient φ.val z = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ φ.val z (FunctionSpaces.Internal.basisVec i,0) = 0
      rw [hfd,zero_apply]
    simp only [Equation.LocalEnergy.Weak.testTimeDerivative,hfd,zero_apply,hgr,mul_zero,inner_zero_right,add_zero]
  exact hext.trans (hpint.trans (hsrc.trans (congrArg₂ (· - ·) hmact.symm hnact.symm)))

/-- The derivative of the smoothed value replaces the time derivative of each
test in the residual. -/
private theorem time_convolution_residual_deriv {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    {u : Space n × ℝ → ℝ} {G F₀ : VectorField n}
    (hu : HasEnergyOnOpen p U u G)
    (μ ν : Measure U) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hrep : ∀ ψ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand (fun z _ => F₀ z) u 0 ψ z) =
        (∫ z : U, ψ.val z.val ∂μ) - ∫ z : U, ψ.val z.val ∂ν)
    {C C' : Set (Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) (hF₀ : MemLp F₀ p.dual.q (volume.restrict C')) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {A : ℝ} (hbound : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ A) (hA : 0 ≤ A) :
    ∀ h ∈ Ioo 0 h0,
    let dh := fun z : Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator u) (z.1,z.2-t)
    let Fh := fun z : Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator F₀) (z.1,z.2-s)
    let mh := fun ρ : Measure U => Measure.map (fun z : U × ℝ => (z.1.val.1,z.1.val.2+z.2))
      (ρ.prod ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h⁻¹*κ (t/h)))))
    ∀ φ : Analysis.smoothTestSubmodule (interior C),
      Integrable (fun z => dh z*φ.val z+inner ℝ (Fh z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
      (∫ z in C, dh z*φ.val z+inner ℝ (Fh z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = (∫ z, φ.val z ∂mh μ) - ∫ z, φ.val z ∂mh ν := by
  have hdis := time_convolution_residual hU hu μ ν hrep hC hC' hC'U hF₀ hh0
    hbuffer hc.continuous hs hks hn hi
  intro h hh
  dsimp only
  intro φ
  obtain ⟨hid,he⟩ := hdis h hh φ
  obtain ⟨hiD,hiV,ht⟩ := hu.time_convolution_time_test hU hC hC' hC'U hbuffer hc hs hks hbound hA hh φ
  let W := fun z : Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h))*(U.indicator u) (z.1,z.2-s)
  let D := fun z : Space n × ℝ => ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)
  let F := fun z : Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
    (U.indicator F₀) (z.1,z.2-s)
  have hiF : Integrable (fun z => inner ℝ (F z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) := by
    convert! hid.add hiV using 1
    funext z
    change inner ℝ (F z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) =
      (-(W z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+inner ℝ (F z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))+
        W z*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
    ring
  have hinV : Integrable (fun z => -(W z)*Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) (volume.restrict C) := by
    simpa only [neg_mul] using! hiV.neg
  refine ⟨hiD.add hiF,?_⟩
  rw [integral_add hiD hiF,ht]
  rw [integral_add hinV hiF] at he
  simpa only [neg_mul,integral_neg] using he

/-- The masked-gradient limit pairs with any strongly convergent
dual flux density. -/
private theorem signed_cutoff_pairing_tendsto {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : VectorField n} (hF : MemLp F p.dual.q (volume.restrict K))
    (ζ : (Space n × ℝ) →ᵇ ℝ) (ε : ℝ)
    {ws : ℕ → Space n × ℝ → ℝ} {Ds Fs : ℕ → Space n × ℝ → HilbertVec n}
    (hws : ∀ j, MemLp (ws j) p.q (volume.restrict K))
    (hDs : ∀ j, MemLp (Ds j) p.q (volume.restrict K))
    (hFs : ∀ j, MemLp (Fs j) p.dual.q (volume.restrict K))
    (hwt : Tendsto (fun j => eLpNorm (fun z => ws j z-(u z-v z)) p.q
      (volume.restrict K)) atTop (𝓝 0))
    (hDt : Tendsto (fun j => eLpNorm (fun z => Ds j z-(G z-H z)) p.q
      (volume.restrict K)) atTop (𝓝 0))
    (hFt : Tendsto (fun j => eLpNorm (fun z => Fs j z-(F z))
      p.dual.q (volume.restrict K)) atTop (𝓝 0)) :
    Integrable (fun z => ζ z*(if |u z-v z| < ε then
      inner ℝ (F z) (G z-H z) else 0)) (volume.restrict K) ∧
    Tendsto (fun j => ∫ z in K, ζ z*inner ℝ (Fs j z)
      (if |ws j z| < ε then Ds j z else 0)) atTop
      (𝓝 (∫ z in K, ζ z*(if |u z-v z| < ε then
        inner ℝ (F z) (G z-H z) else 0))) := by
  let μ := volume.restrict K
  let D := fun z => if |u z-v z| < ε then G z-H z else 0
  let Dseq := fun j z => if |ws j z| < ε then Ds j z else 0
  have hG := (hu.memLp_compact hU hK hKU).2
  have hH := (hv.memLp_compact hU hK hKU).2
  have hm := ((hu.sub hv).memLp_compact hU hK hKU).1
  have hD : MemLp D p.q μ := by
    apply (hG.sub hH).norm.mono'
      (((hG.sub hH).aestronglyMeasurable).indicator₀ (nullMeasurableSet_lt hm.aestronglyMeasurable.norm.aemeasurable aemeasurable_const))
    filter_upwards with z
    exact norm_indicator_le_norm_self _ _
  have hDseq (j : ℕ) : MemLp (Dseq j) p.q μ := by
    apply (hDs j).norm.mono'
      ((hDs j).aestronglyMeasurable.indicator₀ (nullMeasurableSet_lt (hws j).aestronglyMeasurable.norm.aemeasurable aemeasurable_const))
    filter_upwards with z
    exact norm_indicator_le_norm_self _ _
  have hζ : MemLp (ζ : Space n × ℝ → ℝ) ∞ μ :=
    memLp_top_of_bound ζ.continuous.aestronglyMeasurable ‖ζ‖
      (Eventually.of_forall fun z => ζ.norm_coe_le_norm z)
  have hmask := hu.signed_mask_tendsto_compact hU hv K hK hKU ε
    (fun j => (hws j).aestronglyMeasurable) (fun j => (hDs j).aestronglyMeasurable) hwt hDt
  have hweighted : Tendsto (fun j => eLpNorm
      (fun z => ζ z • Dseq j z-ζ z • D z) p.q μ) atTop (𝓝 0) := by
    apply Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hmask (C := ‖ζ‖)
    · intro j
      filter_upwards with z
      rw [← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_right (ζ.norm_coe_le_norm z) (norm_nonneg _)
    · exact fun j => ((hζ.smul (r := p.q) (hDseq j)).sub (hζ.smul hD)).aestronglyMeasurable
  have hi := Analysis.Internal.integrable_dual_inner p hF (hζ.smul hD)
  have ht := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p hF (hζ.smul hD)
    hFs (fun j => hζ.smul (hDseq j)) hFt hweighted
  have htarget (z : Space n × ℝ) : inner ℝ (F z) (D z) =
      if |u z-v z| < ε then inner ℝ (F z) (G z-H z) else 0 := by
    dsimp only [D]
    split_ifs <;> simp only [inner_zero_right]
  change Integrable (fun z => inner ℝ (F z) (ζ z • D z)) μ at hi
  change Tendsto (fun j => ∫ z, inner ℝ (Fs j z) (ζ z • Dseq j z) ∂μ) atTop
    (𝓝 (∫ z, inner ℝ (F z) (ζ z • D z) ∂μ)) at ht
  simp only [inner_smul_right, htarget] at hi ht
  exact ⟨hi, ht⟩

/-- Smooth approximation of the signed test converges for the
actual dual flux after positive time convolution. -/
private theorem signed_convolution_action_approximation {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hv : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H)
    {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ M)
    (hvb : ∀ᵐ z ∂volume.restrict U, ‖v z‖ ≤ M)
    {C C' : Set (Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : (Space n × ℝ) →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : Space n × ℝ → ℝ))
    (hcζ : HasCompactSupport (ζ : Space n × ℝ → ℝ)) (hsζ : tsupport (ζ : Space n × ℝ → ℝ) ⊆ interior C)
    {F : VectorField n} {h : ℝ} (hh : h ∈ Ioo 0 h0) {e : ℝ} (he : 0 < e)
    (hFh : MemLp (fun z : Point n =>
      ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator F) (z.1,z.2-t)) p.dual.q (volume.restrict C)) :
    let w := fun z => u z-v z
    let wh := fun z : Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h))*(U.indicator w) (z.1,z.2-t)
    let Gh := fun z : Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator (G-H)) (z.1,z.2-t)
    let Fh := fun z : Space n × ℝ => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (U.indicator F) (z.1,z.2-t)
    let dh := fun z : Space n × ℝ => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(U.indicator w) (z.1,z.2-t)
    let f := fun z => ζ z*Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z)
    let g := fun z => ζ z • (if |wh z| < e then Gh z else 0)+Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wh z) • Equation.LocalEnergy.Weak.testSpatialGradient ζ z
    Integrable (fun z => dh z*f z+inner ℝ (Fh z) (g z)) (volume.restrict C) ∧
    ∃ φ : ℕ → Analysis.smoothTestSubmodule (interior C),
      (∀ j z, |(φ j).val z| ≤ e*‖ζ‖) ∧ (∀ j, tsupport (φ j).val ⊆ C) ∧
      Tendsto (fun j => eLpNorm (fun z => (φ j).val z-f z) p.q (volume.restrict C)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) p.q (volume.restrict C)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => dh z*((φ j).val z-f z)) 1 (volume.restrict C)) atTop (𝓝 0) ∧
      (∀ j, Integrable (fun z => dh z*(φ j).val z+inner ℝ (Fh z) (Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) (volume.restrict C)) ∧
      Tendsto (fun j => ∫ z in C, dh z*(φ j).val z+inner ℝ (Fh z) (Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) atTop
        (𝓝 (∫ z in C, dh z*f z+inner ℝ (Fh z) (g z))) := by
  obtain ⟨hE,hfp,hf2,hgp,hfs,hgs,hfb⟩ := hu.signed_convolution_test_data hU hv hC hC' hCC' hC'U
    hh0 hbuffer hc.continuous hs hks hn hi ζ hζ hcζ hsζ hh he
  obtain ⟨_,φ,hφb,hφs,hφv,hφg⟩ := hu.signed_convolution_test_approximation hU hv hC hC' hCC' hC'U
    hh0 hbuffer hc.continuous hs hks hn hi ζ hζ hcζ hsζ hh he
  have hw := hu.sub hv
  have hwn : ∀ᵐ z ∂volume.restrict U, ‖u z-v z‖ ≤ 2*M := by
    filter_upwards [hub,hvb] with z huz hvz
    exact (norm_sub_le _ _).trans ((add_le_add huz hvz).trans_eq (two_mul M).symm)
  obtain ⟨_,hDm,_,_⟩ := hw.time_convolution_bounded_derivative hU hC hC' hC'U hbuffer hc hs hks hn hi
    (mul_nonneg (by norm_num) hM) hwn hh
  have hφm (j : ℕ) : MemLp (φ j).val p.q volume :=
    (φ j).property.1.continuous.memLp_of_hasCompactSupport (φ j).property.2.1
  have hφgm (j : ℕ) : MemLp (Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val) p.q volume :=
    Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (φ j).property.1 (φ j).property.2.1 _ _
  have hvloc := Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global (fun j => ((hφm j).sub hfp).aestronglyMeasurable) hφv C
  have hgloc := Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global (fun j => ((hφgm j).sub hgp).aestronglyMeasurable) hφg C
  let : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  obtain ⟨hact,hacts,hDconv,hconv⟩ := Regularity.Internal.LocalEnergy.Weak.bounded_coefficient_test_action_tendsto p hDm hFh
    (hfp.restrict C) (hgp.restrict C) (fun j => (hφm j).restrict C) (fun j => (hφgm j).restrict C)
    hvloc hgloc
  exact ⟨hact,φ,hφb,hφs,hvloc,hgloc,hDconv,hacts,hconv⟩

open Equation.Internal.LocalEnergy.Weak.Raw (signedTruncation)
open Equation.Internal.LocalEnergy.Weak (signedTruncation_lipschitz)

set_option maxHeartbeats 1500000 in
/-- The buffered signed-cap test bounds the sum of the band
energy and the spatial cutoff error by the source variation and the time-cutoff
error. The actual flux density may depend measurably on space and time. -/
private theorem abs_integral_signed_band_add_cutoff_le {n : ℕ} {p : Exponent}
    {U C C' : Set (Point n)} (hU : IsOpen U)
    {u v : Point n → ℝ} {G H F : VectorField n}
    (hu : HasEnergyOnOpen p U u G) (hv : HasEnergyOnOpen p U v H)
    {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ M)
    (hvb : ∀ᵐ z ∂volume.restrict U, ‖v z‖ ≤ M)
    (μ ν : Measure U) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hrep : ∀ ψ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand (fun z _ => F z) (u - v) 0 ψ z) =
        (∫ z : U, ψ.val z.val ∂μ) - ∫ z : U, ψ.val z.val ∂ν)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    (hF : MemLp F p.dual.q (volume.restrict C'))
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (ζ : Point n →ᵇ ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) (ζ : Point n → ℝ))
    (hcζ : HasCompactSupport (ζ : Point n → ℝ)) (hsζ : tsupport (ζ : Point n → ℝ) ⊆ interior C)
    (dζ : Point n →ᵇ HilbertVec n) (hdζ : ∀ z, dζ z = testSpatialGradient ζ z)
    {e : ℝ} (he : 0 < e) :
    let E := fun z => ζ z * (if |u z - v z| < e then inner ℝ (F z) (G z - H z) else 0)
    let X := fun z => signedTruncation e (u z - v z) * inner ℝ (F z) (dζ z)
    Integrable E (volume.restrict C) ∧ Integrable X (volume.restrict C) ∧
      |(∫ z in C, E z) + ∫ z in C, X z| ≤
        e * (‖ζ‖ * (μ.real (Subtype.val ⁻¹' C') + ν.real (Subtype.val ⁻¹' C')) +
          2 * M * (∫ z in C, |testTimeDerivative ζ z|)) := by
  let m := (volume : Measure (Point n)).restrict C
  let w := fun z => u z - v z
  let k := fun (h t : ℝ) => h⁻¹ * κ (t/h)
  let W := fun (h : ℝ) (z : Point n) => ∫ t : ℝ, k h t * (U.indicator w) (z.1,z.2-t)
  let Q := fun (h : ℝ) (z : Point n) => ∫ t : ℝ, k h t • (U.indicator (G-H)) (z.1,z.2-t)
  let A := fun (h : ℝ) (z : Point n) => ∫ t : ℝ, k h t • (U.indicator F) (z.1,z.2-t)
  let D := fun (h : ℝ) (z : Point n) =>
    ∫ t : ℝ, (h⁻¹)^2 * deriv κ (t/h) * (U.indicator w) (z.1,z.2-t)
  let X := fun (a : Point n → ℝ) (B : VectorField n) z =>
    signedTruncation e (a z) * inner ℝ (B z) (dζ z)
  let Y := fun (a : Point n → ℝ) z => signedTruncation e (a z) • dζ z
  let E := fun h z => ζ z * inner ℝ (A h z) (if |W h z| < e then Q h z else 0)
  let E₀ := fun z => ζ z * (if |w z| < e then inner ℝ (F z) (G z - H z) else 0)
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hw := hu.sub hv
  obtain ⟨hW,hQ⟩ := hw.memLp_compact hU hC' hC'U
  have hWC := hW.mono_measure (Measure.restrict_mono hCC' le_rfl)
  have hFC := hF.mono_measure (Measure.restrict_mono hCC' le_rfl)
  have hwn : ∀ᵐ z ∂volume.restrict U, ‖w z‖ ≤ 2*M := by
    filter_upwards [hub,hvb] with z huz hvz
    exact (norm_sub_le _ _).trans ((add_le_add huz hvz).trans_eq (two_mul M).symm)
  obtain ⟨hWm,hWt⟩ := compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc.continuous hs hks hn hi hW
  obtain ⟨hQm,hQt⟩ := compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc.continuous hs hks hn hi hQ
  obtain ⟨hAm,hAt⟩ := compact_time_convolution_memLp_tendsto p.dual hC hC' hCC' hC'U hh0
    hbuffer hc.continuous hs hks hn hi hF
  simp only [smul_eq_mul] at hWm hWt
  have hcon (h : ℝ) (hh : h ∈ Ioo 0 h0) :
      MemLp (W h) p.q m ∧ MemLp (Q h) p.q m ∧ MemLp (A h) p.dual.q m :=
    ⟨hWm h hh, hQm h hh, hAm h hh⟩
  have hWlim : Tendsto (fun h => eLpNorm (fun z => W h z - w z) p.q m) (𝓝[>] 0) (𝓝 0) := hWt
  have hQlim : Tendsto (fun h => eLpNorm (fun z => Q h z - (G z-H z)) p.q m) (𝓝[>] 0) (𝓝 0) := hQt
  have hAlim : Tendsto (fun h => eLpNorm (fun z => A h z - F z) p.dual.q m) (𝓝[>] 0) (𝓝 0) := hAt
  have hdζm : MemLp (dζ : Point n → HilbertVec n) ∞ m :=
    memLp_top_of_bound dζ.continuous.aestronglyMeasurable ‖dζ‖
      (Eventually.of_forall dζ.norm_coe_le_norm)
  have hY (a : Point n → ℝ) (ha : MemLp a p.q m) : MemLp (Y a) p.q m :=
    ((signedTruncation_lipschitz e).comp_memLp
      (by change max (-e) (min 0 e) = 0; simp [he.le]) ha).smul hdζm
  have hX (a : Point n → ℝ) (B : VectorField n) (ha : MemLp a p.q m) (hB : MemLp B p.dual.q m) :
      Integrable (X a B) m := by
    simpa only [X, Y, real_inner_smul_right] using Analysis.Internal.integrable_dual_inner p hB (hY a ha)
  have hE₀ : Integrable E₀ m := by
    have hcW : ∀ j : ℕ, MemLp w p.q m := fun _ => hWC
    have hcQ : ∀ j : ℕ, MemLp (G - H) p.q m := fun _ =>
      hQ.mono_measure (Measure.restrict_mono hCC' le_rfl)
    apply (signed_cutoff_pairing_tendsto hU hu hv C hC (hCC'.trans hC'U) hFC ζ e
      hcW hcQ (fun _ : ℕ => hFC) ?_ ?_ ?_).1
    all_goals
      simpa only [w, Pi.sub_apply, sub_self, eLpNorm_zero'] using
        (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := (atTop : Filter ℕ)))
  have ht : Tendsto (fun h => (∫ z, E h z ∂m) + ∫ z, X (W h) (A h) z ∂m) (𝓝[>] 0)
      (𝓝 ((∫ z, E₀ z ∂m) + ∫ z, X w F z ∂m)) := by
    apply Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences
    intro s hspos hst
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hst.eventually (gt_mem_nhds hh0))
    let σ := fun j => s (j+N)
    have hσ (j : ℕ) : σ j ∈ Ioo 0 h0 := ⟨hspos _, hN _ (Nat.le_add_left N j)⟩
    have hσt : Tendsto σ atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hst.comp (tendsto_add_atTop_nat N),
        Eventually.of_forall fun j => (hσ j).1⟩
    apply (tendsto_add_atTop_iff_nat N).1
    have hEt := (signed_cutoff_pairing_tendsto hU hu hv C hC (hCC'.trans hC'U) hFC ζ e
      (fun j => (hcon _ (hσ j)).1) (fun j => (hcon _ (hσ j)).2.1)
      (fun j => (hcon _ (hσ j)).2.2) (hWlim.comp hσt) (hQlim.comp hσt) (hAlim.comp hσt)).2
    have hYt : Tendsto (fun j => eLpNorm (fun z => Y (W (σ j)) z - Y w z) p.q m) atTop (𝓝 0) := by
      apply Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
        (hWlim.comp hσt) (C := ‖dζ‖)
      · intro j
        filter_upwards with z
        simp only [Y, ← sub_smul, norm_smul]
        have h := (signedTruncation_lipschitz e).norm_sub_le (W (σ j) z) (w z)
        simp only [NNReal.coe_one, one_mul] at h
        exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (dζ.norm_coe_le_norm z) (norm_nonneg _)).trans_eq (mul_comm _ _))
      · exact fun j => ((hY _ (hcon _ (hσ j)).1).sub (hY w hWC)).aestronglyMeasurable
    have hXt := tendsto_integral_inner_of_strong_pair p hFC (hY w hWC)
      (fun j => (hcon _ (hσ j)).2.2) (fun j => hY _ (hcon _ (hσ j)).1) (hAlim.comp hσt) hYt
    exact hEt.add (by simpa only [X,Y,real_inner_smul_right] using hXt)
  refine ⟨hE₀,hX w F hWC hFC,?_⟩
  apply le_of_tendsto ((continuous_abs.tendsto _).comp ht)
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 :=
    hpos.and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0))
  filter_upwards [hev] with h hh
  let f := fun z => ζ z * signedTruncation e (W h z)
  let g := fun z => ζ z • (if |W h z| < e then Q h z else 0) +
    signedTruncation e (W h z) • testSpatialGradient ζ z
  obtain ⟨hacti,φ,hφb,_,_,_,_,_,hφconv⟩ :=
    signed_convolution_action_approximation hU hu hv hM hub hvb hC hC' hCC' hC'U hh0 hbuffer
      hc hs hks hn hi ζ hζ hcζ hsζ hh he (hcon _ hh).2.2
  have hact : |∫ z, D h z * f z + inner ℝ (A h z) (g z) ∂m| ≤
      e * ‖ζ‖ * (μ.real (Subtype.val ⁻¹' C') + ν.real (Subtype.val ⁻¹' C')) := by
    apply le_of_tendsto ((continuous_abs.tendsto _).comp hφconv)
    refine Eventually.of_forall fun j => ?_
    have heq := (time_convolution_residual_deriv hU hw μ ν hrep hC hC' hC'U hF hh0 hbuffer
      hc hs hks hn hi hwn (mul_nonneg (by norm_num) hM) h hh (φ j)).2
    obtain ⟨_,_,hμb⟩ := scaled_time_convolved_measure_action hC hC' hC'U μ hh0 hbuffer
      hc.continuous hs hks hn hi hh (φ j) (hφb j)
    obtain ⟨_,_,hνb⟩ := scaled_time_convolved_measure_action hC hC' hC'U ν hh0 hbuffer
      hc.continuous hs hks hn hi hh (φ j) (hφb j)
    dsimp only [Function.comp_apply]
    rw [heq, mul_add]
    exact (abs_sub _ _).trans (add_le_add hμb hνb)
  obtain ⟨hTi,_,_,hTb⟩ := hw.signed_convolution_primitive hU hC hC' hC'U hbuffer hc hs hks hn hi
    (mul_nonneg (by norm_num) hM) hwn ζ hζ hcζ hsζ hh he
  have hT : Integrable (fun z => D h z * f z) m := by
    simpa only [f,D,W,k,w,Pi.sub_apply,mul_assoc] using hTi
  have hTb' : |∫ z, D h z * f z ∂m| ≤ 2*M*e*(∫ z in C, |testTimeDerivative ζ z|) := by
    simpa only [f,D,W,k,w,Pi.sub_apply,mul_assoc] using hTb
  have hsplit (z : Point n) : inner ℝ (A h z) (g z) = E h z + X (W h) (A h) z := by
    simp only [g,E,X,hdζ,inner_add_right,real_inner_smul_right]
  have hFg : Integrable (fun z => inner ℝ (A h z) (g z)) m := by
    refine (hacti.sub hT).congr (Eventually.of_forall fun z => ?_)
    change D h z * f z + inner ℝ (A h z) (g z) - D h z * f z = _
    ring
  have hXh := hX (W h) (A h) (hcon _ hh).1 (hcon _ hh).2.2
  have hEh : Integrable (E h) m := by
    refine (hFg.sub hXh).congr (Eventually.of_forall fun z => ?_)
    change inner ℝ (A h z) (g z) - X (W h) (A h) z = _
    rw [hsplit, add_sub_cancel_right]
  have hb : (∫ z, E h z ∂m) + (∫ z, X (W h) (A h) z ∂m) =
      (∫ z, D h z * f z + inner ℝ (A h z) (g z) ∂m) - ∫ z, D h z * f z ∂m := by
    rw [integral_add hT hFg]
    simp_rw [hsplit]
    rw [integral_add hEh hXh]
    ring
  change |(∫ z, E h z ∂m) + ∫ z, X (W h) (A h) z ∂m| ≤ _
  rw [hb]
  exact ((abs_sub _ _).trans (add_le_add hact hTb')).trans_eq (by ring)

/-- Turning a smooth cutoff into an integer power multiplies its physical
spatial gradient by the ordinary derivative of that power. -/
private theorem test_spatial_gradient_pow {n : ℕ} {ζ : Point n → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (N : ℕ) (z : Point n) :
    testSpatialGradient (fun y => ζ y ^ N) z =
      ((N : ℝ) * ζ z ^ (N-1)) • testSpatialGradient ζ z := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => ζ y ^ N) z (FunctionSpaces.Internal.basisVec i,0) = _
  rw [fderiv_fun_pow N (hζ.differentiable one_ne_zero z)]
  simp only [smul_apply,smul_eq_mul,nsmul_eq_mul,PiLp.smul_apply]
  rfl

open Equation.Internal.LocalEnergy.Weak.Density (HasSpatialDistributionGradient)

/-- Subtracting a compact energy test from a smooth cutoff gives the
distributional spatial gradient used in the lower test of `lem:penalty`. -/
private theorem smooth_sub_spatial_distribution {n : ℕ} (p : Exponent)
    {q f : Point n → ℝ} {g : VectorField n} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hcq : HasCompactSupport q) (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hw : HasSpatialDistributionGradient f g) :
    HasSpatialDistributionGradient (q - f) (testSpatialGradient q - g) := by
  intro i ψ hψ hcψ
  let e : Point n := (FunctionSpaces.Internal.basisVec i, 0)
  let d (r : Point n → ℝ) (z : Point n) := fderiv ℝ r z e
  have hd (r : Point n → ℝ) (hr : ContDiff ℝ (⊤ : ℕ∞) r) : Continuous (d r) :=
    (hr.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψd := hcψ.fderiv_apply ℝ e
  have hqd := hcq.fderiv_apply ℝ e
  have hi₁ := ((hd q hq).mul hψ.continuous).integrable_of_hasCompactSupport (μ := volume) hqd.mul_right
  have hi₂ := (hq.continuous.mul (hd ψ hψ)).integrable_of_hasCompactSupport (μ := volume) hψd.mul_left
  have hi₃ := (hq.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (μ := volume) hcq.mul_right
  let : Measure.IsAddHaarMeasure (volume : Measure (Point n)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hpart := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₃
    (fun z _ => hq.differentiable (by simp) z) (fun z _ => hψ.differentiable (by simp) z)
  have hdf : Integrable (fun z => f z * d ψ z) volume := by
    let : ENNReal.HolderConjugate 2 2 := (by infer_instance)
    exact hf.integrable_mul ((hd ψ hψ).memLp_of_hasCompactSupport (p := 2) hψd)
  have hgψ : Integrable (fun z => g z i * ψ z) volume := by
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hgi : MemLp (fun z => g z i) p.q volume :=
      let π : HilbertVec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
      π.comp_memLp' hg
    exact hgi.integrable_mul (hψ.continuous.memLp_of_hasCompactSupport (p := p.dual.q) hcψ)
  change (∫ z, (q z - f z) * d ψ z) = -(∫ z, (d q z - g z i) * ψ z)
  simp_rw [sub_mul]
  exact (by
    rw [show (∫ z, q z * d ψ z - f z * d ψ z) = _ from integral_sub hi₂ hdf,
      show (∫ z, d q z * ψ z - g z i * ψ z) = _ from integral_sub hi₁ hgψ,
      hpart, show (∫ z, f z * d ψ z) = _ from hw i ψ hψ hcψ]
    ring)

/-- Smooth nonnegative tests pass to the actual compact test in the
time-smoothed inequality for `lem:penalty`. -/
private theorem nonneg_smoothed_action {n : ℕ} (p : Exponent)
    {C K : Set (Point n)} (hC : IsCompact C) (hK : IsCompact K) (hKC : K ⊆ interior C)
    {f D : Point n → ℝ} {g F : VectorField n}
    (hfs : Function.support f ⊆ K) (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hf₀ : ∀ z, 0 ≤ f z) (hw : HasSpatialDistributionGradient f g)
    (hD : MemLp D ∞ (volume.restrict C)) (hF : MemLp F p.dual.q (volume.restrict C))
    (hpos : ∀ φ : Analysis.smoothTestSubmodule (interior C), (∀ z, 0 ≤ φ.val z) →
      0 ≤ ∫ z in C, D z * φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z)) :
    0 ≤ ∫ z in C, D z * f z + inner ℝ (F z) (g z) := by
  let m := (volume : Measure (Point n)).restrict C
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  obtain ⟨ψ, hψ, hψs, hψv, hψg⟩ :=
    Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity
      p (interior C) K f g isOpen_interior hK hKC hfs hf hg hf₀ hw
  have hv (j : ℕ) : MemLp (ψ j) 2 m :=
    ((hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2.1).restrict C
  have hs (j : ℕ) : MemLp (testSpatialGradient (ψ j)) p.q m :=
    (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hψ j).1 (hψ j).2.1 _ _).restrict C
  have htV := tendsto_eLpNorm_restrict_of_global
    (fun j => (((hψ j).1.continuous.memLp_of_hasCompactSupport (p := 2) (hψ j).2.1).sub hf).aestronglyMeasurable) hψv C
  have htG := tendsto_eLpNorm_restrict_of_global
    (fun j => ((Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hψ j).1 (hψ j).2.1 p.q volume).sub hg).aestronglyMeasurable) hψg C
  let p₂ : Exponent := ⟨2, by norm_num⟩
  have hp₂ : p₂.q = 2 := by norm_num [p₂, Exponent.q]
  have hpd : p₂.dual.q = 2 := by norm_num [p₂, Exponent.dual_q, Exponent.conjugate]
  have hD₂ : MemLp D 2 m := hD.mono_exponent le_top
  have htD := Raw.tendsto_integral_mul_fixed_eventually p₂ (l := atTop) (μ := m)
    (by simpa only [hpd] using hD₂) (by simpa only [hp₂] using hf.restrict C)
    (by simpa only [hp₂] using Eventually.of_forall hv) (by rw [hp₂]; exact htV)
  have hz : Tendsto (fun _ : ℕ => eLpNorm (fun z => F z - F z) p.dual.q m) atTop (𝓝 0) := by
    simp only [sub_self, eLpNorm_zero']
    exact tendsto_const_nhds
  have htF := tendsto_integral_inner_of_strong_pair p hF (hg.restrict C)
    (fun _ : ℕ => hF) hs hz htG
  let : ENNReal.HolderConjugate 2 2 := (by infer_instance)
  have ha (j : ℕ) := integral_add (hD₂.integrable_mul (hv j))
    (Analysis.Internal.integrable_dual_inner p hF (hs j))
  have hb := integral_add (hD₂.integrable_mul (hf.restrict C))
    (Analysis.Internal.integrable_dual_inner p hF (hg.restrict C))
  apply ge_of_tendsto
    (show Tendsto (fun j => ∫ z in C, D z * ψ j z + inner ℝ (F z) (testSpatialGradient (ψ j) z))
      atTop (𝓝 (∫ z in C, D z * f z + inner ℝ (F z) (g z))) from by
        convert htD.add htF using 1
        · funext j; exact ha j
        · exact congrArg nhds hb)
  filter_upwards [hψs] with j hj
  exact hpos ⟨ψ j, (hψ j).1, (hψ j).2.1, hj⟩ (hψ j).2.2

set_option maxHeartbeats 3000000 in
/-- The buffered lower test `(M + 1 - u) φ` in `lem:penalty` uses only
positivity of the original source. -/
private theorem lower_cutoff_energy {n : ℕ} {p : Exponent}
    {U C C' : Set (Point n)} (hU : IsOpen U)
    {u : Point n → ℝ} {G F : VectorField n} (hu : HasEnergyOnOpen p U u G)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ M)
    (μ : Measure U) [IsLocallyFiniteMeasure μ]
    (hrep : ∀ ψ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand (fun z _ => F z) u 0 ψ z) = ∫ z : U, ψ.val z.val ∂μ)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    (hF : MemLp F p.dual.q (volume.restrict C')) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    (φ : Point n →ᵇ ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : Point n → ℝ))
    (hcφ : HasCompactSupport (φ : Point n → ℝ)) (hsφ : tsupport (φ : Point n → ℝ) ⊆ interior C)
    (hφ₀ : ∀ z, 0 ≤ φ z) :
    (∫ z in C, φ z * inner ℝ (F z) (G z)) ≤
      2 * (M + 1) * M * (∫ z in C, |testTimeDerivative φ z|) +
      ∫ z in C, (M + 1 - u z) * inner ℝ (F z) (testSpatialGradient φ z) := by
  let m := (volume : Measure (Point n)).restrict C
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  let B := M + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let W (h : ℝ) (z : Point n) := ∫ t : ℝ, (h⁻¹ * κ (t/h)) * (U.indicator u) (z.1,z.2-t)
  let Q (h : ℝ) (z : Point n) := ∫ t : ℝ, (h⁻¹ * κ (t/h)) • (U.indicator G) (z.1,z.2-t)
  let A (h : ℝ) (z : Point n) := ∫ t : ℝ, (h⁻¹ * κ (t/h)) • (U.indicator F) (z.1,z.2-t)
  let D (h : ℝ) (z : Point n) := ∫ t : ℝ, (h⁻¹)^2 * deriv κ (t/h) * (U.indicator u) (z.1,z.2-t)
  let V (v : Point n → ℝ) (q : VectorField n) (z : Point n) :=
    φ z • q z - (B - v z) • testSpatialGradient φ z
  have hm := Measure.restrict_mono hCC' (le_rfl : (volume : Measure (Point n)) ≤ volume)
  obtain ⟨hu', hG'⟩ := hu.memLp_compact hU hC' hC'U
  obtain ⟨hWm, hWt⟩ := compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc.continuous hs hks hn hi hu'
  obtain ⟨hQm, hQt⟩ := compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0
    hbuffer hc.continuous hs hks hn hi hG'
  obtain ⟨hAm, hAt⟩ := compact_time_convolution_memLp_tendsto p.dual hC hC' hCC' hC'U hh0
    hbuffer hc.continuous hs hks hn hi hF
  simp only [smul_eq_mul] at hWm hWt
  change ∀ h ∈ Ioo 0 h0, MemLp (W h) p.q m at hWm
  change ∀ h ∈ Ioo 0 h0, MemLp (Q h) p.q m at hQm
  change ∀ h ∈ Ioo 0 h0, MemLp (A h) p.dual.q m at hAm
  change Tendsto (fun h => eLpNorm (fun z => W h z - u z) p.q m) (𝓝[>] 0) (𝓝 0) at hWt
  change Tendsto (fun h => eLpNorm (fun z => Q h z - G z) p.q m) (𝓝[>] 0) (𝓝 0) at hQt
  change Tendsto (fun h => eLpNorm (fun z => A h z - F z) p.dual.q m) (𝓝[>] 0) (𝓝 0) at hAt
  have hdφc := Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
    (hφ.of_le (by simp))
  have hdφs := Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ
  have hdφm : MemLp (testSpatialGradient φ) ∞ m :=
    (hdφc.memLp_of_hasCompactSupport hdφs).restrict C
  have hφm : MemLp (φ : Point n → ℝ) ∞ m :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict C
  have hVm {v : Point n → ℝ} {q : VectorField n} (hv : MemLp v p.q m) (hq : MemLp q p.q m) :
      MemLp (V v q) p.q m :=
    (hφm.smul hq).sub (((memLp_const B).sub hv).smul hdφm)
  have hVt : Tendsto (fun h => eLpNorm (fun z => V (W h) (Q h) z - V u G z) p.q m)
      (𝓝[>] 0) (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.const_mul (a := eLpNorm (φ : Point n → ℝ) ∞ m) hQt
      (Or.inr hφm.eLpNorm_ne_top)
    have h₂ := ENNReal.Tendsto.mul_const (b := eLpNorm (testSpatialGradient φ) ∞ m) hWt
      (Or.inr hdφm.eLpNorm_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      (by simpa only [mul_zero, zero_mul, add_zero] using h₁.add h₂)
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0)] with h hp hsmall
    let q : VectorField n := fun z => Q h z - G z
    let w : Point n → ℝ := fun z => W h z - u z
    have hq : MemLp q p.q m := (hQm h ⟨hp, hsmall⟩).sub (hG'.mono_measure hm)
    have hw : MemLp w p.q m := (hWm h ⟨hp, hsmall⟩).sub (hu'.mono_measure hm)
    have he : (fun z => V (W h) (Q h) z - V u G z) =
        (φ : Point n → ℝ) • q + w • testSpatialGradient φ := by
      funext z
      change V (W h) (Q h) z - V u G z =
        φ z • (Q h z - G z) + (W h z - u z) • testSpatialGradient φ z
      simp only [V, smul_sub, sub_smul]
      abel
    rw [he]
    have hq' : MemLp ((φ : Point n → ℝ) • q) p.q m := hφm.smul hq
    have hw' : MemLp (w • testSpatialGradient φ) p.q m := hw.smul hdφm
    exact (eLpNorm_add_le p.q_one_lt.le).trans
      (add_le_add (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p.q hφm.aestronglyMeasurable)
        (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top p.q hdφm.aestronglyMeasurable))
  have ht := Raw.tendsto_integral_dual_inner_of_eLpNorm p (l := 𝓝[>] 0) (μ := m)
    (Fs := A) (Vs := fun h => V (W h) (Q h)) (hF.mono_measure hm) (hVm (hu'.mono_measure hm) (hG'.mono_measure hm))
    (by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0)] with h hp hsmall
      exact ⟨hAm h ⟨hp, hsmall⟩, hVm (hWm h ⟨hp, hsmall⟩) (hQm h ⟨hp, hsmall⟩)⟩)
    hAt hVt
  have htime := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0,1) : Point n)))
  have htI : Integrable (fun z => |testTimeDerivative φ z|) m :=
    (htime.integrable_of_hasCompactSupport (hcφ.fderiv_apply ℝ (0,1))).abs.restrict (s := C)
  have htest (h : ℝ) (hh : h ∈ Ioo 0 h0) :
      (∫ z, inner ℝ (A h z) (V (W h) (Q h) z) ∂m) ≤
        2 * B * M * (∫ z, |testTimeDerivative φ z| ∂m) := by
    have hzero : HasEnergyOnOpen p U (0 : Point n → ℝ) (0 : VectorField n) := by
      simpa only [sub_self, Pi.zero_def] using hu.sub hu
    let f := fun z => φ z * signedTruncation B (W h z)
    let g := fun z => φ z • (if |W h z| < B then Q h z else 0) +
      signedTruncation B (W h z) • testSpatialGradient φ z
    obtain ⟨_, _, hf, hg, hfs, _, _⟩ := hu.signed_convolution_test_data hU hzero
      hC hC' hCC' hC'U hh0 hbuffer hc.continuous hs hks hn hi φ hφ hcφ hsφ hh hB
    have hfw := (hu.signed_convolution_test_approximation hU hzero
      hC hC' hCC' hC'U hh0 hbuffer hc.continuous hs hks hn hi φ hφ hcφ hsφ hh hB).1
    simp only [sub_zero, Pi.zero_apply] at hf hg hfs hfw
    change MemLp f 2 volume at hf
    change MemLp g p.q volume at hg
    change Function.support f ⊆ tsupport (φ : Point n → ℝ) at hfs
    change HasSpatialDistributionGradient f g at hfw
    let q := B • (φ : Point n → ℝ)
    have hq : ContDiff ℝ (⊤ : ℕ∞) q := hφ.const_smul B
    have hqc : HasCompactSupport q := hcφ.smul_left
    have hgradq : testSpatialGradient q = B • testSpatialGradient φ := by
      funext z
      exact Equation.LocalEnergy.Weak.testSpatialGradient_const_smul B φ hφ z
    have hfpos (z) : 0 ≤ (q - f) z := by
      change 0 ≤ B * φ z - φ z * signedTruncation B (W h z)
      have hr : signedTruncation B (W h z) ≤ B := max_le (by linarith) (min_le_right _ _)
      linarith only [mul_le_mul_of_nonneg_left hr (hφ₀ z)]
    have hfsub : Function.support (q - f) ⊆ tsupport (φ : Point n → ℝ) := by
      intro z hz
      by_contra hn
      have hzeroφ := image_eq_zero_of_notMem_tsupport hn
      exact hz (by simp [q, f, hzeroφ])
    obtain ⟨_, hDm, hWb, _⟩ :=
      hu.time_convolution_bounded_derivative hU hC hC' hC'U hbuffer hc hs hks hn hi hM hb hh
    have hrep' (ψ : Analysis.smoothTestSubmodule U) :
        (∫ z in U, weakIntegrand (fun z _ => F z) u 0 ψ z) =
          (∫ z : U, ψ.val z.val ∂μ) - ∫ z : U, ψ.val z.val ∂(0 : Measure U) := by
      simpa using hrep ψ
    have haction := nonneg_smoothed_action p hC hcφ hsφ hfsub
      ((hq.continuous.memLp_of_hasCompactSupport hqc).sub hf)
      ((Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hq hqc p.q volume).sub hg)
      hfpos (smooth_sub_spatial_distribution p hq hqc hf hg hfw) hDm (hAm h hh)
      (fun ψ hψ => by
        have htest := (time_convolution_residual_deriv hU hu μ 0 hrep' hC hC' hC'U hF hh0 hbuffer
          hc hs hks hn hi hb hM h hh ψ).2
        dsimp only at htest
        rw [Measure.zero_prod, Measure.map_zero, integral_zero_measure, sub_zero] at htest
        exact htest.symm ▸ integral_nonneg hψ)
    have hgrad : testSpatialGradient q - g =ᵐ[m] (fun z => -V (W h) (Q h) z) := by
      filter_upwards [hWb] with z hz
      have hlt : |W h z| < B := hz.trans_lt (lt_add_one M)
      have ha := abs_lt.mp hlt
      simp only [hgradq, Pi.sub_apply, Pi.smul_apply, g, if_pos hlt, signedTruncation,
        min_eq_left ha.2.le, max_eq_right ha.1.le, V, sub_smul]
      abel
    let ψ : Analysis.smoothTestSubmodule (interior C) := ⟨φ, hφ, hcφ, hsφ⟩
    obtain ⟨hDφ, hWφ, hIBP⟩ := hu.time_convolution_time_test hU hC hC' hC'U hbuffer hc hs hks hb hM hh ψ
    obtain ⟨hDT, _, _, hDTb⟩ := hu.signed_convolution_primitive hU hC hC' hC'U hbuffer
      hc hs hks hn hi hM hb φ hφ hcφ hsφ hh hB
    change Integrable (fun z => D h z * φ z) m at hDφ
    change Integrable (fun z => W h z * testTimeDerivative φ z) m at hWφ
    change (∫ z, D h z * φ z ∂m) = -∫ z, W h z * testTimeDerivative φ z ∂m at hIBP
    change Integrable (fun z => D h z * φ z * signedTruncation B (W h z)) m at hDT
    have hDqf : Integrable (fun z => D h z * (q - f) z) m := by
      refine ((hDφ.const_mul B).sub hDT).congr (Eventually.of_forall fun z => ?_)
      change B * (D h z * φ z) - D h z * φ z * signedTruncation B (W h z) = _
      simp only [q, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hDb : (∫ z, D h z * (q - f) z ∂m) ≤ 2 * B * M * (∫ z, |testTimeDerivative φ z| ∂m) := by
      have he : (fun z => D h z * (q - f) z) =
          (fun z => B * (D h z * φ z)) -
          fun z => D h z * φ z * signedTruncation B (W h z) := by
        funext z
        simp only [q, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he]
      refine (integral_sub (hDφ.const_mul B) hDT).le.trans ?_
      rw [integral_const_mul, hIBP]
      have hWt : (∫ z, -(W h z * testTimeDerivative φ z) ∂m) ≤
          ∫ z, M * |testTimeDerivative φ z| ∂m := by
        apply integral_mono_ae hWφ.neg (htI.const_mul M)
        filter_upwards [hWb] with z hz
        exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _))
      rw [integral_neg, integral_const_mul] at hWt
      have hb₁ := mul_le_mul_of_nonneg_left hWt hB.le
      linarith only [hb₁, (neg_le_abs _).trans hDTb]
    have hXi : Integrable (fun z => inner ℝ (A h z) (V (W h) (Q h) z)) m :=
      Analysis.Internal.integrable_dual_inner p (hAm h hh) (hVm (hWm h hh) (hQm h hh))
    have heq : (∫ z, D h z * (q - f) z + inner ℝ (A h z) ((testSpatialGradient q - g) z) ∂m) =
        (∫ z, D h z * (q - f) z ∂m) - ∫ z, inner ℝ (A h z) (V (W h) (Q h) z) ∂m := by
      calc
        _ = ∫ z, D h z * (q - f) z + -(inner ℝ (A h z) (V (W h) (Q h) z)) ∂m :=
          integral_congr_ae (hgrad.mono fun z hz => by rw [hz, inner_neg_right])
        _ = _ := by
          exact (integral_add hDqf hXi.neg).trans (by rw [integral_neg']; exact (sub_eq_add_neg _ _).symm)
    change 0 ≤ ∫ z, D h z * (q - f) z + inner ℝ (A h z) ((testSpatialGradient q - g) z) ∂m at haction
    rw [heq] at haction
    exact (sub_nonneg.mp haction).trans hDb
  have hineq : (∫ z, inner ℝ (F z) (V u G z) ∂m) ≤
      2 * B * M * (∫ z, |testTimeDerivative φ z| ∂m) := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0)] with h hp hsmall
    exact htest h ⟨hp, hsmall⟩
  have hE := Analysis.Internal.integrable_dual_inner p (hF.mono_measure hm)
    (hφm.smul (hG'.mono_measure hm))
  have hX := Analysis.Internal.integrable_dual_inner p (hF.mono_measure hm)
    (((memLp_const B).sub (hu'.mono_measure hm)).smul hdφm)
  simp only [V, inner_sub_right, Pi.smul_apply', Pi.sub_apply, real_inner_smul_right] at hineq hE hX
  rw [integral_sub hE hX] at hineq
  exact sub_le_iff_le_add.mp hineq

set_option maxHeartbeats 1500000 in
/-- Uniform local coercive energy for the bounded supersolutions of
`lem:penalty`, obtained from their positive residuals on a time buffer. -/
private theorem bounded_supersolution_gradient_power {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Point n)} (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M)
    (u : ℕ → Point n → ℝ) (G : ℕ → VectorField n)
    (hu : ∀ i, HasEnergyOnOpen p U (u i) (G i))
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ M)
    (μ : ℕ → Measure U) [∀ i, IsLocallyFiniteMeasure (μ i)]
    (hrep : ∀ i (ψ : Analysis.smoothTestSubmodule U),
      (∫ z in U, weakIntegrand A (u i) (G i) ψ z) = ∫ z : U, ψ.val z.val ∂μ i)
    (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, Integrable (fun z => ‖G i z‖ ^ p.val) (volume.restrict K) ∧
      (∫ z in K, ‖G i z‖ ^ p.val) ≤ B := by
  obtain ⟨ζ, dζ, C, C', κ, h0, hζ, hcζ, hdζ, hζ01, hζK, hsζ, hKC, hC, hCC', hC', hC'U,
    hκ, hcκ, hsκ, hκ₀, hκ₁, hh0, hbuffer, _⟩ := exists_difference_convolution_geometry hU hK hKU
  have hCC := hCC'.trans interior_subset
  have hCU := hCC.trans hC'U
  let m := (volume : Measure (Point n)).restrict C
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  obtain ⟨N, hN⟩ := exists_nat_ge p.val
  have hNpos : 0 < N := by exact_mod_cast p.pos.trans_le hN
  obtain ⟨Y, hY, hyoung⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p (N : ℝ) hN
  let φc : C_c(Point n, ℝ) :=
    ⟨⟨fun z => ζ z ^ N, hζ.continuous.pow N⟩, hcζ.comp_left (zero_pow hNpos.ne')⟩
  let φ := φc.toBoundedContinuousFunction
  have hφdef (z : Point n) : φ z = ζ z ^ N := rfl
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : Point n → ℝ) := hζ.pow _
  have hcφ : HasCompactSupport (φ : Point n → ℝ) := φc.hasCompactSupport
  have hsφ : tsupport (φ : Point n → ℝ) ⊆ interior C := by
    refine (closure_mono ?_).trans hsζ
    intro z hz hzero
    exact hz (by rw [hφdef, hzero, zero_pow hNpos.ne'])
  have hφ₀ (z : Point n) : 0 ≤ φ z := pow_nonneg (hζ01 z).1 _
  let B := M + 1
  let W := (B + M) * Λ / ν
  let S := fun z => ‖dζ z‖ ^ p.val
  let T := 2 * B * M * (∫ z in C, |testTimeDerivative φ z|)
  let E := ν * Y * W ^ p.val * (∫ z, S z ∂m)
  have hB : 0 < B := by dsimp [B]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hT : 0 ≤ T := by
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  have hSi : Integrable S m :=
    ((Real.continuous_rpow_const p.pos.le).comp dζ.continuous.norm).continuousOn.integrableOn_compact hC
  have hE : 0 ≤ E :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hpower {V : VectorField n} {m : Measure (Point n)} (hV : MemLp V p.q m) :
      Integrable (fun z => ‖V z‖ ^ p.val) m := by
    have hh := hV.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hh)
  refine ⟨(T + E) / (ν / 2), div_nonneg (add_nonneg hT hE) (by positivity), fun i => ?_⟩
  let F : VectorField n := fun z => A z (G i z)
  have hF := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self
    ((hu i).memLp_compact hU hC' hC'U).2
  have hF' : MemLp F p.dual.q m := hF.mono_measure (Measure.restrict_mono hCC le_rfl)
  have hrep' (ψ : Analysis.smoothTestSubmodule U) :
      (∫ z in U, weakIntegrand (fun z _ => F z) (u i) 0 ψ z) = ∫ z : U, ψ.val z.val ∂μ i :=
    hrep i ψ
  have hlower := lower_cutoff_energy hU (hu i) hM (hb i) (μ i) hrep'
    hC hC' hCC hC'U hF hh0 hbuffer hκ hcκ hsκ hκ₀ hκ₁ φ hφ hcφ hsφ hφ₀
  let P := fun z => φ z * ‖G i z‖ ^ p.val
  have hφm : MemLp (φ : Point n → ℝ) ∞ m :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict C
  have hG := ((hu i).memLp_compact hU hC hCU).2
  have hPi : Integrable P m :=
    ((hpower hG).mul_of_top_left hφm).congr (ae_of_all _ fun z => mul_comm _ _)
  have hEi : Integrable (fun z => φ z * inner ℝ (F z) (G i z)) m := by
    refine (Analysis.Internal.integrable_dual_inner p hF' (hφm.smul hG)).congr (ae_of_all _ fun z => ?_)
    exact real_inner_smul_right _ _ _
  have hlow : ν * (∫ z, P z ∂m) ≤ ∫ z, φ z * inner ℝ (F z) (G i z) ∂m := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hPi.const_mul _) hEi
    filter_upwards [ae_mono (Measure.restrict_le_self (s := C))
      (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    simpa only [P, F, mul_left_comm ν] using mul_le_mul_of_nonneg_left (hz (G i z)) (hφ₀ z)
  have hdφm : MemLp (testSpatialGradient φ) ∞ m :=
    ((Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hφ.of_le (by simp))).memLp_of_hasCompactSupport
      (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ)).restrict C
  have hXi : Integrable (fun z => (B - u i z) * inner ℝ (F z) (testSpatialGradient φ z)) m := by
    refine (Analysis.Internal.integrable_dual_inner p hF'
      (((memLp_const B).sub ((hu i).memLp_compact hU hC hCU).1).smul hdφm)).congr
        (ae_of_all _ fun z => ?_)
    exact real_inner_smul_right _ _ _
  have hcross : (∫ z, (B - u i z) * inner ℝ (F z) (testSpatialGradient φ z) ∂m) ≤
      (ν / 2) * (∫ z, P z ∂m) + E := by
    dsimp only [E]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hPi.const_mul _) (hSi.const_mul _)]
    apply integral_mono_ae hXi ((hPi.const_mul _).add (hSi.const_mul _))
    filter_upwards [ae_mono (Measure.restrict_mono hCU le_rfl) (hb i),
      ae_mono (Measure.restrict_le_self (s := C))
        (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hg
    have hNreal : (N : ℝ) - 1 = (N - 1 : ℕ) := by rw [Nat.cast_sub hNpos]; norm_num
    have hgrad : ‖testSpatialGradient φ z‖ = (N : ℝ) * ζ z ^ ((N : ℝ) - 1) * ‖dζ z‖ := by
      change ‖testSpatialGradient (fun z => ζ z ^ N) z‖ = _
      rw [test_spatial_gradient_pow (hζ.of_le (by simp)), ← hdζ, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hζ01 z).1 _)),
        hNreal, Real.rpow_natCast]
    have hcross₁ : (B - u i z) * inner ℝ (F z) (testSpatialGradient φ z) ≤
        ν * ((N : ℝ) * W * ‖G i z‖ ^ (p.val - 1) * ζ z ^ ((N : ℝ) - 1) * ‖dζ z‖) := by
      have hb₁ : |B - u i z| ≤ B + M := (abs_sub _ _).trans
        (add_le_add (by rw [abs_of_pos hB]) hz)
      calc
        _ ≤ |(B - u i z) * inner ℝ (F z) (testSpatialGradient φ z)| := le_abs_self _
        _ ≤ (B + M) * (‖F z‖ * ‖testSpatialGradient φ z‖) := by
          rw [abs_mul]
          exact mul_le_mul hb₁ (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          have he : ν * W = (B + M) * Λ := by
            dsimp [W]
            field_simp
          rw [hgrad]
          refine (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hg (G i z))
              (show 0 ≤ (N : ℝ) * ζ z ^ ((N : ℝ) - 1) * ‖dζ z‖ by
                exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hζ01 z).1 _)) (norm_nonneg _))) (by positivity)).trans_eq ?_
          calc
            _ = ((B + M) * Λ) * ((N : ℝ) * ‖G i z‖ ^ (p.val - 1) * ζ z ^ ((N : ℝ) - 1) * ‖dζ z‖) := by ring
            _ = _ := by rw [← he]; ring
    have hy := mul_le_mul_of_nonneg_left
      (hyoung W ‖G i z‖ (ζ z) ‖dζ z‖ hW (norm_nonneg _) (hζ01 z).1 (norm_nonneg _)) hν.le
    rw [Real.rpow_natCast, ← hφdef] at hy
    have hζp := Real.rpow_le_one (hζ01 z).1 (hζ01 z).2 (sub_nonneg.mpr hN)
    have he := mul_le_mul_of_nonneg_right hζp
      (show 0 ≤ ν * Y * W ^ p.val * ‖dζ z‖ ^ p.val by positivity)
    change _ ≤ (ν / 2) * P z + (ν * Y * W ^ p.val) * S z
    dsimp only [P, S]
    linarith only [hcross₁.trans hy, he]
  have hpowK := hpower ((hu i).memLp_compact hU hK hKU).2
  refine ⟨hpowK, ?_⟩
  have hPK : (∫ z in K, ‖G i z‖ ^ p.val) ≤ ∫ z, P z ∂m := by
    rw [show (∫ z in K, ‖G i z‖ ^ p.val) = ∫ z in K, P z from
      integral_congr_ae ((ae_restrict_mem hK.measurableSet).mono fun z hz => by
        simp only [P, hφdef, hζK z hz, one_pow, one_mul])]
    exact setIntegral_mono_set hPi
      (Eventually.of_forall fun z => mul_nonneg (hφ₀ z) (Real.rpow_nonneg (norm_nonneg _) _))
      (Eventually.of_forall (hKC.trans interior_subset))
  apply hPK.trans
  apply (le_div_iff₀ (show 0 < ν / 2 by positivity)).mpr
  change (∫ z, φ z * inner ℝ (F z) (G i z) ∂m) ≤
    T + ∫ z, (B - u i z) * inner ℝ (F z) (testSpatialGradient φ z) ∂m at hlower
  linarith only [hlow, hcross, hlower]


/-- Uniform local energy for the gradients of the Riesz sequence. -/
private theorem riesz_gradient_bound {n : ℕ} {p : Exponent} {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {U : Set (Point n)} (hU : IsOpen U) {B : ℝ} (hB : 0 ≤ B)
    (u : ℕ → Point n → ℝ) (G : ℕ → VectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ B)
    (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, MemLp (G i) p.q (volume.restrict K) ∧
      eLpNorm (G i) p.q (volume.restrict K) ≤ ENNReal.ofReal C := by
  let : ∀ i, IsLocallyFiniteMeasure (μ i) := fun i => (hu i).2.1
  obtain ⟨C, hC, henergy⟩ := bounded_supersolution_gradient_power p (ν := ν) (Λ := Λ)
    A hU hB u G (fun i => (hu i).1.rawEnergy) hb μ (fun i => (hu i).2.2.2) K hK hKU
  refine ⟨C ^ p.val⁻¹, Real.rpow_nonneg hC _, fun i => ?_⟩
  have hm := (((hu i).1.rawEnergy).memLp_compact hU hK hKU).2
  refine ⟨hm, ?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
    (henergy i).2 (inv_nonneg.mpr p.pos.le))

/-- Uniform local energy for the gradients of the Riesz sequence. -/
theorem _root_.PParabolic.Coefficient.Internal.rieszGradientBound {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {U : Set (Internal.RieszPoint n)} (hU : IsOpen U) {B : ℝ} (hB : 0 ≤ B)
    (u : ℕ → Internal.RieszPoint n → ℝ) (G : ℕ → Internal.RieszVectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ B)
    (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, MemLp (G i) p.q (volume.restrict K) ∧
      eLpNorm (G i) p.q (volume.restrict K) ≤ ENNReal.ofReal C :=
  riesz_gradient_bound (ν := ν) (Λ := Λ) A hU hB u G μ hu hb K hK hKU

/-- The structural growth bound upgrades a uniform gradient norm to a
uniform norm for the dual flux. -/
private theorem riesz_flux_norm_bound {n : ℕ} {p : Exponent} {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {m : Measure (Point n)} (hm : m ≤ volume)
    {G : VectorField n} (hG : MemLp G p.q m) {C : ℝ} (hC : 0 ≤ C)
    (hbound : eLpNorm G p.q m ≤ ENNReal.ofReal C) :
    eLpNorm (fun z => A z (G z)) p.dual.q m ≤ ENNReal.ofReal (Λ * C ^ (p.val - 1)) := by
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hg := ae_mono hm (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  calc
    _ ≤ eLpNorm (Λ • fun z => Equation.pFlux p (G z)) p.dual.q m := by
      apply eLpNorm_mono_ae (memLp_flux p (ν := ν) (Λ := Λ) A hm hG).aestronglyMeasurable
      filter_upwards [hg] with z hz
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hΛ.le, Equation.Internal.norm_pFlux]
        using hz (G z)
    _ = ENNReal.ofReal Λ * (eLpNorm G p.q m) ^ (p.val - 1) := by
      rw [eLpNorm_const_smul, Exponent.dual_q, Existence.Internal.eLpNorm_pFlux,
        Real.enorm_of_nonneg hΛ.le]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hΛ.le, ← ENNReal.ofReal_rpow_of_nonneg hC (sub_nonneg.mpr p.one_lt.le)]
      gcongr
      exact sub_nonneg.mpr p.one_lt.le

/-- Uniform local flux in the conjugate norm and in L¹. -/
private theorem riesz_flux_bounds {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {U : Set (Point n)} (G : ℕ → VectorField n)
    (hG : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (G i) p.q (volume.restrict K) ∧ eLpNorm (G i) p.q (volume.restrict K) ≤ ENNReal.ofReal C)
    (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) p.dual.q (volume.restrict K) ∧
      eLpNorm (fun z => A z (G i z)) p.dual.q (volume.restrict K) ≤ ENNReal.ofReal C ∧
      eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal D := by
  let m := (volume : Measure (Point n)).restrict K
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨B, hB, hbound⟩ := hG K hK hKU
  let C := Λ * B ^ (p.val - 1)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hC : 0 ≤ C := mul_nonneg hΛ.le (Real.rpow_nonneg hB _)
  let d := m univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.dual.q.toReal)
  have hd : d ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top m _)
    rw [ENNReal.toReal_one, one_div_one, p.dual.q_toReal]
    exact sub_nonneg.mpr ((div_le_iff₀ p.dual.pos).mpr (by simpa using p.dual.one_lt.le))
  refine ⟨C, C * d.toReal, hC, mul_nonneg hC ENNReal.toReal_nonneg, fun i => ?_⟩
  have hFi := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hbound i).1
  have hnorm := riesz_flux_norm_bound (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hbound i).1 hB (hbound i).2
  refine ⟨hFi, hnorm, ?_⟩
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hd]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.dual.q_one_lt.le hFi.aestronglyMeasurable).trans
    (by gcongr)

/-- Uniform local flux in the conjugate norm and in L¹. -/
theorem _root_.PParabolic.Coefficient.Internal.rieszFluxBounds {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {U : Set (Internal.RieszPoint n)} (G : ℕ → Internal.RieszVectorField n)
    (hG : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (G i) p.q (volume.restrict K) ∧ eLpNorm (G i) p.q (volume.restrict K) ≤ ENNReal.ofReal C)
    (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) p.dual.q (volume.restrict K) ∧
      eLpNorm (fun z => A z (G i z)) p.dual.q (volume.restrict K) ≤ ENNReal.ofReal C ∧
      eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal D :=
  riesz_flux_bounds p (ν := ν) (Λ := Λ) A G hG K hK hKU

/-- Compact Riesz masses are estimated with a smooth cutoff, the uniform
height, and the local L¹ flux bound. -/
private theorem riesz_mass_bound {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Point n)} (hU : IsOpen U) {B : ℝ} (hB : 0 ≤ B)
    (u : ℕ → Point n → ℝ) (G : ℕ → VectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ B)
    (hflux : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (fun z => A z (G i z)) 1 (volume.restrict K) ∧
      eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal C)
    (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (μ i).real (Subtype.val ⁻¹' K) ≤ C := by
  obtain ⟨χ, hχ, hχK⟩ := Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU hK hKU
  let L := tsupport χ.val
  let m := (volume : Measure (Point n)).restrict L
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr χ.property.2.1.measure_lt_top.ne
  obtain ⟨D, hD, hF⟩ := hflux L χ.property.2.1 χ.property.2.2
  let : ∀ i, IsLocallyFiniteMeasure (μ i) := fun i => (hu i).2.1
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe] using hKU)
  have hct : Continuous (testTimeDerivative χ.val) :=
    (χ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcg := Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
    (χ.property.1.of_le (by simp))
  obtain ⟨Bt, hBt⟩ := hct.bounded_above_of_compact_support (χ.property.2.1.fderiv_apply ℝ (0,1))
  obtain ⟨Bg, hBg⟩ := hcg.bounded_above_of_compact_support
    (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient χ.property.2.1)
  have hBt₀ := (norm_nonneg _).trans (hBt (0 : Point n))
  have hBg₀ := (norm_nonneg _).trans (hBg (0 : Point n))
  refine ⟨m.real univ * (B * Bt) + Bg * D, by positivity, fun i => ?_⟩
  have hplateau : (μ i).real (Subtype.val ⁻¹' K) ≤ ∫ z : U, χ.val z.val ∂μ i := by
    calc
      _ = ∫ z in (Subtype.val ⁻¹' K : Set U), χ.val z.val ∂μ i := by
        rw [setIntegral_congr_fun hK'.measurableSet (g := fun _ => (1 : ℝ))]
        · simp
        · intro z hz
          exact (subset_of_mem_nhdsSet hχK) hz
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun z => (hχ z.val).1)
        (Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest (μ i) χ)
  refine hplateau.trans ?_
  have hout (z : Point n) (hz : z ∉ L) : weakIntegrand A (u i) (G i) χ z = 0 :=
    weakIntegrand_eq_zero_of_notMem_tsupport hz
  rw [← (hu i).2.2.2 χ, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => hout z (fun h => hz (χ.property.2.2 h))), ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hi := ((hu i).1.integrableTests χ).mono_measure (Measure.restrict_mono χ.property.2.2 le_rfl)
  let F : VectorField n := fun z => A z (G i z)
  have hFi := memLp_one_iff_integrable.mp (hF i).1
  have hnorm : (∫ z, ‖F z‖ ∂m) ≤ D := by
    rw [integral_norm_eq_lintegral_enorm hFi.1, ← eLpNorm_one_eq_lintegral_eNorm hFi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hD (hF i).2
  have hconst : Integrable (fun _ : Point n => B * Bt) m := integrable_const _
  have hmajor := hconst.add (hFi.norm.const_mul Bg)
  have hbd := integral_mono_ae hi hmajor (by
    filter_upwards [ae_mono (Measure.restrict_mono χ.property.2.2 le_rfl) (hb i)] with z hz
    have ht : -(u i z) * testTimeDerivative χ.val z ≤ B * Bt := by
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_neg]
        exact mul_le_mul hz (hBt z) (abs_nonneg _) hB)
    have hs : inner ℝ (F z) (testSpatialGradient χ.val z) ≤ Bg * ‖F z‖ :=
      (real_inner_le_norm _ _).trans (by
        rw [mul_comm Bg]
        exact mul_le_mul_of_nonneg_left (hBg z) (norm_nonneg _))
    exact add_le_add ht hs)
  change (∫ z, weakIntegrand A (u i) (G i) χ z ∂m) ≤ ∫ z, B * Bt + Bg * ‖F z‖ ∂m at hbd
  rw [integral_add hconst (hFi.norm.const_mul Bg), integral_const, integral_const_mul, smul_eq_mul] at hbd
  exact hbd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hBg₀))

/-- Compact Riesz masses are estimated with a smooth cutoff, the uniform
height, and the local L¹ flux bound. -/
theorem _root_.PParabolic.Coefficient.Internal.rieszMassBound {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Internal.RieszPoint n)} (hU : IsOpen U) {B : ℝ} (hB : 0 ≤ B)
    (u : ℕ → Internal.RieszPoint n → ℝ) (G : ℕ → Internal.RieszVectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ B)
    (hflux : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (fun z => A z (G i z)) 1 (volume.restrict K) ∧
      eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal C)
    (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (μ i).real (Subtype.val ⁻¹' K) ≤ C :=
  riesz_mass_bound hU hB u G μ hu hb hflux K hK hKU

/-- The signed difference estimate with the original two Riesz measures. -/
private theorem riesz_defect_band {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] {U : Set (Point n)} (hU : IsOpen U)
    {M : ℝ} (hM : 0 ≤ M) (u : ℕ → Point n → ℝ) (G : ℕ → VectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ M)
    (hflux : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (fun z => A z (G i z)) p.dual.q (volume.restrict K) ∧
      eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal C)
    (hmass : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (μ i).real (Subtype.val ⁻¹' K) ≤ C)
    (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : ℕ) {e : ℝ}, 0 < e →
      (∫ z in K ∩ {z | |u i z - u j z| < e},
        inner ℝ (A z (G i z) - A z (G j z)) (G i z - G j z)) ≤ C * e := by
  obtain ⟨ζ,dζ,C,C',κ,h0,hζ,hcζ,hdζ,hζ01,hζK,hsζ,hKC,hC,hCC',hC',hC'U,
    hκ,hcκ,hκS,hκ0,hκ1,hh0,hbuffer,_⟩ := exists_difference_convolution_geometry hU hK hKU
  have hKC₀ := hKC.trans interior_subset
  have hCC := hCC'.trans interior_subset
  have hCU := hCC.trans hC'U
  let m := (volume : Measure (Point n)).restrict C
  obtain ⟨B, hB, hF⟩ := hflux C hC hCU
  obtain ⟨_, _, hF'⟩ := hflux C' hC' hC'U
  obtain ⟨J, hJ, hsource⟩ := hmass C' hC' hC'U
  let : ∀ i, IsLocallyFiniteMeasure (μ i) := fun i => (hu i).2.1
  let T := ∫ z in C, |testTimeDerivative ζ z|
  let R := ‖ζ‖ * (2 * J) + 2 * M * T + 2 * B * ‖dζ‖
  refine ⟨R, ?_, ?_⟩
  · have hT : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
    dsimp only [R]
    positivity
  intro i j e he
  let f : VectorField n := fun z => A z (G i z) - A z (G j z)
  let gap := fun z => inner ℝ (f z) (G i z - G j z)
  let w := fun z => u i z - u j z
  have hrep (φ : Analysis.smoothTestSubmodule U) :
      (∫ z in U, weakIntegrand (fun z _ => f z) (u i - u j) 0 φ z) =
        (∫ z : U, φ.val z.val ∂μ i) - ∫ z : U, φ.val z.val ∂μ j := by
    have heq : weakIntegrand (fun z _ => f z) (u i - u j) 0 φ =
        weakIntegrand A (u i) (G i) φ - weakIntegrand A (u j) (G j) φ := by
      funext z
      simp only [weakIntegrand, Pi.sub_apply, f, inner_sub_left]
      ring
    rw [heq]
    simp only [Pi.sub_apply]
    rw [integral_sub ((hu i).1.integrableTests φ) ((hu j).1.integrableTests φ),
      (hu i).2.2.2 φ, (hu j).2.2.2 φ]
  obtain ⟨hEi, _, hBd⟩ := abs_integral_signed_band_add_cutoff_le hU
    (hu i).1.rawEnergy (hu j).1.rawEnergy hM (hb i) (hb j) (μ i) (μ j) hrep hC hC' hCC hC'U
    ((hF' i).1.sub (hF' j).1) hh0 hbuffer hκ hcκ hκS hκ0 hκ1 ζ hζ hcζ hsζ dζ hdζ he
  have hWm := (((hu i).1.rawEnergy.sub (hu j).1.rawEnergy).memLp_compact hU hC hCU).1.aestronglyMeasurable
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hfI : MemLp f 1 m := ((hF i).1.sub (hF j).1).mono_exponent p.dual.q_one_lt.le
  have hfn : (eLpNorm f 1 m).toReal ≤ 2 * B := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [two_mul, ENNReal.ofReal_add hB hB]
    exact (eLpNorm_sub_le le_rfl).trans
      (add_le_add (hF i).2 (hF j).2)
  have hXb := (signed_flux_cutoff_bound hfI hWm dζ he).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfn he.le) (norm_nonneg _))
  have hEd : (∫ z, ζ z * (if |w z| < e then gap z else 0) ∂m) ≤ R * e := by
    have hb' := (le_abs_self _).trans hBd
    have hX := (neg_le_abs _).trans hXb
    have hJ' : (μ i).real (Subtype.val ⁻¹' C') + (μ j).real (Subtype.val ⁻¹' C') ≤ 2 * J := by
      linarith only [hsource i, hsource j]
    have hJ'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ' (norm_nonneg ζ)) he.le
    dsimp only [R,T]
    linarith only [hb', hX, hJ'']
  have hgap (m' : Measure (Point n)) (hle : m' ≤ volume) : ∀ᵐ z ∂m', 0 ≤ gap z := by
    filter_upwards [ae_mono hle (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    by_cases h : G i z = G j z
    · simp [gap, f, h]
    · exact (hz _ _ h).le
  have hEi' : Integrable (fun z => ζ z * (if |w z| < e then max 0 (gap z) else 0)) m := by
    refine hEi.congr ?_
    filter_upwards [hgap m Measure.restrict_le_self] with z hz
    change ζ z * (if |w z| < e then gap z else 0) = _
    rw [max_eq_right hz]
  calc
    _ = ∫ z in K ∩ {z | |w z| < e}, max 0 (gap z) :=
      integral_congr_ae ((hgap _ Measure.restrict_le_self).mono fun _ hz => (max_eq_right hz).symm)
    _ ≤ ∫ z, ζ z * (if |w z| < e then max 0 (gap z) else 0) ∂m :=
      compact_band_integral_le_cutoff hK hC hKC₀ hWm (fun _ => le_max_left _ _) ζ
        (fun z => (hζ01 z).1) hζK e hEi'
    _ = ∫ z, ζ z * (if |w z| < e then gap z else 0) ∂m :=
      integral_congr_ae ((hgap m Measure.restrict_le_self).mono fun _ hz => by simp only [max_eq_right hz])
    _ ≤ _ := hEd

/-- The signed difference estimate with the original two Riesz measures. -/
theorem _root_.PParabolic.Coefficient.Internal.rieszDefectBand {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] {U : Set (Internal.RieszPoint n)} (hU : IsOpen U)
    {M : ℝ} (hM : 0 ≤ M) (u : ℕ → Internal.RieszPoint n → ℝ)
    (G : ℕ → Internal.RieszVectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i, ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ M)
    (hflux : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (fun z => A z (G i z)) p.dual.q (volume.restrict K) ∧
      eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal C)
    (hmass : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (μ i).real (Subtype.val ⁻¹' K) ≤ C)
    (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : ℕ) {e : ℝ}, 0 < e →
      (∫ z in K ∩ {z | |u i z - u j z| < e},
        inner ℝ (A z (G i z) - A z (G j z)) (G i z - G j z)) ≤ C * e :=
  riesz_defect_band p (ν := ν) (Λ := Λ) A hU hM u G μ hu hb hflux hmass K hK hKU

/-- A uniform higher-exponent norm gives uniform integrability at exponent one. -/
private theorem unifIntegrable_one_of_bounded_eLpNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : Exponent)
    (f : ℕ → α → E) (hf : ∀ j, MemLp (f j) p.q μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ j, eLpNorm (f j) p.q μ ≤ ENNReal.ofReal C) :
    UnifIntegrable f 1 μ := by
  let r : ℝ := 1-1/p.val
  have hr : 0 < r := by
    dsimp only [r]
    exact sub_pos.mpr ((div_lt_iff₀ p.pos).mpr (by simpa only [one_mul] using p.one_lt))
  apply unifIntegrable_iff'.2
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨1, zero_lt_one, fun _ _ _ _ => he ▸ le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  let δ : ℝ := (ε.toReal / (C+1)) ^ r⁻¹
  have hCp : 0 < C+1 := by linarith only [hC]
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hεr hCp) _
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, ?_⟩
  intro j s hs hμs
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) p.q_one_lt.le
    (hf j).aestronglyMeasurable.restrict
  have hrest : eLpNorm (f j) p.q (μ.restrict s) ≤ ENNReal.ofReal C :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound j)
  have hμs' : (μ.restrict s) univ ≤ ENNReal.ofReal δ := by simpa only [Measure.restrict_apply_univ] using hμs
  have hrpow : δ^r = ε.toReal/(C+1) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (div_pos hεr hCp).le,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  have heq : (ENNReal.ofReal C)*(ENNReal.ofReal δ)^r = ENNReal.ofReal (C*δ^r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hδ.le hr.le,ENNReal.ofReal_mul hC]
  calc
    eLpNorm (f j) 1 (μ.restrict s) ≤ eLpNorm (f j) p.q (μ.restrict s) * (μ.restrict s) univ^r := by
      simpa only [ENNReal.toReal_one,one_div_one,p.q_toReal,r] using hcomp
    _ ≤ ENNReal.ofReal C*(ENNReal.ofReal δ)^r := mul_le_mul hrest (ENNReal.rpow_le_rpow hμs' hr.le) (by positivity) (by positivity)
    _ = ENNReal.ofReal (C*(ε.toReal/(C+1))) := by rw [heq,hrpow]
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hCp).mpr
      rw [mul_add, mul_one, mul_comm C]
      exact le_add_of_nonneg_right hεr.le)
    _ = ε := ENNReal.ofReal_toReal he
/-- The lower exponent Vitali upgrade used for gradients and for fluxes. -/
private theorem tendsto_eLpNorm_one_of_bounded_eLpNorm_local {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ] (p : Exponent)
    (f : ℕ → α → E) (g : α → E) (hf : ∀ j, MemLp (f j) p.q μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ j, eLpNorm (f j) p.q μ ≤ ENNReal.ofReal C)
    (hlim : TendstoInMeasure μ f atTop g) :
    MemLp g p.q μ ∧
      Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 μ) atTop (𝓝 0) := by
  have hm (j : ℕ) := (hf j).aestronglyMeasurable
  have hg : MemLp g p.q μ := (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    ((eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) hlim hm).trans_lt
      ENNReal.ofReal_lt_top)
  refine ⟨hg,?_⟩
  exact tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    hm (hg.mono_exponent p.q_one_lt.le)
    (unifIntegrable_one_of_bounded_eLpNorm μ p f hf C hC hbound) hlim

/-- The lower exponent Vitali upgrade used for gradients and for fluxes. -/
theorem _root_.PParabolic.Coefficient.Internal.tendsto_eLpNorm_one_of_bounded_eLpNorm
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ] (p : Exponent)
    (f : ℕ → α → E) (g : α → E) (hf : ∀ j, MemLp (f j) p.q μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ j, eLpNorm (f j) p.q μ ≤ ENNReal.ofReal C)
    (hlim : TendstoInMeasure μ f atTop g) :
    MemLp g p.q μ ∧
      Tendsto (fun j => eLpNorm (fun z => f j z - g z) 1 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_one_of_bounded_eLpNorm_local μ p f g hf C hC hbound hlim

end

end PParabolic.Coefficient.Internal
