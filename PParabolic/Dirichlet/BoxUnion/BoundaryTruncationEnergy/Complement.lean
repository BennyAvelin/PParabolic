/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Supersolutions.Majorants
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A constant minus a subsolution is a raw supersolution with the same negated gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.subsolution_constant_complement_raw {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (v : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hv : PParabolic.IsWeakSubsolution p U v)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v G) (H : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => H-v z) (fun z => -G z) := by
  obtain ⟨G0,hG0,hsub⟩ := hv.2
  obtain ⟨_C,_hCm,_hCE,_hCi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU v hv.1
  have hGG : G0 =ᵐ[volume.restrict U] G :=
    (huniq G0 hG0.1 hG0.2).1.symm.trans (huniq G hG.1 hG.2).1
  have hsign (φ : PParabolic.Analysis.smoothTestSubmodule U) (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) ≤ 0 := by
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val := by
      filter_upwards [hGG] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    rw [integral_congr_ae he]
    exact hsub φ hφ
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => -v z) (fun z => -G z) :=
    PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hv.1.1.neg
      (PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG)
  have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => H-v z) (fun z => -G z) := by
    refine ⟨?_, hraw.2.1, ?_⟩
    · exact aestronglyMeasurable_const.sub hv.1.1
    · intro D hD hDc a b hab hDU
      have he := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := (hraw.2.2 D hD hDc a b hab hDU))
        (hDc.isBounded.subset subset_closure) H)
      simpa only [sub_eq_add_neg, add_comm] using he
  refine ⟨henergy, ?_⟩
  intro φ hφ
  have hGint : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict U) :=
    (huniq G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2 |>.1
  have hdtprod : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hdt : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) (volume.restrict U) := by
    have hg : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
      rw [Measure.volume_eq_prod]
      exact hdtprod
    exact hg.mono_measure Measure.restrict_le_self
  have hzero : (∫ z, (-H) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 := by
    have hg : (∫ z, (-H) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
      rw [Measure.volume_eq_prod]
      simpa only [Measure.restrict_univ] using
        PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
          (φ.property.1.of_le (by simp)) φ.property.2.1 univ (-H)
    have he : (∫ z, (-H) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) =
        ∫ z, (-H) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))
      simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
    rw [he, hg]
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => H-v z) (fun z => -G z) φ.val =
      fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z + (-H) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.pFlux, norm_neg, smul_neg, inner_neg_left]
    ring
  have hi : (∫ z, -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z + (-H) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂volume.restrict U) = -(∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z ∂volume.restrict U) +
        (∫ z, (-H) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) := by
    simpa only [Pi.neg_apply, integral_neg] using integral_add hGint.neg (hdt.const_mul (-H))
  rw [heq, hi, hzero, add_zero]
  exact neg_nonneg.mpr (hsign φ hφ)
end Wiener.Resolutivity.Dirichlet
