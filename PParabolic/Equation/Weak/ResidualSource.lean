/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
public import PParabolic.Analysis.TestFunctions.PositiveSmoothFunctionalMeasureProvider
public import PParabolic.Analysis.TestFunctions.SmoothCarrierEquivalence
import PParabolic.Analysis.TestFunctions.SourceContracts
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology CompactlySupported
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_positive_residual {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U)) ∧
      ∃ L : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ,
        (∀ φ, L φ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) → 0 ≤ L φ) := by
  exact PParabolic.IsWeakSupersolution.Internal.exists_positive_residual p U hU u hu

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_residual_order_zero {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U)) ∧
      ∃ χ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, χ.val y ∈ Icc 0 1) ∧
        (∀ᶠ y in 𝓝ˢ K, χ.val y = 1) ∧
        0 ≤ (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, tsupport φ.val ⊆ K →
          |∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y| ≤
            (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y) * ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ‖ := by
  obtain ⟨G, hG, hi, L, hL, hpos⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_positive_residual p U hU u hu
  obtain ⟨χ, hχ, hχK, hχ0, hbound⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.exists_order_zero_bound L hpos hU hK hKU
  refine ⟨G, hG, hi, χ, hχ, hχK, ?_, ?_⟩
  · simpa only [hL] using hχ0
  · intro φ hφ
    have h := hbound φ ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ‖ hφ (norm_nonneg _) (fun y => by
      simpa only [Real.norm_eq_abs, PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF_apply] using
        (PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ).norm_coe_le_norm y)
    simpa only [hL, mul_comm] using h

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_residual_measure {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U)) ∧
      (∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = ∫ y : U, φ.val y.val ∂μ) ∧
      (∀ f : PParabolic.Analysis.Internal.PotentialTheory.intrinsicSmoothTestSubmodule hU,
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTestLinear hU φ = f →
          (PParabolic.Analysis.Internal.PotentialTheory.extendSmoothTestLinear hU f).val = φ.val ∧
          (∀ y ∈ U, fderiv ℝ (PParabolic.Analysis.Internal.PotentialTheory.extendSmoothTestLinear hU f).val y =
            fderiv ℝ φ.val y) ∧
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Analysis.Internal.PotentialTheory.extendSmoothTestLinear hU f) y) =
            ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ∧
      (∀ (ν : Measure U), IsLocallyFiniteMeasure ν → ∀ (K : Set U), IsCompact K →
        ∀ (f : C_c(U, ℝ)), tsupport f ⊆ K →
        ∀ (g : ℕ → C_c(U, ℝ)), (∀ j, tsupport (g j) ⊆ K) →
          Tendsto (fun j => ‖(g j - f).toBoundedContinuousFunction‖) atTop (𝓝 0) →
          ν K < ⊤ ∧ Integrable f ν ∧ (∀ j, Integrable (g j) ν) ∧
          (∀ j, |∫ y : U, (g j - f) y ∂ν| ≤
            (ν K).toReal * ‖(g j - f).toBoundedContinuousFunction‖) ∧
          Tendsto (fun j => ∫ y : U, (g j - f) y ∂ν) atTop (𝓝 0)) := by
  obtain ⟨G, hG, hi, L, hL, hpos⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_positive_residual p U hU u hu
  obtain ⟨μ, hμ, huniq⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.existsUnique_regularMeasure_continuous_extension hU L hpos
  refine ⟨G, hG, hi, ?_, ?_, ?_⟩
  · refine ⟨μ, ⟨hμ.1, hμ.2.1, ?_⟩, ?_⟩
    · intro φ
      rw [← hL φ, ← PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension_smooth L hpos hU φ]
      exact hμ.2.2 (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ)
    · intro ν hν
      let : IsLocallyFiniteMeasure ν := hν.1
      apply huniq ν
      refine ⟨hν.1, hν.2.1, ?_⟩
      exact PParabolic.Analysis.Internal.PotentialTheory.competitor_continuous_agreement_source hU L hpos ν
        (fun φ => (hL φ).trans (hν.2.2 φ))
  · intro f φ hf
    have he : PParabolic.Analysis.Internal.PotentialTheory.extendSmoothTestLinear hU f = φ := by
      rw [← hf]
      exact (PParabolic.Analysis.Internal.PotentialTheory.smoothTestLinearEquiv hU).symm_apply_apply φ
    rw [he]
    exact ⟨rfl, fun _ _ => rfl, rfl⟩
  · intro ν hν K hK f hf g hg hlim
    let : IsLocallyFiniteMeasure ν := hν
    exact PParabolic.Analysis.Internal.PotentialTheory.compact_integral_source ν hK f hf g hg hlim

end Wiener.LocalEnergy.Weak
