/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.ResidualSource
import PParabolic.Analysis.TestFunctions.SourceContracts
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology CompactlySupported
namespace Wiener.PotentialTheory

private theorem source_carrier_extension_and_measure {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) → 0 ≤ T φ) :
    (∃! L : C_c(U, ℝ) →ₚ[ℝ] ℝ,
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, L (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) = T φ) ∧
    (∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, T φ = ∫ y : U, φ.val y.val ∂μ) := by
  constructor
  · refine ⟨PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU,
      PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension_smooth T hT hU, ?_⟩
    intro L hL
    have he (f : C_c(U, ℝ)) :
        L f = PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU f := by
      let F := L.toLinearMap.comp PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest
      have hF : ∀ g : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U, (∀ x, 0 ≤ g.val x) → 0 ≤ F g := by
        intro g hg
        exact L.map_nonneg (fun y : U => hg y.val)
      have ha (φ : PParabolic.Analysis.smoothTestSubmodule U) : F (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest φ) = T φ := hL φ
      have H := PParabolic.Analysis.Internal.PotentialTheory.positive_extension_unique F hF hU T hT ha (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f)
      change L f = PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f)
      simpa only [F, LinearMap.comp_apply, PParabolic.Analysis.Internal.PotentialTheory.restrict_extendContinuousTest,
        PositiveLinearMap.coe_toLinearMap] using H
    ext f
    exact he f
  · obtain ⟨μ, hμ, huniq⟩ := PParabolic.Analysis.Internal.PotentialTheory.existsUnique_regularMeasure_continuous_extension hU T hT
    refine ⟨μ, ⟨hμ.1, hμ.2.1, ?_⟩, ?_⟩
    · intro φ
      rw [← PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension_smooth T hT hU φ]
      exact hμ.2.2 (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ)
    · intro ν hν
      let : IsLocallyFiniteMeasure ν := hν.1
      exact huniq ν ⟨hν.1, hν.2.1,
        PParabolic.Analysis.Internal.PotentialTheory.competitor_continuous_agreement_source hU T hT ν hν.2.2⟩

theorem _root_.PParabolic.Supersolutions.Internal.PotentialTheory.source_supersolution_carrier_application {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U)) ∧
      ∃ T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ,
        (∀ φ, T φ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ∧
        (∃! L : C_c(U, ℝ) →ₚ[ℝ] ℝ,
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, L (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) = T φ) ∧
        (∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
              ∫ y : U, φ.val y.val ∂μ) := by
  obtain ⟨G, hG, hi, T, hT, hp⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_positive_residual p U hU u hu
  obtain ⟨he, hm⟩ := Wiener.PotentialTheory.source_carrier_extension_and_measure U hU T hp
  exact ⟨G, hG, hi, T, hT, he, by simpa only [hT] using hm⟩

end Wiener.PotentialTheory
