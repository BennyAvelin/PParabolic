/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.ContinuousPositiveBounds
public import PParabolic.Analysis.TestFunctions.OpenCarrierMeasure
public import PParabolic.Analysis.TestFunctions.SmoothCarrierEquivalence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory
namespace Wiener.PotentialTheory.SmoothFunctionalMeasure
end Wiener.PotentialTheory.SmoothFunctionalMeasure


/-! Positive linear functionals on smooth tests are represented by regular measures. -/

public section

open Set Filter MeasureTheory
open scoped Topology CompactlySupported BoundedContinuousFunction

namespace Wiener.PotentialTheory.SmoothFunctionalMeasure

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
  (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
  (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)
  (hU : IsOpen U)

/-- The positive linear extension on the intrinsic continuous compact tests of U. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension : C_c(U, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ ((PParabolic.Analysis.Internal.PotentialTheory.extensionLinear T hT hU).comp (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU)) (by
    intro f hf
    apply PParabolic.Analysis.Internal.PotentialTheory.extensionValue_nonneg T hT hU
    intro x
    change 0 ≤ PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x
    by_cases hx : x ∈ U
    · rw [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU f x hx]
      exact hf ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU f h))])

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension_smooth (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) = T φ := by
  change PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ)) = T φ
  have hback : PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) =
      PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest φ := by
    apply Subtype.ext
    ext x
    exact congrFun (congrArg Subtype.val ((PParabolic.Analysis.Internal.PotentialTheory.smoothTestLinearEquiv hU).symm_apply_apply φ)) x
  rw [hback]
  exact PParabolic.Analysis.Internal.PotentialTheory.extensionValue_smooth T hT hU φ

/-- Compact continuous tests are integrable for every locally finite competitor measure. -/
private theorem integrable_restrictContinuousTest (μ : Measure U) [IsLocallyFiniteMeasure μ]
    (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) : Integrable (fun z : U ↦ f.val z.val) μ :=
  (PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest f).integrable

/-- Smooth tests are integrable for every locally finite competitor measure. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest (μ : Measure U) [IsLocallyFiniteMeasure μ]
    (φ : PParabolic.Analysis.smoothTestSubmodule U) : Integrable (fun z : U ↦ φ.val z.val) μ :=
  (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ).integrable

/-- Agreement on every smooth test implies agreement on every continuous compact
test by density. -/
private theorem competitor_continuous_agreement (μ : Measure U) [IsLocallyFiniteMeasure μ]
    (hμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, T φ = ∫ z : U, φ.val z.val ∂μ)
    (f : C_c(U, ℝ)) :
    PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU f = ∫ z : U, f z ∂μ := by
  let : LocallyCompactSpace U := (PParabolic.Analysis.Internal.PotentialTheory.open_subtype_topology hU).2.1
  let F : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U →ₗ[ℝ] ℝ :=
    (CompactlySupportedContinuousMap.integralPositiveLinearMap μ).toLinearMap.comp
      PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest
  have hF : ∀ g : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U, (∀ x, 0 ≤ g.val x) → 0 ≤ F g := by
    intro g hg
    exact integral_nonneg (fun z : U ↦ hg z.val)
  have hagree (φ : PParabolic.Analysis.smoothTestSubmodule U) : F (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest φ) = T φ :=
    (hμ φ).symm
  have huniq := PParabolic.Analysis.Internal.PotentialTheory.positive_extension_unique F hF hU T hT hagree (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f)
  change PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f) = ∫ z : U, f z ∂μ
  rw [← huniq]
  change (∫ z : U, PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f) z ∂μ) = _
  rw [PParabolic.Analysis.Internal.PotentialTheory.restrict_extendContinuousTest]

/-- Assuming `T` is nonnegative on nonnegative smooth tests (`hT`), there is a
unique locally finite regular measure representing `T` on smooth tests. The
dimension premise is retained, although the argument works in every finite dimension. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.existsUnique_regularMeasure_of_positive_smoothTest
    (n : ℕ) (_hn : 2 ≤ n) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z : PParabolic.Space n × ℝ, 0 ≤ φ.val z) → 0 ≤ T φ) :
    ∃! μ : Measure U,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          T φ = ∫ z : U, φ.val z.val ∂μ := by
  let : LocallyCompactSpace U := (PParabolic.Analysis.Internal.PotentialTheory.open_subtype_topology hU).2.1
  let Λ := PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension T hT hU
  refine ⟨RealRMK.rieszMeasure Λ, ⟨by infer_instance, by infer_instance, ?_⟩, ?_⟩
  · intro φ
    calc
      T φ = Λ (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) := (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.positiveContinuousExtension_smooth T hT hU φ).symm
      _ = ∫ z : U, PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ z ∂(RealRMK.rieszMeasure Λ) :=
        (RealRMK.integral_rieszMeasure Λ (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ)).symm
      _ = _ := rfl
  · intro μ hμ
    let : IsLocallyFiniteMeasure μ := hμ.1
    let : Measure.Regular μ := hμ.2.1
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [RealRMK.integral_rieszMeasure]
    exact (Wiener.PotentialTheory.SmoothFunctionalMeasure.competitor_continuous_agreement T hT hU μ hμ.2.2 f).symm

end Wiener.PotentialTheory.SmoothFunctionalMeasure
