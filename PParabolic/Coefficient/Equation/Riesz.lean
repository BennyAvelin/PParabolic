/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.UniformTestCarrier
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure

/-! Positive smooth test functionals and Riesz representation on open carriers. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory
open scoped CompactlySupported Topology

namespace PParabolic.Coefficient.Internal

open Analysis.Internal.PotentialTheory
open Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure

variable {n : ℕ}

/-- On an open carrier a positive linear functional on compactly supported smooth tests is locally
of order zero and extends uniquely to a positive functional on compactly supported continuous
tests. -/
theorem positiveSmoothOrderZeroExtension (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (T : Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) → 0 ≤ T φ) :
    (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ χ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ χ.val z) ∧
        (∀ z ∈ K, χ.val z = 1) ∧ ∀ φ : Analysis.smoothTestSubmodule U,
          tsupport φ.val ⊆ K → |T φ| ≤ T χ * ‖smoothTestToBCF φ‖) ∧
    (∃! L : C_c(U, ℝ) →ₗ[ℝ] ℝ, (∀ f : C_c(U, ℝ), (∀ z, 0 ≤ f z) → 0 ≤ L f) ∧
      ∀ φ : Analysis.smoothTestSubmodule U, L (restrictSmoothTest φ) = T φ) := by
  constructor
  · intro K hK hKU
    obtain ⟨χ, hχ, hχK, _, hbound⟩ := exists_order_zero_bound T hT hU hK hKU
    refine ⟨χ, fun z ↦ (hχ z).1, fun z hz ↦ hχK.self_of_nhdsSet z hz, ?_⟩
    intro φ hφK
    rw [mul_comm]
    refine hbound φ _ hφK (norm_nonneg _) (fun z ↦ ?_)
    simpa only [Real.norm_eq_abs, smoothTestToBCF_apply] using
      (smoothTestToBCF φ).norm_coe_le_norm z
  · let Λ := positiveContinuousExtension T hT hU
    refine ⟨Λ.toLinearMap, ⟨?_, positiveContinuousExtension_smooth T hT hU⟩, ?_⟩
    · intro f hf
      exact Λ.map_nonneg (CompactlySupportedContinuousMap.le_def.mpr hf)
    · intro L hL
      let F := L.comp (restrictContinuousTest (U := U))
      have hF (g : continuousTestSubmodule U) (hg : ∀ z, 0 ≤ g.val z) : 0 ≤ F g :=
        hL.1 (restrictContinuousTest g) (fun z ↦ hg z.val)
      have hagree (φ : Analysis.smoothTestSubmodule U) : F (smoothToContinuousTest φ) = T φ :=
        hL.2 φ
      apply LinearMap.ext
      intro f
      calc
        L f = F (extendContinuousTestLinear hU f) := by
          change L f = L (restrictContinuousTest (extendContinuousTestLinear hU f))
          rw [restrict_extendContinuousTest]
        _ = extensionValue T hT hU (extendContinuousTestLinear hU f) :=
          positive_extension_unique F hF hU T hT hagree _
        _ = Λ.toLinearMap f := rfl

/-- A positive functional on compactly supported continuous tests is represented by a unique
locally finite regular measure on the open carrier. -/
theorem positiveFunctionalRiesz (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (L : C_c(U, ℝ) →ₚ[ℝ] ℝ) :
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ f : C_c(U, ℝ), L f = ∫ z : U, f z ∂μ := by
  let : LocallyCompactSpace U := (open_subtype_topology hU).2.1
  refine ⟨RealRMK.rieszMeasure L, ⟨inferInstance, inferInstance, ?_⟩, ?_⟩
  · intro f
    exact (RealRMK.integral_rieszMeasure L f).symm
  · rintro μ ⟨hμLoc, hμReg, hμ⟩
    let : IsLocallyFiniteMeasure μ := hμLoc
    let : Measure.Regular μ := hμReg
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    exact (hμ f).symm.trans (RealRMK.integral_rieszMeasure L f).symm

/-- A positive smooth functional on an open carrier has a unique positive continuous
extension and a unique locally finite regular measure representing it on smooth tests. -/
theorem positiveSmoothFunctionalRiesz (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (T : Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) → 0 ≤ T φ) :
    (∃! L : C_c(U, ℝ) →ₗ[ℝ] ℝ, (∀ f : C_c(U, ℝ), (∀ z, 0 ≤ f z) → 0 ≤ L f) ∧
      ∀ φ : Analysis.smoothTestSubmodule U, L (restrictSmoothTest φ) = T φ) ∧
    (∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ φ : Analysis.smoothTestSubmodule U, T φ = ∫ z : U, φ.val z.val ∂μ) := by
  have hExtension := (positiveSmoothOrderZeroExtension U hU T hT).2
  refine ⟨hExtension, ?_⟩
  obtain ⟨L, ⟨hLpos, hLtest⟩, hLuniq⟩ := hExtension
  let Λ := PositiveLinearMap.mk₀ L
    (fun f hf ↦ hLpos f (CompactlySupportedContinuousMap.le_def.mp hf))
  obtain ⟨μ, ⟨hμLoc, hμReg, hμ⟩, hμuniq⟩ := positiveFunctionalRiesz U hU Λ
  refine ⟨μ, ⟨hμLoc, hμReg, ?_⟩, ?_⟩
  · intro φ
    exact (hLtest φ).symm.trans (hμ (restrictSmoothTest φ))
  · rintro ν ⟨hνLoc, hνReg, hν⟩
    let : LocallyCompactSpace U := (open_subtype_topology hU).2.1
    let : IsLocallyFiniteMeasure ν := hνLoc
    let I := CompactlySupportedContinuousMap.integralPositiveLinearMap ν
    have hIL : I.toLinearMap = L := hLuniq I.toLinearMap
      ⟨fun f hf ↦ I.map_nonneg (CompactlySupportedContinuousMap.le_def.mpr hf),
        fun φ ↦ (hν φ).symm⟩
    refine hμuniq ν ⟨hνLoc, hνReg, ?_⟩
    intro f
    change L f = I.toLinearMap f
    rw [hIL]

end PParabolic.Coefficient.Internal
