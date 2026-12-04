/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Literal support, zero-extension equality, and mass preservation of restricted initial data. -/

public section
noncomputable section
open MeasureTheory Set
namespace Wiener.LocalEnergy.Singular.Lower

/-- A supported restricted datum has exactly the original mass on its support,
with neither normalization nor an off-domain representative convention. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.restricted_supported_datum_mass {n : ℕ} (U B : Set (PParabolic.Space n))
    (hB : MeasurableSet B) (hBU : B ⊆ U) (v0 : PParabolic.FunctionSpaces.ValueLp U) (z0 : PParabolic.Space n → ℝ)
    (hvalue : (v0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] z0)
    (hsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ B → v0 x = 0) :
    (∫ x, v0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x in B, z0 x := by
  have he : (v0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] B.indicator z0 := by
    filter_upwards [hvalue,hsupport] with x hx hs
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      exact hx
    · rw [indicator_of_notMem hxB]
      exact hs hxB
  rw [integral_congr_ae he,integral_indicator hB]
  change (∫ x, z0 x ∂(volume.restrict U).restrict B) = _
  rw [Measure.restrict_restrict_of_subset hBU]

/-- If the outer datum is supported inside the inner domain, restriction and
literal zero extension recover the same outer L2 datum almost everywhere. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.zeroExtension_restricted_datum_ae {n : ℕ} (D U B : Set (PParabolic.Space n))
    (hU : MeasurableSet U) (hUD : U ⊆ D) (hBU : B ⊆ U)
    (v0 : PParabolic.FunctionSpaces.ValueLp U) (z0 : PParabolic.FunctionSpaces.ValueLp D)
    (hvalue : (v0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (z0 : PParabolic.Space n → ℝ))
    (hsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ B → z0 x = 0) :
    U.indicator (v0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z0 : PParabolic.Space n → ℝ) := by
  have hlocal : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∈ U → v0 x = z0 x := by
    apply (ae_restrict_iff' hU).mp
    change (v0 : PParabolic.Space n → ℝ) =ᵐ[(volume.restrict D).restrict U] (z0 : PParabolic.Space n → ℝ)
    rw [Measure.restrict_restrict_of_subset hUD]
    exact hvalue
  filter_upwards [hlocal,hsupport] with x hx hs
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
    exact hx hxU
  · rw [indicator_of_notMem hxU]
    exact (hs (fun hxB => hxU (hBU hxB))).symm

end Wiener.LocalEnergy.Singular.Lower
