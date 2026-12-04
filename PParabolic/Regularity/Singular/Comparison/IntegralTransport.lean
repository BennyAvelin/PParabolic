/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Comparison
end Wiener.LocalEnergy.Singular.Comparison


/-! Integration of literal zero extensions on nested spatial sets. -/

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Singular.Comparison

variable {n : ℕ} {U D : Set (PParabolic.Space n)}

/-- Integrating an inner-domain indicator over the outer domain gives the
actual inner-domain integral, without an integrability convention change. -/
private theorem integral_indicator_subset (hoU : IsOpen U) (hUD : U ⊆ D)
    (f : PParabolic.Space n → ℝ) :
    (∫ x, U.indicator f x ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, f x ∂PParabolic.FunctionSpaces.spatialMeasure U := by
  rw [integral_indicator hoU.measurableSet]
  change (∫ x, f x ∂(volume.restrict D).restrict U) = _
  rw [Measure.restrict_restrict hoU.measurableSet, inter_eq_left.mpr hUD]

/-- An outer integrand with the exact inner values and zero values off the
inner domain is the same integral as the original inner integrand. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator (hoU : IsOpen U) (hUD : U ⊆ D)
    {f g : PParabolic.Space n → ℝ}
    (h : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator g) :
    (∫ x, f x ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, g x ∂PParabolic.FunctionSpaces.spatialMeasure U := by
  rw [integral_congr_ae h]
  exact Wiener.LocalEnergy.Singular.Comparison.integral_indicator_subset hoU hUD g

end Wiener.LocalEnergy.Singular.Comparison
