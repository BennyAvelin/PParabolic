/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! The zero L2 slice has zero actual weighted mass on its source spatial measure. -/

public section
noncomputable section
open MeasureTheory
namespace Wiener.LocalEnergy.Singular.Lower

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.weighted_mass_eq_zero_of_eq_zero {n : ℕ} {D : Set (PParabolic.Space n)}
    (v : PParabolic.FunctionSpaces.ValueLp D) (χ : PParabolic.Space n → ℝ) (hv : v = 0) :
    (∫ x, v x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
  apply integral_eq_zero_of_ae
  rw [hv]
  filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
  simp only [hx,Pi.zero_apply,zero_mul]

end Wiener.LocalEnergy.Singular.Lower
