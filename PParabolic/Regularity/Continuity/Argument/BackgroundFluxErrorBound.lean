/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
namespace Wiener.Resolutivity

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.background_flux_error_bound {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a aj ξm : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p (aj + ξm) - PParabolic.Equation.pFlux p aj - PParabolic.Equation.pFlux p (a + ξm) + PParabolic.Equation.pFlux p a‖ ≤
      (2 * (p.val - 1)) * ‖aj - a‖ * (‖a‖ + ‖aj‖ + ‖ξm‖) ^ (p.val - 2) :=
  PParabolic.Existence.Internal.Resolutivity.pFlux_background_difference p hp.le a aj ξm
end Wiener.Resolutivity
