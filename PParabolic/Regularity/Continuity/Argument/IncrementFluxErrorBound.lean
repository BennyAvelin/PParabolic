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

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.increment_flux_error_bound {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a aj ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p (aj + ξ) - PParabolic.Equation.pFlux p aj - PParabolic.Equation.pFlux p (a + ξ) + PParabolic.Equation.pFlux p a‖ ≤
      (2 * (p.val - 1)) * ‖ξ‖ * (‖a‖ + ‖aj‖ + ‖ξ‖) ^ (p.val - 2) :=
  PParabolic.Existence.Internal.Resolutivity.pFlux_increment_difference p hp.le a aj ξ
end Wiener.Resolutivity
