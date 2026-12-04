/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Integrability
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Physical densities in the localized source estimate and their integrability. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ :=
  ‖a y‖ ^ p.val * χ y.1 ^ p.val * θ y.2.val ^ p.val

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ :=
  |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1‖ ^ p.val * θ y.2.val ^ p.val

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ :=
  (U y) ^ 2 * χ y.1 ^ p.val * θ y.2.val ^ (p.val - 1) * |deriv θ y.2.val|

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ :=
  θ y.2.val ^ p.val * (p.val * χ y.1 ^ (p.val - 1) * U y) *
    inner ℝ (PParabolic.Equation.pFlux p (a y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : ℝ :=
  ∫ x, (u t x)^2 * χ x ^ p.val * θ t.val ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_density_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (b T : ℝ)
      (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ),
      (∀ x, 0 ≤ χ x) → (∀ t, 0 ≤ θ t) →
      ∀ (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
        (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T),
      |PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y| ≤
        (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y + C * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_flux_cutoff_young_constant p
  refine ⟨C, hC, ?_⟩
  intro n b T χ θ hχ hθ U a y
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity, mul_assoc] using
    hY n (a y) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) (U y) (χ y.1) (θ y.2.val)
      (hχ y.1) (hθ y.2.val)

end Wiener.LocalEnergy.Caccioppoli
