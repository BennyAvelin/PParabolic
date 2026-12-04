/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex
import Mathlib.Tactic
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The abstract dual quotient is the actual spatial L² pairing. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_quotient_spatial_pairing {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (p : PParabolic.Exponent) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hs : h < ρ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z hρ hh hs t v =
      ∫ x, ((Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x -
        Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x) * (v.val.snd x)) / h
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
    (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) -
      Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)))) v = _
  rw [smul_apply, smul_eq_mul, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, L2.inner_def,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t))
    (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)))] with x hx
  simp only [RCLike.inner_apply, conj_trivial] at *
  change h⁻¹ * ((v.val.snd x) * (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) -
    Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t))) x) = _
  rw [hx]
  simp only [Pi.sub_apply]
  ring

end Wiener.Resolutivity.Dirichlet
end
