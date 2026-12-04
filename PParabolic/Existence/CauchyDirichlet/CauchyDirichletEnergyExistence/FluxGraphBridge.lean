/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Nemytskii
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.FluxShiftedPairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Identification of the Nemytskii graph flux with the literal source operator. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The Nemytskii spatial functional is the original shifted graph flux. -/
private theorem dd12_nemytskii_spatial_shifted_eq {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v z : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
      (PParabolic.Equation.Internal.pFluxLp p (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD v) - PParabolic.Equation.Internal.pFluxLp p g) z =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v z := by
  change PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Equation.Internal.pFluxLp p (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD v) -
    PParabolic.Equation.Internal.pFluxLp p g) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD z) =
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p g (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD v)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD z)
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_fluxLpPairing_shifted p g (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD v)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD z)

/-- With the actual lift gradient, this is exactly the source operator. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_nemytskii_spatial_eq_actual {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (v z : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
      (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD v) -
        PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)) z =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z := by
  rw [Wiener.Resolutivity.Dirichlet.dd12_nemytskii_spatial_shifted_eq]
  apply (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_eq_source hn p hD hDb F t _ ?_ v z).symm
  exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp
end Wiener.Resolutivity.Dirichlet
end
