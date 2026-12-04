/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedLp
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Equality of the two representations of the shifted p-flux. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_fluxLpPairing_shifted {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (g v z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Equation.Internal.pFluxLp p (g + v) - PParabolic.Equation.Internal.pFluxLp p g) z =
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p g v z := by
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply, PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (g + v)) (PParabolic.Equation.Internal.pFluxLp p g),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (g + v), PParabolic.Equation.Internal.coeFn_pFluxLp p g, Lp.coeFn_add g v] with x hs hp hg ha
  simp only [Pi.sub_apply] at hs
  simp only [Pi.add_apply] at ha
  rw [hs, hp, hg, ha]
  rfl
end Wiener.Resolutivity.Dirichlet
end
