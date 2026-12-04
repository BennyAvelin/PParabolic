/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxDual
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyPairGeneric
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Integral form of the actual source flux functional. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12DualIntegrateGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- The actual flux functional evaluates by time integration of its Lp class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual_integral {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u v : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F u v =
      ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F u) t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let A := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F u
  have h := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lp_dual_pairing_integral (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD)
    inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p A v
  exact h
end Wiener.Resolutivity.Dirichlet
end
