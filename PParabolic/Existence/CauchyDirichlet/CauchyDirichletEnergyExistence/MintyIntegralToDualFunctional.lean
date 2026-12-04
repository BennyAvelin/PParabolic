/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyFluxFunctional
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyVariationalAtFast
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LpRepresentatives
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Translate the actual source integral inequality to the dual carrier. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyVarFunctionalAllGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
/-- The literal source variational inequality identifies the time dual form. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_integral_to_functional {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hvar : ∀ (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD), MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      0 ≤ (∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        (∫ t, flux t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∀ v : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      0 ≤ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F v) (hu.toLp u - v) := by
  apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_forall_lp_representatives (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.q
  intro v hv
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_integral_to_functional_at hn p hD hDb F u hu flux hflux v hv (hvar v hv)
end Wiener.Resolutivity.Dirichlet
end
