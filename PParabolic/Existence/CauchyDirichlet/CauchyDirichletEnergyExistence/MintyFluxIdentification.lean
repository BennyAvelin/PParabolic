/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyIntegralToDualFunctional
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxDual
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Minty's positive-parameter identification for the actual source flux. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The complete positive-filter limit and the source flux identity. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_actual_flux_identification {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hvar : ∀ (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD), MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      0 ≤ (∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        (∫ t, flux t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∀ z, Tendsto (fun t : ℝ => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F (hu.toLp u - t • z)) z) (𝓝[>] (0 : ℝ))
      (𝓝 ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F (hu.toLp u)) z))) ∧
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F (hu.toLp u) := by
  apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_flux_perturbation_identification hn p hD hDb hab F
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_integral_to_functional hn p hD hDb F u hu flux hflux hvar
end Wiener.Resolutivity.Dirichlet
end
