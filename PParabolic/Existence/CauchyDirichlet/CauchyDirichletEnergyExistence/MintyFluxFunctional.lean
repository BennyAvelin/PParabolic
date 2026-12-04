/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxDualRaw
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyPairRaw
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The weak-limit flux as its actual source time dual. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyFluxFunctionalGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyFluxFunctionalHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
/-- The source weak flux represented as a functional on the time graph space. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  (((ContinuousLinearMap.apply ℝ ℝ).flip).lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.dual.q p.q)
    (hflux.toLp flux)
/-- The weak-flux functional evaluates against the literal time profile. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_flux_functional_apply {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux (hv.toLp v) =
      ∫ t, flux t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lp_dual_pairing_raw (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD)
    inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p flux hflux v hv
end Wiener.Resolutivity.Dirichlet
end
