/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyFluxIdentification
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyPairBalance
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyDualAlgebra
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The weak-limit balance tested against the source graph profile. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyBalanceGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
/-- Functional flux identification and the source weak balance give the tested equality. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_balance_integral {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hbalance : (fun t => d t + flux t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F))
    (hident : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F (hu.toLp u))
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  have hpair := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_dual_evaluation (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F (hu.toLp u)) (hv.toLp v) _ _ hident
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_flux_functional_apply p hD flux hflux v hv)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual_apply hn p hD hDb F u v hu hv)
  have hq := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_pair_balance p d flux (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) v hd hflux hv hbalance
  exact (congrArg (fun x : ℝ => (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) + x) hpair.symm).trans hq.symm
end Wiener.Resolutivity.Dirichlet
end
