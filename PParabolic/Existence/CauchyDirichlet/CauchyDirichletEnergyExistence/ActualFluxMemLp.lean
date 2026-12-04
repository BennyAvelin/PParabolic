/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.FluxTransport
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Time integrability of the actual source Nemytskii flux. -/
@[expose] public section
open MeasureTheory Set Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxMemGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- The actual shifted source flux belongs to the conjugate Bochner space. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_liftGradientLp_time_memLp hn p hD hDb F
  let g := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).symm
    (hg.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F))
  let v := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (PParabolic.MixedGraph p hD)).symm (hu.toLp u)
  have hm := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFlux_memLp hn p hD g v).comp_measurePreserving
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_time_inclusion_measurePreserving a b)
  exact hm.ae_eq (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_transport hn p hD hDb F u hu)
end Wiener.Resolutivity.Dirichlet
end
