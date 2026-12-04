/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeCarrier
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.FluxGraphBridge
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftGradientTime
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The actual shifted operator agrees with its transported Nemytskii profile. -/
@[expose] public section
open MeasureTheory Set Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TransportGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

private def dd12_shiftedGraphFromLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (v : PParabolic.MixedGraph p hD) :
    StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
    (PParabolic.Equation.Internal.pFluxLp p (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD v) - PParabolic.Equation.Internal.pFluxLp p g)

private theorem dd12_flux_transport_at {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q (volume.restrict (Ioc a b)))
    (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Ioc a b)))
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (u : PParabolic.MixedGraph p hD)
    (hg : g t.val = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) (hv : v t.val = u) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t.val = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t u := by
  change dd12_shiftedGraphFromLp p hD (g t.val) (v t.val) = _
  have h := congrArg₂ (dd12_shiftedGraphFromLp p hD) hg hv
  apply h.trans
  ext z
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_nemytskii_spatial_eq_actual hn p hD hDb F t u z

/-- Transporting the actual lift gradient and graph profile preserves the
source shifted operator, with the same time and graph values. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_transport {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    let hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_liftGradientLp_time_memLp hn p hD hDb F
    let g := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).symm
      (hg.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F))
    let v := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (PParabolic.MixedGraph p hD)).symm (hu.toLp u)
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t.val =
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t) := by
  let hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_liftGradientLp_time_memLp hn p hD hDb F
  let g := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).symm
    (hg.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F))
  let v := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (PParabolic.MixedGraph p hD)).symm (hu.toLp u)
  have hg' : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv_symm_coe a b p.q _ _).trans hg.coeFn_toLp
  have hv' : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => v t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] u :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv_symm_coe a b p.q _ _).trans hu.coeFn_toLp
  filter_upwards [hg', hv'] with t ht hv
  exact Wiener.Resolutivity.Dirichlet.dd12_flux_transport_at hn p hD hDb F g v t (u t) ht hv

end Wiener.Resolutivity.Dirichlet
end
