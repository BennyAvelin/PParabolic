/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RotheSourceTimeConstruction
public import PParabolic.Obstacle.Shifted.RotheSourceTimeTransport
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeTools
import PParabolic.Obstacle.Shifted.RotheTracesData
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Wiener.Evolution Filter Set
open scoped ENNReal Topology
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactQ
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactDualQ
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsHolder
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphNorm
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualNorm
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsPrimalLpNormed
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsPrimalLpSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsPrimalLpModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualLpNormed
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualLpSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualLpModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualModule

/-- The fixed source-time operator evaluated on a fixed step profile. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_operator_on_step {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t))
    (N : ℕ) (hN : 0 < N) (x : Fin N → d.V) (u : d.X)
    (hu : @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T u = PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp d.T_pos hN x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T (F u)).1 t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN x t) t.1 := by
  have hsource := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae (hF u)
  have hgood := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d)
  have hfixed : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      ∀ k : Fin N, ∀ ht : t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t.1 ht (x k) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (x k) t.1 := by
    apply ae_all_iff.mpr
    intro k
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he (x k))
  have hU := Lp.coeFn_compMeasurePreserving u (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T)
  have hDU := Lp.coeFn_compMeasurePreserving (F u) (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T)
  have hstep := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN x p.q).coeFn_toLp
  have hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => u.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN x := by
    filter_upwards [hU, hstep] with t ht hs
    have hval := congrArg (fun z : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) => z.1 t) hu
    exact ht.symm.trans (hval.trans hs)
  filter_upwards [hsource, hgood, hfixed, hDU, hrep] with t hs hg hf hd hv
  exact hd.trans ((hs hg).trans ((congrArg
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t.1 hg) hv).trans
      (hf (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex d.T_pos hN t) hg)))
end Wiener.Resolutivity.Obstacle
end
