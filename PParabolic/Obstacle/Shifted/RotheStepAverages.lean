/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RotheSourceStepOperator
import PParabolic.Existence.Rothe.Legacy.RotheVaryingAverage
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
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactQ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactDualQ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsHolder
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphBounded
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualBounded
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualModule
private instance rotheMeanPrimalAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ⟨p.q_one_lt.le⟩
private instance rotheMeanPrimalSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace d) ⟨p.q_one_lt.le⟩
private instance rotheMeanDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ⟨p.dual.q_one_lt.le⟩
private instance rotheMeanDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- The mean of the fixed source operator on a step profile is its literal Euler cell operator. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_step_average {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t))
    (N : ℕ) (hN : 1 ≤ N) (x : Fin N → d.V) :
    let Rd := @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T;
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) inferInstance p.dual.q ⟨p.dual.q_one_lt.le⟩
      (show p.dual.q ≠ ∞ from ENNReal.ofReal_ne_top) 0 d.T d.T_pos N hN (Rd (F ((@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T) (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N hN x)))) =
      @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N hN
        (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (x k)) k) := by
  intro Rd
  let _ : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
  let _ : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
  let _ : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let _ : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let u : d.X := (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T) (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N hN x)
  have hu : (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T) u =
      @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N hN x := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict d.V
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
      p.q ⟨p.q_one_lt.le⟩ d.T _
  have hrep := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_operator_on_step d epsilon he F hF N hN x u hu
  have hcell (k : Fin N) :
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) 0 d.T d.T_pos N hN
        (fun t => (Rd (F u)).1 t) k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (x k)) k := by
    have hlocal : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => (Rd (F u)).1 t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ)]
        (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (x k) t.val) := by
      filter_upwards [ae_restrict_of_ae hrep,
        ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)] with t ht htk
      exact ht.trans (congrArg (fun z : d.V => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he z t.val)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN x k t htk))
    have hi := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_timeAverage_source_cell (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
      d.T d.T_pos N hN k (fun t => (Rd (F u)).1 t)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (x k)) hlocal
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, zero_add, sub_zero,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi
  apply Lp.ext
  have hleft := @PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averageLp_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) inferInstance p.dual.q ⟨p.dual.q_one_lt.le⟩
    (show p.dual.q ≠ ∞ from ENNReal.ofReal_ne_top) d.T d.T_pos N hN (Rd (F u))
  have hright := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN
    (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (x k)) k)
      p.dual.q).coeFn_toLp
  filter_upwards [hleft, hright] with t hl hr
  exact hl.trans ((hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex d.T_pos hN t)).trans hr.symm)
end Wiener.Resolutivity.Obstacle
end
