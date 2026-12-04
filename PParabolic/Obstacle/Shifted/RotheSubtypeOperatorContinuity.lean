/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RotheUniqueEuler
import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Existence.Rothe.Legacy.RothePairObservation
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.DualPairing
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.Analysis.Monotone.Nemytskii.AEAdapter
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeLimsup
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeOperator
import PParabolic.Obstacle.Shifted.RotheSourceTimeConstruction
public import PParabolic.Obstacle.Shifted.RotheSourceTimeTransport
import PParabolic.Existence.Rothe.Legacy.RotheVaryingAverage
import PParabolic.Obstacle.Shifted.RotheStepAverages
import PParabolic.Obstacle.Shifted.RotheAveragedMonotonicity
import PParabolic.Existence.Rothe.Legacy.RotheMintyVariational
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PairInjective
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeTools
import PParabolic.Equation.Operator.VectorMinty
import PParabolic.Obstacle.Shifted.RotheSourceOperatorUnique
import PParabolic.Obstacle.Shifted.RotheExtractionRestriction
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.Equation.Weak.Basic.Adapters
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyFactQ
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyFactDualQ
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyHolder
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyGraphNorm
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyGraphSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyGraphModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualNorm
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyPrimalLpNormed
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyPrimalLpSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyPrimalLpModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualLpNormed
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualLpSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualLpModule

attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphBounded
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualBounded
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualModule

private instance rotheMintySubtypePrimalAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ⟨p.q_one_lt.le⟩
private instance rotheMintySubtypePrimalSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace d) ⟨p.q_one_lt.le⟩
private instance rotheMintySubtypeDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ⟨p.dual.q_one_lt.le⟩
private instance rotheMintySubtypeDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace d) ⟨p.dual.q_one_lt.le⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSubtypeOperator_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar)
    (hF : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F v).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (v.1 t)) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
    Continuous (fun v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) => (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T) (F ((@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T) v))) := by
  let _ : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let _ : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let _ : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  let _ : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  let _ : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) ⟨p.dual.q_one_lt.le⟩
  let _ : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) ℝ inferInstance
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
  have hcF : Continuous F := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceOperator_continuous d epsilon he F hF
  have hcL := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_continuous d.V
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
    p.q ⟨p.q_one_lt.le⟩ d.T
  have hcR := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_continuous (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
  have hcFL := hcF.comp hcL
  exact hcR.comp hcFL


end Wiener.Resolutivity.Obstacle
end
