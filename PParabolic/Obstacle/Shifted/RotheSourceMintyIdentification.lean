/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.RothePairingLimsupCongruence
import PParabolic.Obstacle.Shifted.RotheSourceMintyAveragedLimits
import PParabolic.Obstacle.Shifted.RotheSubtypeOperatorContinuity
import PParabolic.Obstacle.Shifted.RotheSourceAveragedComparison
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Obstacle.Shifted.RotheTracesQ
public import PParabolic.Existence.Rothe.Legacy.RothePairObservation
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
import PParabolic.Obstacle.Shifted.RotheSourceTimeTransport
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

private def rotheSourceMintyLimitStatement {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar) : Prop :=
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
    let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
   ∀ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H)),
      let family := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he;
      let traceFacts : Prop := (            StrictMono N ∧
            (∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))‖ ≤ M) ∧
            Tendsto (fun j => lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val -
              J (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (N j) (hN j) (family (N j) (hN j)) t.val))
              2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) ∧
            (∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) +
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) =
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) ∧
            Tendsto (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) atTop
              (𝓝 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d)) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L f))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L b))) ∧
            f + b = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d ∧
            (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
              tsupport φ ⊆ Ioo 0 d.T →
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
            (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
              (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
              (∀ j, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq d.T_pos (show 0 < j + 1 by omega) g‖ ≤ ‖g‖) ∧
              Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq d.T_pos
                (show 0 < j + 1 by omega) g) atTop (𝓝 g)) ∧
            (∃ B : ℝ, ∀ j,
              (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
                ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val‖ ≤ B) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v) =
                inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0) (J v) +
                ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d (N j) (hN j) (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t)) ∧
            (∀ v : d.V,
              (∀ j, (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v
                (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
                =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => inner ℝ
                  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v))) ∧
              ((@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => inner ℝ (J (u t)) (J v))) ∧
              (∀ K : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
                Tendsto (fun j => K (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v
                  (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))))) atTop
                (𝓝 (K (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v u))))) ∧
              (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
              U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
              (∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0 = 0) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), inner ℝ (U t) (J v) =
                ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v)) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d (N j) (hN j)
                  (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ v : d.V, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => inner ℝ (J (u t)) (J v)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
              (∀ v : d.V, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) (J v)) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) (J v)))) ∧
              (∀ w : d.H, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) w) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
              ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
                Filter.liminf (fun j => ((‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop);
      let Rv : d.X → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T;
      let Rd : d.XStar → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T;
      traceFacts → ∀ (u0 : d.X) (b0 : d.XStar),
        Rv u0 = u → Rd b0 = b → b0 = F u0 

private theorem rotheSourceMintyLimitProof {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F v).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (v.1 t)) :
    rotheSourceMintyLimitStatement hn d epsilon he F := by
  intro N hN u f b U family traceFacts Rv Rd htrace u0 b0 hru hrb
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
  let _ : CompleteSpace d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : TopologicalSpace.SeparableSpace d.V := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_reflexive_separable d).2.some
  have hlim := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_trace_diagonal_limsup hn d epsilon he N hN u f b U htrace
  have hdiag : limsup (fun j => ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceLpPairingMap d
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j))) : ℝ) : EReal))
      atTop ≤ ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceLpPairingMap d u b : ℝ) : EReal) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_pairing_limsup_congr
      (fun (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
        (g : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) =>
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceLpPairingMap d v g)
      (fun (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
        (g : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) =>
          ∫ t, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceLpPairingIntegral d)
      (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))
      (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))
      u b hlim

  have hbarWeak : ∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j))))
        atTop (𝓝 (L u)) := htrace.2.2.2.2.2.1
  have hbWeak : ∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j)
        (family (N j) (hN j)))) atTop (𝓝 (L b)) := htrace.2.2.2.2.2.2.2.2.1
  have hid : b = (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T)
      (F ((@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T) u)) :=
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_minty_of_averaged_limits n p d epsilon he F hF N hN
      (fun j => family (N j) (hN j)) u b htrace.1 hbarWeak hbWeak hdiag
  have hlu : (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T) u = u0 := by
    apply @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_injective d.V
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
      p.q ⟨p.q_one_lt.le⟩ d.T
    exact (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict d.V
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
      p.q ⟨p.q_one_lt.le⟩ d.T u).trans hru.symm
  apply @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_injective (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
  exact hrb.trans (hid.trans (congrArg (fun w : d.X => Rd (F w)) hlu))



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_minty_limit_identification {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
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
    let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
   ∀ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H)),
      let family := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he;
      let traceFacts : Prop := (            StrictMono N ∧
            (∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))‖ ≤ M) ∧
            Tendsto (fun j => lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val -
              J (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (N j) (hN j) (family (N j) (hN j)) t.val))
              2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) ∧
            (∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) +
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) =
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) ∧
            Tendsto (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) atTop
              (𝓝 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d)) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L f))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L b))) ∧
            f + b = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d ∧
            (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
              tsupport φ ⊆ Ioo 0 d.T →
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
            (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
              (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
              (∀ j, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq d.T_pos (show 0 < j + 1 by omega) g‖ ≤ ‖g‖) ∧
              Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq d.T_pos
                (show 0 < j + 1 by omega) g) atTop (𝓝 g)) ∧
            (∃ B : ℝ, ∀ j,
              (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
                ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val‖ ≤ B) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v) =
                inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0) (J v) +
                ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d (N j) (hN j) (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t)) ∧
            (∀ v : d.V,
              (∀ j, (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v
                (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
                =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => inner ℝ
                  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v))) ∧
              ((@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => inner ℝ (J (u t)) (J v))) ∧
              (∀ K : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
                Tendsto (fun j => K (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v
                  (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
                    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))))) atTop
                (𝓝 (K (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v u))))) ∧
              (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
              U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
              (∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0 = 0) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), inner ℝ (U t) (J v) =
                ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v)) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d (N j) (hN j)
                  (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ v : d.V, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => inner ℝ (J (u t)) (J v)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
              (∀ v : d.V, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) (J v)) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) (J v)))) ∧
              (∀ w : d.H, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) w) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
              ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
                Filter.liminf (fun j => ((‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop);
      let Rv : d.X → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T;
      let Rd : d.XStar → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T;
      traceFacts → ∀ (u0 : d.X) (b0 : d.XStar),
        Rv u0 = u → Rd b0 = b → b0 = F u0 := by
  exact Wiener.Resolutivity.Obstacle.rotheSourceMintyLimitProof hn d epsilon he F hF

end Wiener.Resolutivity.Obstacle
end
