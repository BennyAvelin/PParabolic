/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Obstacle.Shifted.RotheTracesQ
public import PParabolic.Existence.Rothe.Legacy.RothePairObservation
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.DualPairing
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeCore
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyGraphNorm (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyGraphSpace (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyGraphModule (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.V := d.V.module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualNorm (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualSpace (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyPrimalLpNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyPrimalLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyPrimalLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyPrimalLpSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualLpNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    ℝ inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceMintyDualLpSpace d).toModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_trace_diagonal_limsup {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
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
      (            StrictMono N ∧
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
                Filter.liminf (fun j => ((‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop) →
      Filter.limsup (fun j => (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) :
          PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
          ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)) :
            PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) : ℝ) : EReal)) atTop ≤
          (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) : ℝ) : EReal) := by
  intro J N hN u f b U family hFacts
  have hcellEquation := hFacts.2.2.2.1
  have hq := hFacts.2.2.2.2.1
  have hbarWeak := hFacts.2.2.2.2.2.1
  have hfb := hFacts.2.2.2.2.2.2.2.2.2.1
  have hderiv := hFacts.2.2.2.2.2.2.2.2.2.2.1
  have hUae := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUzero := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hknotsZero := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hterminalLiminf := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_trace_diagonal_core hn d epsilon he N hN u f b U
    hcellEquation hq hbarWeak hfb hderiv hUae hUzero hknotsZero hterminalLiminf

end Wiener.Resolutivity.Obstacle
end
