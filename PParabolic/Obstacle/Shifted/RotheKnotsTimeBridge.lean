/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheTracesQ
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
import PParabolic.Obstacle.Shifted.RotheExtractionTimeBridge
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
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_bar_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u v : Fin (N + 1) → d.V) (bar : d.X),
    u = v →
    (bar : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T bar = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d N hN v := by
  intro N hN u v bar huv hbar
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_bar_eq d N hN u bar hbar).trans
    (congrArg (fun w => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d N hN w) huv)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_hat_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u v : Fin (N + 1) → d.V) (hat : d.X),
    u = v →
    (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((hat : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T hat =
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos N (by omega) v := by
  intro N hN u v hat huv hhat
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_hat_eq d N hN u hat hhat).trans
    (congrArg (fun w => @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos N (by omega) w) huv)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_b_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    letI : Module ℝ (StrongDual ℝ d.V) := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d).toModule
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u v : Fin (N + 1) → d.V) (b : d.XStar),
    u = v →
    (b : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T b =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN v := by
  intro epsilon he N hN u v b huv hb
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_b_eq d epsilon he N hN u b hb).trans
    (congrArg (fun w => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN w) huv)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_der_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    letI : Module ℝ (StrongDual ℝ d.V) := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u v : Fin (N + 1) → d.V) (der : d.XStar),
    u = v →
    (der : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T der =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN v := by
  intro N hN u v der huv hd
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_der_eq d N hN u der hd).trans
    (congrArg (fun w => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN w) huv)

end Wiener.Resolutivity.Obstacle
end
