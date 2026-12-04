/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionTimeBridge
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Identify the extracted bar representative from its Euler knots. -/

@[expose] public section
noncomputable section
open MeasureTheory
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_bar_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V :=
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u v : Fin (N + 1) → d.V) (bar : d.X),
      u = v →
      (bar : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p.q ⟨p.q_one_lt.le⟩ d.T bar = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN v := by
  intro N hN u v bar huv hbar
  exact (PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_bar_eq d N hN u bar hbar).trans
    (congrArg (fun w => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN w) huv)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_hat_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V :=
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u v : Fin (N + 1) → d.V) (hat : d.X),
      u = v →
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat : ℝ → d.V) t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p.q ⟨p.q_one_lt.le⟩ d.T hat =
      @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p d.T d.T_pos N (by omega) v := by
  intro N hN u v hat huv hhat
  exact (PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_hat_eq d N hN u hat hhat).trans
    (congrArg (fun w => @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos N (by omega) w) huv)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_b_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V :=
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : Module ℝ (StrongDual ℝ d.V) :=
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d).toModule
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u v : Fin (N + 1) → d.V) (b : d.XStar),
      u = v →
      (b : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q
        ⟨p.dual.q_one_lt.le⟩ d.T b =
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN v := by
  intro epsilon he N hN u v b huv hb
  exact (PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_b_eq d epsilon he N hN u b hb).trans
    (congrArg (fun w => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN w) huv)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_der_eq_of_knots_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V :=
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : Module ℝ (StrongDual ℝ d.V) :=
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u v : Fin (N + 1) → d.V) (der : d.XStar),
      u = v →
      (der : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q
        ⟨p.dual.q_one_lt.le⟩ d.T der =
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN v := by
  intro N hN u v der huv hd
  exact (PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_der_eq d N hN u der hd).trans
    (congrArg (fun w => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN w) huv)

end Wiener.Existence.Rothe
end
