/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceStepMonotonicity
public import PParabolic.Existence.Rothe.RotheStepAverages
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Minty comparison between Euler paths and averaged source-time tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- The Euler source paths have nonnegative pairing against the averages of
any comparison path and its canonical source-time image. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceAveragedComparison {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    letI : NormedAddCommGroup d.V :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedAddCommGroup
        (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ⟨p.dual.q_one_lt.le⟩
    letI : NormedSpace ℝ
        (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
    ∀ (N : ℕ) (hN : 1 ≤ N) (knots : Fin (N + 1) → d.V)
      (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
      let RD := @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q
        ⟨p.dual.q_one_lt.le⟩ d.T
      let FS := fun w : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =>
        RD (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeOperator d epsilon he
          ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
            ⟨p.q_one_lt.le⟩ d.T) w))
      let ux : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots
      let bx : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN knots
      let vv : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p.q ⟨p.q_one_lt.le⟩ (show p.q ≠ ∞ from ENNReal.ofReal_ne_top)
          0 d.T d.T_pos N (by omega) v
      let cc : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance p.dual.q
          ⟨p.dual.q_one_lt.le⟩ (show p.dual.q ≠ ∞ from ENNReal.ofReal_ne_top)
          0 d.T d.T_pos N (by omega) (FS vv)
      0 ≤ PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (ux - vv) (bx - cc) := by
  intro N hN knots v RD FS ux bx vv cc
  let y := @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    0 d.T d.T_pos N (by omega) (fun t => v.1 t)
  have hveq : vv = @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) y := rfl
  have hceq : cc = @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q
      ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega)
      (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (y k)) k) :=
    PParabolic.Existence.Internal.Existence.Rothe.rothe_source_step_average d epsilon he N hN y
  let sy : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) y
  let sc : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q
      ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega)
      (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (y k)) k)
  have hcore : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (ux - sy) (bx - sc) :=
    PParabolic.Existence.Internal.Existence.Rothe.rothe_source_step_pairing_monotonicity d epsilon he N hN knots y
  have heq : (0 ≤ PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (ux - vv) (bx - cc)) =
      (0 ≤ PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (ux - sy) (bx - sc)) :=
    congrArg₂ (fun (z : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (w : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) =>
        0 ≤ PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (ux - z) (bx - w)) hveq hceq
  exact heq.mpr hcore

end Wiener.Existence.Rothe
end
