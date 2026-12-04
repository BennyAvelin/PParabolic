/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellMonotonicity
public import PParabolic.Existence.Rothe.RotheAveragedMonotonicity
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeTools
public import PParabolic.Existence.Rothe.RotheTracesData
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Monotonicity of the two averaged source-time Euler paths. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- Pairing an Euler solution step with an arbitrary comparison step is
monotone for the generic fixed operator. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_step_pairing_monotonicity {n : ℕ} {p : PParabolic.Exponent}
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
      (y : Fin N → d.V),
      let ux : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots
      let bx : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN knots
      let sy : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.T_pos hN y
      let sc : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := p.dual.q) d.T_pos hN
          (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (y k)) k)
      0 ≤ PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (ux - sy) (bx - sc) := by
  intro N hN knots y ux bx sy sc
  apply (congrArg (fun r : ℝ => 0 ≤ r)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingIntegral d (ux - sy) (bx - sc))).mpr
  exact @PParabolic.Existence.Internal.Existence.Rothe.rothe_stepLp_pairing_monotone d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q p.dual.q ⟨p.q_one_lt.le⟩ ⟨p.dual.q_one_lt.le⟩
    d.T d.T_pos N (by omega)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN knots k)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (y k)) k)
    (fun k => knots k.succ) y
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_monotone d epsilon he N hN k
      (knots k.succ) (y k))

end Wiener.Existence.Rothe
end
