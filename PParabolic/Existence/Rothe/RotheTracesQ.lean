/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesAssembly
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The source dual cell averages converge to the actual forcing. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Wiener.Existence.Rothe
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- The cell average of the generic forcing's time-dual representative. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) :
    ↥(@Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
      (@PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩
        d.T d.T_pos N (by omega)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)))

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Averaging the generic source converges on every selected mesh subsequence. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ⟨p.dual.q_one_lt.le⟩
    ∀ (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (σ j + 1) (by omega)) atTop
        (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)) := by
  intro σ hσ
  letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      ⟨p.dual.q_one_lt.le⟩
  letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      ⟨p.dual.q_one_lt.le⟩
  letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
    @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      ⟨p.dual.q_one_lt.le⟩
  letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
    @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      ⟨p.dual.q_one_lt.le⟩
  have hm : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T (σ j + 1)) atTop (𝓝 0) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ 0 d.T).comp hσ.tendsto_atTop
  have ha := @PParabolic.Existence.Internal.Existence.Rothe.rothe_sourceUniformTimeAverageLp_tendsto (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance p.dual.q
    ⟨p.dual.q_one_lt.le⟩ p.dual.q_lt_top.ne d.T d.T_pos
    (fun j => σ j + 1) (fun _ => by omega) hm
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d))
  exact ((@PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T).continuous.tendsto _).comp ha.2

end Wiener.Existence.Rothe
end
