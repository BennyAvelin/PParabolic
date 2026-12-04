/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_qAverage_limit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (sigma : ℕ → ℕ) (hsigma : StrictMono sigma) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) ⟨p.dual.q_one_lt.le⟩
    Tendsto (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (sigma j + 1) (by omega)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d)) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage_tendsto d sigma hsigma

end Wiener.Resolutivity.Obstacle
end
