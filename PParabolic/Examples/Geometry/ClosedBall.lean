/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

-- MODULE: PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Examples.Lipschitz.Geometry
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Set
open scoped Topology

private noncomputable def euclideanCoordinatesEquiv (n : ℕ) :
    PParabolic.Space n ≃L[ℝ] PParabolic.HilbertVec n :=
  (PParabolic.HilbertVec.continuousLinearEquivVec n).symm

private theorem euclideanCoordinates_distance {n : ℕ} (x y : PParabolic.Space n) :
    dist (euclideanCoordinatesEquiv n x) (euclideanCoordinatesEquiv n y) =
      PParabolic.spatialLength (x - y) := by
  rw [dist_eq_norm]
  have hsub : euclideanCoordinatesEquiv n x - euclideanCoordinatesEquiv n y =
      euclideanCoordinatesEquiv n (x - y) := map_sub (euclideanCoordinatesEquiv n) x y
  rw [hsub]
  change ‖PParabolic.HilbertVec.ofVecL n (x - y)‖ = PParabolic.spatialLength (x - y)
  rw [PParabolic.HilbertVec.ofVecL_apply]
  exact (PParabolic.Analysis.spatialLength_eq_norm (x - y)).symm

private theorem continuous_spatialLength_closedBall {n : ℕ} :
    Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
  have hlen : PParabolic.spatialLength = (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec x‖) := by
    funext x
    exact PParabolic.Analysis.spatialLength_eq_norm x
  rw [hlen]
  simpa only [PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm

/-- For every radius, the closure of an open translated Euclidean ball is contained
in the corresponding closed Euclidean ball.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.closure_euclideanBallAt_subset {n : ℕ} (y : PParabolic.Space n) (r : ℝ) :
    closure (PParabolic.Examples.euclideanBallAt y r) ⊆ {x | PParabolic.spatialLength (x - y) ≤ r} := by
  apply closure_minimal
  · intro x hx
    change PParabolic.spatialLength (x - y) < r at hx
    exact hx.le
  · exact isClosed_le (Wiener.Examples.continuous_spatialLength_closedBall.comp
      (continuous_id.sub continuous_const)) continuous_const

/-- A positive-radius closed Euclidean ball is the closure of its open ball.
-/
theorem _root_.PParabolic.Examples.closure_euclideanBallAt_eq {n : ℕ} (y : PParabolic.Space n) {r : ℝ} (hr : 0 < r) :
    closure (PParabolic.Examples.euclideanBallAt y r) = {x | PParabolic.spatialLength (x - y) ≤ r} := by
  let e : PParabolic.Space n ≃L[ℝ] PParabolic.HilbertVec n := Wiener.Examples.euclideanCoordinatesEquiv n
  have hpre : e.toHomeomorph ⁻¹' Metric.ball (e y) r = PParabolic.Examples.euclideanBallAt y r := by
    ext x
    change dist (e x) (e y) < r ↔ PParabolic.spatialLength (x - y) < r
    rw [Wiener.Examples.euclideanCoordinates_distance]
  have hclosure : closure (PParabolic.Examples.euclideanBallAt y r) =
      e.toHomeomorph ⁻¹' Metric.closedBall (e y) r := by
    calc
      closure (PParabolic.Examples.euclideanBallAt y r) =
          closure (e.toHomeomorph ⁻¹' Metric.ball (e y) r) := by rw [hpre]
      _ = e.toHomeomorph ⁻¹' closure (Metric.ball (e y) r) :=
        (e.toHomeomorph.preimage_closure _).symm
      _ = e.toHomeomorph ⁻¹' Metric.closedBall (e y) r := by
        rw [closure_ball (e y) hr.ne']
  apply Set.Subset.antisymm
  · exact PParabolic.Examples.Internal.Examples.closure_euclideanBallAt_subset y r
  · intro x hx
    rw [hclosure]
    simp only [Set.mem_preimage, Metric.mem_closedBall]
    change dist (e x) (e y) ≤ r
    rw [Wiener.Examples.euclideanCoordinates_distance]
    exact hx

end Wiener.Examples
