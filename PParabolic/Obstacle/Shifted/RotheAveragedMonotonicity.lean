/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheTracesData
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeTools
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
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Wiener.Evolution
open scoped BigOperators ENNReal
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactQ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsFactDualQ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsHolder
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphNorm PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsGraphModule
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualNorm PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsPrimalLpNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsPrimalLpSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualLpNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceToolsDualLpSpace

/-- Cellwise monotonicity gives the integrated inequality for the fixed step profiles. -/
private theorem rothe_step_pairing_monotone {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (a b : Fin N → StrongDual ℝ V) (x y : Fin N → V)
    (hcell : ∀ k, 0 ≤ (a k-b k) (x k-y k)) :
    0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN a t - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN b t)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN x t - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN y t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  apply integral_nonneg
  intro t
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  exact hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t)

/-- The integrated inequality for the Bochner classes of the same fixed step profiles. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_stepLp_pairing_monotone {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (a b : Fin N → StrongDual ℝ V) (x y : Fin N → V)
    (hcell : ∀ k, 0 ≤ (a k-b k) (x k-y k)) :
    0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN a - PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN b).1 t
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN x - PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN y).1 t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  have ha := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN a r).coeFn_toLp
  have hb := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN b r).coeFn_toLp
  have hx := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN x q).coeFn_toLp
  have hy := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN y q).coeFn_toLp
  have hd := Lp.coeFn_sub (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN a)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN b)
  have hv := Lp.coeFn_sub (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN x)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN y)
  apply integral_nonneg_of_ae
  filter_upwards [ha,hb,hx,hy,hd,hv] with t ha hb hx hy hd hv
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN a - PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN b).1 t =
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN a).1 t - (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN b).1 t at hd
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN x - PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN y).1 t =
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN x).1 t - (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN y).1 t at hv
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN a).1 t = _ at ha
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := r) hT hN b).1 t = _ at hb
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN x).1 t = _ at hx
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN y).1 t = _ at hy
  rw [hd,hv,ha,hb,hx,hy]
  exact hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t)

/-- Averaged monotonicity for the same source operator on two fixed knot families. -/
private theorem rothe_source_averaged_monotonicity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u v : Fin (N+1) → d.V) :
    0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k) t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN v k) t)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => v k.succ) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  apply rothe_step_pairing_monotone
  intro k
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_monotone d epsilon he N hN k (u k.succ) (v k.succ)
end Wiener.Resolutivity.Obstacle
end
