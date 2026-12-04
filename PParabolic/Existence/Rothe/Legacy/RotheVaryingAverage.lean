/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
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
open MeasureTheory Wiener.Evolution Filter
open scoped ENNReal Topology

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averageLp_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun t => f t) := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp
  exact MemLp.coeFn_toLp _

/-- The literal time averages preserve differences of the same source profiles. -/
private theorem rothe_averageLp_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN (f-g) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN f - PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN g := by
  have hcell (k : Fin N) :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun t => (f-g) t) k =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun t => f t) k -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun t => g t) k := by
    have hf := ((Lp.memLp f).integrable (show 1 ≤ q from Fact.out)).mono_measure
      (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) ≤
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T from Measure.restrict_le_self)
    have hg := ((Lp.memLp g).integrable (show 1 ≤ q from Fact.out)).mono_measure
      (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) ≤
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T from Measure.restrict_le_self)
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    have heq : (∫ t, (f-g) t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)) =
        ∫ t, f t-g t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) :=
      integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub f g))
    calc
      _ = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ • (∫ t, f t-g t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)) :=
        congrArg ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ • ·) heq
      _ = _ := by rw [integral_sub hf hg, smul_sub]
  apply Lp.ext
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averageLp_ae hq hT hN (f-g),
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averageLp_ae hq hT hN f, PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averageLp_ae hq hT hN g,
    Lp.coeFn_sub (PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN f)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN g)] with t hsub hf hg hrep
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN f -
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN g) t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN f t -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT hN g t at hrep
  rw [hsub, hrep, hf, hg]
  exact hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t)

/-- Strong averaging remains valid when the input itself converges strongly. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averageLp_tendsto_varying {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {T : ℝ} (hT : 0 < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T (N j)) atTop (𝓝 0))
    (f : ℕ → Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (hN j) (f j)) atTop (𝓝 g) := by
  have hg := (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_uniformTimeAverageProfile_tendsto hq hT N hN hmesh g).2
  have hbound (j : ℕ) :
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (hN j) (f j) - g‖ ≤
        ‖f j-g‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (hN j) g-g‖ := by
    have hcontr := (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_uniformTimeAverageProfile_tendsto hq hT N hN hmesh (f j-g)).1 j
    rw [Wiener.Resolutivity.Obstacle.rothe_averageLp_sub] at hcontr
    calc
      _ = ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (hN j) (f j) -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (hN j) g) +
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (hN j) g-g)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hcontr le_rfl)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hbound
  simpa only [sub_self, norm_zero, add_zero] using
    ((hf.sub_const g).norm).add ((hg.sub_const g).norm)
end Wiener.Resolutivity.Obstacle
end
