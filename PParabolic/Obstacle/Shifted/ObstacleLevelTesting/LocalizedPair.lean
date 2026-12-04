/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.TimeSliceBridge
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- Scalar form of the localized pairing, independent of the source graph carrier. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_pair {E : Type*} [Zero E] {T : ℝ} (hT : 0 < T)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (F : ℝ → E → ℝ) (v w : ℝ → E)
    (hF : ∀ s, F s 0 = 0)
    (hw : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      w s = if s ∈ Ioo 0 t.val then v s else 0) :
    (∫ s, F s (w s) ∂volume.restrict (Ioo (0 : ℝ) T)) =
      ∫ s, F s.val (v s.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_time_slice hT t (fun s => F s (v s))
  filter_upwards [hw] with s hs
  by_cases h : s ∈ Ioo (0 : ℝ) t.val
  · simp only [hs, h, if_true, indicator_of_mem]
  · simp only [hs, h, if_false, Set.indicator, hF]
/-- Changing the test almost everywhere changes no slice pairing. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_slice_pair_congr {E : Type*} {T : ℝ} (hT : 0 < T)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (F : ℝ → E → ℝ) (v w : ℝ → E)
    (h : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, v s.val = w s.val) :
    (∫ s, F s.val (v s.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) =
      ∫ s, F s.val (w s.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
  rw [hs]
end Wiener.Resolutivity.Obstacle
end
