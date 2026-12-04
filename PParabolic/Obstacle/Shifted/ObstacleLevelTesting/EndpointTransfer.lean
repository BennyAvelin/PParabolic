/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DifferenceReps
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LocalizedPair
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- Transfer the pairing with a time-localized level test to the corresponding time slice. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_test_slice_transfer {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z v w : d.X) (F : d.XStar) (k : ℝ) (hk : 0 ≤ k)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hv : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      v.val s = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨k, hk⟩ (-z.val s))
    (hw : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t.val then v.val s else 0) :
    (∫ s, F.val s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ s, F.val s.val (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨k, hk⟩ (-z.val s.val))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_pair d.T_pos t (fun s a => F.val s a)
    (fun s => v.val s) (fun s => w.val s) (fun s => map_zero (F.val s)) hw
  have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_slice_pair_congr d.T_pos t (fun s a => F.val s a)
    (fun s => v.val s)
    (fun s => PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨k, hk⟩ (-z.val s))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_ae_time_of_real hv)
  exact ha.trans hb
end Wiener.Resolutivity.Obstacle
end
