/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterTimeAE
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The two time intervals partition the source cylinder almost everywhere. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The two open time intervals cover and are disjoint product-almost everywhere. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_time_partition_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (y.2 ∈ Set.Ioo (0 : ℝ) t.val ∧ y.2 ∉ Set.Ioo t.val d.T) ∨
      (y.2 ∉ Set.Ioo (0 : ℝ) t.val ∧ y.2 ∈ Set.Ioo t.val d.T) := by
  filter_upwards [@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_time_regular_ae n p d t] with y ht
  by_cases hlt : y.2 < t.val
  · left
    refine ⟨⟨ht.1.1, hlt⟩, ?_⟩
    intro hr
    exact (not_lt_of_ge (le_of_lt hlt)) hr.1
  · right
    have hgt : t.val < y.2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht.2)
    refine ⟨?_, ⟨hgt, ht.1.2⟩⟩
    intro hl
    exact (not_lt_of_ge hgt.le) hl.2

end Wiener.Resolutivity.Obstacle
end
