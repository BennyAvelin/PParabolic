/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.AfterTimeAE
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c21_product_open_closed_masks {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (fun y : PParabolic.Space n × ℝ => y.2 ∈ Set.Ioo (0 : ℝ) s.val) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => y.2 ∈ Set.Ioc (0 : ℝ) s.val) := by
  filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_time_regular_ae d s] with y hy
  apply propext
  constructor
  · intro h
    exact ⟨h.1,h.2.le⟩
  · intro h
    exact ⟨h.1,lt_of_le_of_ne h.2 hy.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_product_open_closed_integral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) s.val then f y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then f y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  apply integral_congr_ae
  filter_upwards [Wiener.Resolutivity.Obstacle.c21_product_open_closed_masks d s] with y hy
  have hh : y.2 ∈ Set.Ioo (0 : ℝ) s.val ↔ y.2 ∈ Set.Ioc (0 : ℝ) s.val := Iff.of_eq hy
  by_cases ho : y.2 ∈ Set.Ioo (0 : ℝ) s.val
  · simp only [if_pos ho, if_pos (hh.mp ho)]
  · have hc : y.2 ∉ Set.Ioc (0 : ℝ) s.val := fun h => ho (hh.mpr h)
    simp only [if_neg ho, if_neg hc]

end Wiener.Resolutivity.Obstacle
end
