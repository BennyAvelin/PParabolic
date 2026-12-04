/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The structural assumptions make the actual masked source flux nonnegative on every time slab. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_masked_flux_nonnegative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v1 v2 : PParabolic.Space n × ℝ → ℝ) (g1 g2 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (t : ℝ) :
    0 ≤ ∫ y in d.D ×ˢ Set.Ioo 0 t,
      (Set.indicator {y | v1 y > v2 y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g1 y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y)) (g1 y-g2 y))) y ∂volume := by
  have hs : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    simpa only [if_neg (not_le_of_gt hp)] using d.delta_range
  apply integral_nonneg_of_ae
  filter_upwards with y
  change (0 : ℝ) ≤ _
  by_cases hmask : v1 y > v2 y
  · simp only [Set.indicator, Set.mem_ofPred_eq, if_pos hmask]
    by_cases heq : g1 y = g2 y
    · rw [heq, sub_self, inner_zero_left]
    · exact (PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta hs hd
        (d.aExtension y) (g1 y) (g2 y) heq).le
  · simp only [Set.indicator, Set.mem_ofPred_eq, if_neg hmask]
    exact le_rfl

end Wiener.Resolutivity.Obstacle
end
