/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! A pointwise partition preserves a common obstacle bound on the source cylinder. -/
@[expose] public section
open MeasureTheory Set
namespace Wiener.Resolutivity.Obstacle

/-- If the two sets partition the source cylinder almost everywhere, the stated
piecewise value lies above a common lower obstacle. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_after_obstacle_of_partition {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (ψ f1 f2 f : PParabolic.Space n × ℝ → ℝ) (A B : Set (PParabolic.Space n × ℝ))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hvalue : f =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => (if y ∈ A then f1 y else 0) +
      (if y ∈ B then f2 y else 0))
    (h1 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ψ y ≤ f1 y)
    (h2 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ψ y ≤ f2 y)
    (hpartition : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (y ∈ A ∧ y ∉ B) ∨ (y ∉ A ∧ y ∈ B)) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ψ y ≤ f y := by
  classical
  filter_upwards [hvalue, h1, h2, hpartition] with y hv ha hb hp
  rcases hp with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [hv, if_pos hA, if_neg hB, add_zero]
    exact ha
  · rw [hv, if_neg hA, if_pos hB, zero_add]
    exact hb

end Wiener.Resolutivity.Obstacle
