/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

/-- Convert weak-star convergence tested by the `Lp 1` representatives to the
source formulation using arbitrary `MemLp` representatives. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_weakStar_to_memLp_tests {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (sigma : ℕ → ℕ) (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hWeakMu : ∀ v : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (fun k => ∫ y, mu (sigma k) y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
        atTop (𝓝 (∫ y, muLimit y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) :
    ∀ (g : PParabolic.Space n × ℝ → ℝ), MemLp g 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      Tendsto (fun k => ∫ y, mu (sigma k) y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
        atTop (𝓝 (∫ y, muLimit y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
  intro g hg
  let v : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hg.toLp g
  have hToLp : (v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g :=
    MemLp.coeFn_toLp hg
  have hSeqEq : (fun k => ∫ y, mu (sigma k) y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (fun k => ∫ y, mu (sigma k) y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    funext k
    apply integral_congr_ae
    filter_upwards [hToLp] with y hy
    rw [hy]
  have hLimitEq : ∫ y, muLimit y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, muLimit y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hToLp] with y hy
    rw [hy]
  simpa only [hSeqEq, hLimitEq] using hWeakMu v

end Wiener.Resolutivity.Obstacle

end
