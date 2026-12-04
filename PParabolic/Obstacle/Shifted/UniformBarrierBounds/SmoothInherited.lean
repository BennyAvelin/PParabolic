/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PinnedValueLimits
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PhysicalBridges
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.ValueLimits
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.SmoothBoundsTransfer
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_barriers {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    ∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g (F.limit g data b.coefficient).u y ∧
      F.valueMap g (F.limit g data b.coefficient).u y ≤ 0 ∧
      -(y.2 * ‖data.q‖) ≤ F.valueMap g (F.limit g data b.coefficient).u y := by
  by_cases hp : p.val ≤ 2
  · let δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence p hp)
    have hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0) :=
      Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence p hp)
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_barriers_transfer F R hId g data b hp δs hδs).2.2
  · have hp' : 2 < p.val := lt_of_not_ge hp
    let δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, by simp only [if_neg hp]⟩
    have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_barriers F g data b δ (R.solution g data b δ)
    have heq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_degenerate_values_eq F R hId g data b hp' δ
    filter_upwards [hb, Lp.ext_iff.mp heq] with y hy hval
    exact ⟨hy.1.trans_eq hval, hval.symm.le.trans hy.2.1, hy.2.2.trans_eq hval⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_order {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (hq : data1.q = data2.q) (horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    ∀ᵐ y ∂g.μ, F.valueMap g (F.limit g data1 b.coefficient).u y ≤
      F.valueMap g (F.limit g data2 b.coefficient).u y := by
  by_cases hp : p.val ≤ 2
  · let δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence p hp)
    have hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0) :=
      Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence p hp)
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_order_transfer F R hId g data1 data2 hq horder b hp δs hδs).2.2.2
  · have hp' : 2 < p.val := lt_of_not_ge hp
    let δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, by simp only [if_neg hp]⟩
    have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_order F g data1 data2 hq horder b δ
      (R.solution g data1 b δ) (R.solution g data2 b δ)
    have heq1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_degenerate_values_eq F R hId g data1 b hp' δ
    have heq2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_degenerate_values_eq F R hId g data2 b hp' δ
    filter_upwards [hb, Lp.ext_iff.mp heq1, Lp.ext_iff.mp heq2] with y hy hv hw
    exact hv.symm.le.trans (hy.trans hw.le)

end Wiener.Resolutivity.Obstacle
end
