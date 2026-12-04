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
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.SmoothInherited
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_barriers_transfer {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) :
    let v := F.valueMap g (F.limit g data a).u
    let fs := fun k => F.valueMap g (F.limit g data (seq.fields k).coefficient).u
    Tendsto fs atTop (𝓝 v) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y))) ∧
      (∀ᵐ y ∂g.μ, data.psi y ≤ v y ∧ v y ≤ 0 ∧ -(y.2 * ‖data.q‖) ≤ v y) := by
  have ht := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_values_tendsto F R hId g data a seq
  have hb := fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_barriers F R hId g data (seq.fields k)
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_barriers_pass_of_Lp_tendsto p g.μ _ _ data.psi
    (fun y => -(y.2 * ‖data.q‖)) ht hb
  exact ⟨ht, h.1, h.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_order_transfer {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (hq : data1.q = data2.q) (horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) :
    let v := F.valueMap g (F.limit g data1 a).u
    let w := F.valueMap g (F.limit g data2 a).u
    let fs := fun k => F.valueMap g (F.limit g data1 (seq.fields k).coefficient).u
    let gs := fun k => F.valueMap g (F.limit g data2 (seq.fields k).coefficient).u
    Tendsto fs atTop (𝓝 v) ∧ Tendsto gs atTop (𝓝 w) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y)) ∧
          Tendsto (fun k => gs (σ k) y) atTop (𝓝 (w y))) ∧
      (∀ᵐ y ∂g.μ, v y ≤ w y) := by
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_values_tendsto F R hId g data1 a seq
  have hg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_values_tendsto F R hId g data2 a seq
  have hb := fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_order F R hId g data1 data2 hq horder (seq.fields k)
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_order_pass_of_Lp_tendsto p g.μ _ _ _ _ hf hg hb
  exact ⟨hf, hg, h.1, h.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_pinned_barriers {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    ∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g (F.limit g data a).u y ∧
      F.valueMap g (F.limit g data a).u y ≤ 0 ∧
      -(y.2 * ‖data.q‖) ≤ F.valueMap g (F.limit g data a).u y := by
  let seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a := Classical.choice (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_source_approximation n p g a)
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_barriers_transfer F R hId g data a seq).2.2

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_pinned_order {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (hq : data1.q = data2.q) (horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    ∀ᵐ y ∂g.μ, F.valueMap g (F.limit g data1 a).u y ≤
      F.valueMap g (F.limit g data2 a).u y := by
  let seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a := Classical.choice (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_source_approximation n p g a)
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_order_transfer F R hId g data1 data2 hq horder a seq).2.2.2

end Wiener.Resolutivity.Obstacle
end
