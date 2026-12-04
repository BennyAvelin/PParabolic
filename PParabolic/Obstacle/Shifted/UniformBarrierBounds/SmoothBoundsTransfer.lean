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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_barriers_transfer {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) :
    let v := F.valueMap g (F.limit g data b.coefficient).u
    let fs := fun k => F.valueMap g (R.solution g data b (δs k)).lim.u
    Tendsto fs atTop (𝓝 v) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y))) ∧
      (∀ᵐ y ∂g.μ, data.psi y ≤ v y ∧ v y ≤ 0 ∧ -(y.2 * ‖data.q‖) ≤ v y) := by
  have ht := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_values_tendsto F R hId g data b hp δs hδs
  have hb := fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_barriers F g data b (δs k)
    (R.solution g data b (δs k))
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_barriers_pass_of_Lp_tendsto p g.μ _ _ data.psi
    (fun y => -(y.2 * ‖data.q‖)) ht hb
  exact ⟨ht, h.1, h.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_order_transfer {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (hq : data1.q = data2.q) (horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) :
    let v := F.valueMap g (F.limit g data1 b.coefficient).u
    let w := F.valueMap g (F.limit g data2 b.coefficient).u
    let fs := fun k => F.valueMap g (R.solution g data1 b (δs k)).lim.u
    let gs := fun k => F.valueMap g (R.solution g data2 b (δs k)).lim.u
    Tendsto fs atTop (𝓝 v) ∧ Tendsto gs atTop (𝓝 w) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y)) ∧
          Tendsto (fun k => gs (σ k) y) atTop (𝓝 (w y))) ∧
      (∀ᵐ y ∂g.μ, v y ≤ w y) := by
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_values_tendsto F R hId g data1 b hp δs hδs
  have hg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_values_tendsto F R hId g data2 b hp δs hδs
  have hb := fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_order F g data1 data2 hq horder b (δs k)
    (R.solution g data1 b (δs k)) (R.solution g data2 b (δs k))
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_order_pass_of_Lp_tendsto p g.μ _ _ _ _ hf hg hb
  exact ⟨hf, hg, h.1, h.2⟩

end Wiener.Resolutivity.Obstacle
end
