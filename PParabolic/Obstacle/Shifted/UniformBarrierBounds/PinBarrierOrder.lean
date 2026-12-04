/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Common source approximations, inherited barriers and order. -/
module
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PinnedValueLimits
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PhysicalBridges
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.SmoothBoundsTransfer
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PinnedBarrierBounds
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

/-- The common approximations, inherited barriers, and order for the original source
families. The same regularizations and backgrounds are used for both obstacles. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_step1 {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R) :
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)) ∧
    (p.val ≤ 2 → ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      Tendsto (fun k => (δs k).val) atTop (𝓝 0)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
      (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
      ∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g (R.solution g data b δ).lim.u y ∧
        F.valueMap g (R.solution g data b δ).lim.u y ≤ 0 ∧
        -(y.2 * ‖data.q‖) ≤ F.valueMap g (R.solution g data b δ).lim.u y) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g),
      data1.q = data2.q → (∀ y ∈ g.Q, data1.psi y ≤ data2.psi y) →
      ∀ (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
        ∀ᵐ y ∂g.μ, F.valueMap g (R.solution g data1 b δ).lim.u y ≤
          F.valueMap g (R.solution g data2 b δ).lim.u y) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (_hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (_hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)),
    let v := F.valueMap g (F.limit g data b.coefficient).u
    let fs := fun k => F.valueMap g (R.solution g data b (δs k)).lim.u
    Tendsto fs atTop (𝓝 v) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y))) ∧
      (∀ᵐ y ∂g.μ, data.psi y ≤ v y ∧ v y ≤ 0 ∧ -(y.2 * ‖data.q‖) ≤ v y)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (_hq : data1.q = data2.q) (_horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (_hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (_hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)),
    let v := F.valueMap g (F.limit g data1 b.coefficient).u
    let w := F.valueMap g (F.limit g data2 b.coefficient).u
    let fs := fun k => F.valueMap g (R.solution g data1 b (δs k)).lim.u
    let gs := fun k => F.valueMap g (R.solution g data2 b (δs k)).lim.u
    Tendsto fs atTop (𝓝 v) ∧ Tendsto gs atTop (𝓝 w) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y)) ∧
          Tendsto (fun k => gs (σ k) y) atTop (𝓝 (w y))) ∧
      (∀ᵐ y ∂g.μ, v y ≤ w y)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (_hp : 2 < p.val) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
    F.valueMap g (R.solution g data b δ).lim.u =
      F.valueMap g (F.limit g data b.coefficient).u) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a),
    let v := F.valueMap g (F.limit g data a).u
    let fs := fun k => F.valueMap g (F.limit g data (seq.fields k).coefficient).u
    Tendsto fs atTop (𝓝 v) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y))) ∧
      (∀ᵐ y ∂g.μ, data.psi y ≤ v y ∧ v y ≤ 0 ∧ -(y.2 * ‖data.q‖) ≤ v y)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (_hq : data1.q = data2.q) (_horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a),
    let v := F.valueMap g (F.limit g data1 a).u
    let w := F.valueMap g (F.limit g data2 a).u
    let fs := fun k => F.valueMap g (F.limit g data1 (seq.fields k).coefficient).u
    let gs := fun k => F.valueMap g (F.limit g data2 (seq.fields k).coefficient).u
    Tendsto fs atTop (𝓝 v) ∧ Tendsto gs atTop (𝓝 w) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂g.μ,
        Tendsto (fun k => fs (σ k) y) atTop (𝓝 (v y)) ∧
          Tendsto (fun k => gs (σ k) y) atTop (𝓝 (w y))) ∧
      (∀ᵐ y ∂g.μ, v y ≤ w y)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    ∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g (F.limit g data a).u y ∧
      F.valueMap g (F.limit g data a).u y ≤ 0 ∧
      -(y.2 * ‖data.q‖) ≤ F.valueMap g (F.limit g data a).u y) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (_hq : data1.q = data2.q) (_horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    ∀ᵐ y ∂g.μ, F.valueMap g (F.limit g data1 a).u y ≤
      F.valueMap g (F.limit g data2 a).u y) := by
  exact ⟨(fun g a => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_source_approximation g a), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence p,
    (fun g data b δ => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_barriers F g data b δ (R.solution g data b δ)),
    (fun g data1 data2 hq horder b δ => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_order F g data1 data2
      hq horder b δ (R.solution g data1 b δ) (R.solution g data2 b δ)),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_barriers_transfer F R hId, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_order_transfer F R hId,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_degenerate_values_eq F R hId, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_barriers_transfer F R hId,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_order_transfer F R hId, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_pinned_barriers F R hId,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_pinned_order F R hId⟩

end Wiener.Resolutivity.Obstacle
end
