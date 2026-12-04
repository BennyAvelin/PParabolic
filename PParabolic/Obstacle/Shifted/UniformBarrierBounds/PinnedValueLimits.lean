/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.ValueLimits
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PhysicalBridges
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

private theorem c28_carrier_source_gradient_sections {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g z.maps.G := by
  intro u
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  have hn : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure g.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure g.D,
      z.maps.G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x :=
    z.sections.gradient_sections.holds u
  filter_upwards [hn] with t ht
  filter_upwards [ht] with x hx
  have heq := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (u.1 t)
  have hev : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x = (u.1 t).val.fst.val.snd x :=
    congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x) heq
  exact hx.trans hev

private theorem c28_source_value_tendsto {n : ℕ} {p : PParabolic.Exponent} {ι : Type*}
    (l : Filter ι) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (G : ι → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g) (G0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g)
    (hG : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (G k))
    (hG0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g G0) (u : ι → g.X p) (v : g.X p)
    (hg : Tendsto (fun k => G k (u k)) l (𝓝 (G0 v))) :
    Tendsto (fun k => F.valueMap g (u k)) l (𝓝 (F.valueMap g v)) := by
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  have hP : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d (F.valueMap g) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_value_sections F g data b δ
  have hGN : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d (G k) := fun k =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_gradient_sections g data b δ (G k) (hG k)
  have hG0N : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G0 :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_gradient_sections g data b δ G0 hG0
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_value_tendsto_of_varying_gradient l d (F.valueMap g) hP G G0 hGN hG0N u v hg

/-- A single admissible regularization sequence works for the fixed exponent,
before backgrounds, data or obstacles are chosen. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      Tendsto (fun k => (δs k).val) atTop (𝓝 0) := by
  let δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := fun k =>
    ⟨(1 : NNReal) / (k + 1), by
      simp only [if_pos hp]
      constructor
      · positivity
      · have hden : (1 : NNReal) ≤ (k + 1 : NNReal) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        exact (div_le_one (by positivity)).2 hden⟩
  refine ⟨δs, ?_⟩
  simpa [δs] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => (1 : NNReal) / (k + 1)) atTop (𝓝 0))

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_values_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) :
    Tendsto (fun k => F.valueMap g (R.solution g data b (δs k)).lim.u)
      atTop (𝓝 (F.valueMap g (F.limit g data b.coefficient).u)) := by
  let w := F.limit g data b.coefficient
  let u : ℕ → g.X p := fun k => (R.solution g data b (δs k)).lim.u
  let G : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g := fun k => (R.solution g data b (δs k)).maps.G
  have hG : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (G k) := fun k =>
    Wiener.Resolutivity.Obstacle.c28_carrier_source_gradient_sections g data b (δs k) (R.solution g data b (δs k))
  have hG0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G := (hId.2 g data b.coefficient).1
  have hpin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R (w.U, w.G w.u) :=
    ((hId.1 g data b).1 hp).1
  have hg := (hpin δs hδs).2
  exact Wiener.Resolutivity.Obstacle.c28_source_value_tendsto atTop F g data b (δs 0) G w.G hG hG0 u w.u hg

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_values_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) :
    Tendsto (fun k => F.valueMap g (F.limit g data (seq.fields k).coefficient).u)
      atTop (𝓝 (F.valueMap g (F.limit g data a).u)) := by
  have hdelta : Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) := by
    by_cases hp : p.val ≤ 2
    · exact ⟨⟨1, by simp only [if_pos hp]; exact ⟨zero_lt_one, le_rfl⟩⟩⟩
    · exact ⟨⟨0, by simp only [if_neg hp]⟩⟩
  obtain ⟨δ⟩ := hdelta
  let w := F.limit g data a
  let u : ℕ → g.X p := fun k => (F.limit g data (seq.fields k).coefficient).u
  let G : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g := fun k => (F.limit g data (seq.fields k).coefficient).G
  have hG : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (G k) := fun k =>
    (hId.2 g data (seq.fields k).coefficient).1
  have hG0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G := (hId.2 g data a).1
  have hg := ((hId.2 g data a).2.2 seq).2
  exact Wiener.Resolutivity.Obstacle.c28_source_value_tendsto atTop F g data (seq.fields 0) δ G w.G hG hG0 u w.u hg

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_degenerate_values_eq {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (hp : 2 < p.val) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) :
    F.valueMap g (R.solution g data b δ).lim.u =
      F.valueMap g (F.limit g data b.coefficient).u := by
  let z := R.solution g data b δ
  let w := F.limit g data b.coefficient
  have hgrad : z.maps.G z.lim.u = w.G w.u := ((hId.1 g data b).2 hp δ).2
  have hg0 : Tendsto (fun _ : ℕ => z.maps.G z.lim.u) atTop (𝓝 (z.maps.G z.lim.u)) :=
    tendsto_const_nhds
  have hg : Tendsto (fun _ : ℕ => z.maps.G z.lim.u) atTop (𝓝 (w.G w.u)) :=
    hg0.mono_right (congrArg (fun v : Lp (PParabolic.HilbertVec n) p.q g.μ => 𝓝 v) hgrad).le
  have ht := Wiener.Resolutivity.Obstacle.c28_source_value_tendsto atTop F g data b δ
    (fun _ : ℕ => z.maps.G) w.G
    (fun _ => Wiener.Resolutivity.Obstacle.c28_carrier_source_gradient_sections g data b δ z)
    (hId.2 g data b.coefficient).1 (fun _ : ℕ => z.lim.u) w.u hg
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Wiener.Resolutivity.Obstacle
end
