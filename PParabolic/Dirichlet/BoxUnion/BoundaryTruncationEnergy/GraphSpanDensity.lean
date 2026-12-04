/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PositiveGraphDensity
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Compact nonnegative smooth graph elements span a dense subspace of the
actual mixed graph, including the source L2 value and W1p gradient norms. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_nonnegative_smooth_graph_span_dense {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Dense ((Submodule.span ℝ {v : PParabolic.MixedGraph p hD |
      ∃ (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
        (hc : HasCompactSupport f) (hs : tsupport f ⊆ D), (∀ x, 0 ≤ f x) ∧
        v = ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD f hf hc hs).val,
          (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD f hf hc hs).property⟩}) : Set (PParabolic.MixedGraph p hD)) := by
  classical
  let S : Set (PParabolic.MixedGraph p hD) := {v | ∃ (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ D),
    (∀ x, 0 ≤ f x) ∧ v = ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD f hf hc hs).val,
      (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD f hf hc hs).property⟩}
  let L : Submodule ℝ (PParabolic.MixedGraph p hD) := Submodule.span ℝ S
  have hpos (v : PParabolic.MixedGraph p hD) (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.val.snd x) :
      v ∈ L.topologicalClosure := by
    let hh := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_positive_graph_smooth_density p hD v hv
    let f := Classical.choose hh
    let h1 := Classical.choose_spec hh
    let hf := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let hc := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let hs := Classical.choose h3
    let h4 := Classical.choose_spec h3
    have hf0 := h4.1
    let V := Classical.choose h4.2
    have hV := (Classical.choose_spec h4.2).1
    have hlim := (Classical.choose_spec h4.2).2
    apply isClosed_closure.mem_of_tendsto hlim
    exact Eventually.of_forall fun k => subset_closure (show V k ∈ L from
      Submodule.subset_span (show V k ∈ S from ⟨f k,hf k,hc k,hs k,hf0 k,hV k⟩))
  intro v
  let vp := PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD v
  let vn := PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (-v)
  have hvp : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ vp.val.snd x := by
    filter_upwards [(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD v).1] with x hx
    rw [hx]
    exact le_max_right _ _
  have hvn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ vn.val.snd x := by
    filter_upwards [(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (-v)).1] with x hx
    rw [hx]
    exact le_max_right _ _
  have hid : vp - vn = v := by
    apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
    apply Lp.ext
    filter_upwards [(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD v).1,
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (-v)).1,
      Lp.coeFn_sub vp.val.snd vn.val.snd, Lp.coeFn_neg v.val.snd] with x hp hn' hsub hneg
    change (vp.val.snd-vn.val.snd) x = v.val.snd x
    simp only [Pi.sub_apply, Pi.neg_apply] at hsub hneg
    change vn.val.snd x = max ((-v.val.snd) x) 0 at hn'
    rw [hsub, hp, hn', hneg]
    rcases le_total 0 (v.val.snd x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  change v ∈ closure (L : Set (PParabolic.MixedGraph p hD))
  rw [← hid]
  exact L.topologicalClosure.sub_mem (hpos vp hvp) (hpos vn hvn)
end Wiener.Resolutivity.Dirichlet
