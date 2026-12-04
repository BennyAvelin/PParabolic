/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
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

/-- The nonnegative source mixed graph element has smooth nonnegative compact
approximants converging in the same mixed graph norm. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_positive_graph_smooth_density {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD)
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.val.snd x) :
    ∃ (f : ℕ → PParabolic.Space n → ℝ)
      (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k))
      (hc : ∀ k, HasCompactSupport (f k)) (hs : ∀ k, tsupport (f k) ⊆ D),
      (∀ k x, 0 ≤ f k x) ∧
      ∃ V : ℕ → PParabolic.MixedGraph p hD,
        (∀ k, V k = ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD (f k) (hf k) (hc k) (hs k)).val,
          (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD (f k) (hf k) (hc k) (hs k)).property⟩) ∧
        Tendsto V atTop (𝓝 v) := by
  let z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD := ⟨(v.val.fst,v.val.snd),v.property⟩
  let hz := PParabolic.Comparison.Internal.exists_nonneg_supportedSmooth_graph_tendsto p D hD z hv
  obtain ⟨f,hf,hc,hs,hf0,hlim⟩ := hz
  let convertGraph : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD → PParabolic.MixedGraph p hD := fun w =>
    ⟨WithLp.toLp 1 w.val,w.property⟩
  have hcont : Continuous convertGraph := by
    apply Continuous.subtype_mk
    exact (WithLp.prod_continuous_toLp 1 _ _).comp continuous_subtype_val
  refine ⟨f,hf,hc,hs,hf0,fun k => convertGraph (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD (f k) (hf k) (hc k) (hs k)),?_,?_⟩
  · intro k
    rfl
  · have ht := hcont.tendsto z |>.comp hlim
    have he : convertGraph z = v := by
      apply Subtype.ext
      exact WithLp.toLp_ofLp 1 v.val
    rw [he] at ht
    exact ht
end Wiener.Resolutivity.Dirichlet
