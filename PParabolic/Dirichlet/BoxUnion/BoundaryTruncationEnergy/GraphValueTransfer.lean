/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- Two mixed graph paths having the same source value have the same gradient.
Their spatial zero-trace approximants are supplied by the graph itself. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_value_gradient_density_transfer {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w z : α → PParabolic.MixedGraph p hD)
    (hv : ∀ᵐ t ∂μ, ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) :
    (∀ᵐ t ∂μ, w t = z t) ∧
    (∀ᵐ t ∂μ, ∀ i : Fin n,
      (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (z t).val.fst.val.snd x i) ∧
    (∀ᵐ t ∂μ, ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w t).val.snd) ∧
      (∀ i : Fin n, (fun x => v.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (w t).val.fst.val.snd x i) ∧
      (∀ m, tsupport (v.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => v.approx m x - v.toFun x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (v.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - v.grad x i)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)) := by
  have heq : ∀ᵐ t ∂μ, w t = z t := by
    filter_upwards [hv] with t ht
    apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
    apply Lp.ext
    exact ht
  refine ⟨heq, ?_, ?_⟩
  · filter_upwards [heq] with t ht i
    rw [ht]
  · apply Filter.Eventually.of_forall
    intro t
    obtain ⟨v,hv',hg'⟩ := (w t).val.fst.property
    have hc : ((w t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((w t).val.snd : PParabolic.Space n → ℝ) := (w t).property
    use v
    constructor
    · exact hv'.symm.trans hc
    constructor
    · intro i
      filter_upwards [hg'] with x hx
      apply Eq.symm
      exact congrArg (fun z : PParabolic.HilbertVec n => z i) hx
    constructor
    · exact v.approx_support_subset
    constructor
    · exact v.tendsto_approx
    · exact v.tendsto_approx_grad
end Wiener.Resolutivity.Dirichlet
end
