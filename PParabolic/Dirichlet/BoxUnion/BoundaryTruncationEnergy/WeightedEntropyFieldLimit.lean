/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyFieldLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Strong convergence of the gradient contribution after multiplication by
the same bounded cutoff, with the original source gradient held fixed. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_weighted_entropy_gradient_field_limit {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrt : r ≠ ⊤) (v : α → ℝ) (hv : Measurable v)
    (G : α → X) (hG : MemLp G r μ) (B : α → ℝ) (hB : Measurable B)
    (C : ℝ) (_hC : 0 ≤ C) (hbound : ∀ x, ‖B x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (hlevel : ∀ᵐ x ∂μ, v x = ε → G x = 0) :
    Tendsto (fun δ : ℝ => eLpNorm (fun x =>
      B x • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v x) • G x) -
        B x • ((if 0 < v x ∧ v x < ε then 1 / ε else 0) • G x)) r μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let H : α → X := fun x => B x • G x
  have hH : MemLp H r μ := by
    apply (hG.norm.const_mul C).mono' (hB.aestronglyMeasurable.smul hG.aestronglyMeasurable)
    filter_upwards with x
    change ‖B x • G x‖ ≤ C * ‖G x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  have hzero : ∀ᵐ x ∂μ, v x = ε → H x = 0 := by
    filter_upwards [hlevel] with x hx he
    simp only [H, hx he, smul_zero]
  have ht := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_gradient_field_limit hr0 hrt v hv H hH hε hzero
  convert ht using 1
  funext δ
  congr 1
  funext x
  simp only [H, smul_smul, mul_comm]
end Wiener.Resolutivity.Dirichlet
end
