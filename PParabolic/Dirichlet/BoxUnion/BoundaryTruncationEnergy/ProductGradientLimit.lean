/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LpSumLimit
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

/-- The full product-rule gradient converges strongly for all positive
smoothing parameters with the original source field and fixed cutoff. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_product_gradient_limit {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hrt : r ≠ ⊤) (v : α → ℝ) (hv : Measurable v)
    (G : α → X) (hG : MemLp G r μ) (B : α → ℝ) (hBm : Measurable B)
    (C : ℝ) (hC : 0 ≤ C) (hBb : ∀ x, ‖B x‖ ≤ C)
    (K : α → X) (hK : MemLp K r μ) {ε : ℝ} (hε : 0 < ε)
    (hzero : ∀ᵐ x ∂μ, v x = ε → G x = 0) :
    Tendsto (fun δ : ℝ => eLpNorm (fun x =>
      (B x • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v x) • G x) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v x) • K x) -
      (B x • ((if 0 < v x ∧ v x < ε then 1 / ε else 0) • G x) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) • K x)) r μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hmask : Measurable (fun x => if 0 < v x ∧ v x < ε then 1 / ε else (0 : ℝ)) := by
    exact Measurable.ite ((measurableSet_lt measurable_const hv).inter (measurableSet_lt hv measurable_const))
      measurable_const measurable_const
  have hconst : AEStronglyMeasurable (fun x => B x • ((if 0 < v x ∧ v x < ε then 1 / ε else 0) • G x)) μ :=
    hBm.aestronglyMeasurable.smul (hmask.aestronglyMeasurable.smul hG.aestronglyMeasurable)
  have hconst' : AEStronglyMeasurable (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) • K x) μ :=
    (((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous.measurable.comp hv).aestronglyMeasurable.smul hK.aestronglyMeasurable)
  have hm : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
      AEStronglyMeasurable (fun x => B x • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v x) • G x) -
        B x • ((if 0 < v x ∧ v x < ε then 1 / ε else 0) • G x)) μ ∧
      AEStronglyMeasurable (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v x) • K x - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) • K x) μ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hφ : ContDiff ℝ 1 (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.of_le (by simp)
    have hd : Continuous (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)) := hφ.continuous_deriv (by norm_num)
    refine ⟨?_,?_⟩
    · exact (hBm.aestronglyMeasurable.smul ((hd.measurable.comp hv).aestronglyMeasurable.smul hG.aestronglyMeasurable)).sub hconst
    · exact (((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous.measurable.comp hv).aestronglyMeasurable.smul hK.aestronglyMeasurable).sub hconst'
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_eLpNorm_sum_limit hr _ _ _ _ hm
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_weighted_entropy_gradient_field_limit hr0 hrt v hv G hG B hBm C hC hBb hε hzero)
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_value_field_limit hr0 hrt v hv K hK hε)
end Wiener.Resolutivity.Dirichlet
end
