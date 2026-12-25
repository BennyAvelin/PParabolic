/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.UniformBochnerRate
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

/-- The smooth entropy tests converge to the literal entropy test in
Lp time with L2 spatial values, for the same cutoff and source value. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_bochner_L2_limit {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (r : ℝ≥0∞)
    (B : α → Lp ℝ 2 ν) (hB : MemLp B r μ) (s : α → β → ℝ)
    (w : ℝ → α → Lp ℝ 2 ν) (z : α → Lp ℝ 2 ν) {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ δ : ℝ, 0 < δ → AEStronglyMeasurable (fun t => w δ t - z t) μ)
    (hw : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      w δ t x = B t x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s t x))
    (hz : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, z t x = B t x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (s t x)) :
    Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t - z t) r μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_uniform_bochner_rate μ ν r B hB (fun δ t => w δ t - z t) hε hmeas
  intro δ hδ
  filter_upwards [hw δ hδ,hz] with t hwt hzt
  filter_upwards [hwt,hzt,Lp.coeFn_sub (w δ t) (z t)] with x hx hy hsub
  rw [hsub, Pi.sub_apply, hx, hy]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have he := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.2.2 (s t x)
  change |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s t x) - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (s t x)| ≤ _ at he
  have hid : B t x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s t x) - B t x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (s t x) =
      B t x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s t x) - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (s t x)) := by ring
  rw [hid, abs_mul]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)
end Wiener.Resolutivity.Dirichlet
end
