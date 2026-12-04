/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The smooth entropy primitives converge in weighted integral against any
integrable weight-value product, over all positive smoothing parameters. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_weighted_integral_limit
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (s weight : α → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hdom : Integrable (fun x => |weight x| * |s x|) μ)
    (hbase : Integrable (fun x => weight x *
      (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)) μ)
    (happrox : ∀ δ : ℝ, 0 < δ → Integrable (fun x => weight x *
      (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) μ) :
    (∀ δ : ℝ, 0 < δ →
      |(∫ x, weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) ∂μ) -
        (∫ x, weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) ∂μ)| ≤
          (4 * δ / ε) * ∫ x, |weight x| * |s x| ∂μ) ∧
    Tendsto (fun δ : ℝ => ∫ x, weight x *
      (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) ∂μ)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) ∂μ)) := by
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      |(∫ x, weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) ∂μ) -
        (∫ x, weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) ∂μ)| ≤
          (4 * δ / ε) * ∫ x, |weight x| * |s x| ∂μ := by
    have hc : 0 ≤ 4 * δ / ε := div_nonneg (mul_nonneg (by norm_num) hδ.le) hε.le
    have hd : Integrable (fun x => weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
        weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)) μ := (happrox δ hδ).sub hbase
    rw [← integral_sub (happrox δ hδ) hbase]
    calc
      |∫ x, weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
          weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) ∂μ| ≤
          ∫ x, |weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
            weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (4 * δ / ε) * (|weight x| * |s x|) ∂μ := by
        apply integral_mono_ae hd.abs (hdom.const_mul _)
        filter_upwards with x
        rw [← mul_sub, abs_mul]
        have he := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_approximation hε (s x)).1 δ hδ
        nlinarith [abs_nonneg (weight x), abs_nonneg (s x)]
      _ = (4 * δ / ε) * ∫ x, |weight x| * |s x| ∂μ := integral_const_mul _ _
  refine ⟨hbound, ?_⟩
  have hz : Tendsto (fun δ : ℝ => (4 * δ / ε) * ∫ x, |weight x| * |s x| ∂μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => (4 * δ / ε) * ∫ x, |weight x| * |s x| ∂μ) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simpa only [Real.norm_eq_abs] using hbound δ hδ

end Wiener.Resolutivity.Dirichlet
end
