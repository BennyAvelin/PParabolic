/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphComponentLimit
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

/-- A uniform pointwise approximation rate against the same L2 spatial
cutoff yields strong convergence in its Lp-in-time L2-in-space norm. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_uniform_bochner_rate {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (r : ℝ≥0∞)
    (B : α → Lp ℝ 2 ν) (hB : MemLp B r μ)
    (err : ℝ → α → Lp ℝ 2 ν) {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ δ : ℝ, 0 < δ → AEStronglyMeasurable (err δ) μ)
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      ‖err δ t x‖ ≤ (4 * δ / ε) * ‖B t x‖) :
    Tendsto (fun δ : ℝ => eLpNorm (err δ) r μ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hc : Tendsto (fun δ : ℝ => 4 * δ / ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hc' : Continuous (fun δ : ℝ => 4 * δ / ε) := by fun_prop
    simpa using (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hmajor : Tendsto (fun δ : ℝ => ‖4 * δ / ε‖ₑ * eLpNorm B r μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hc0 : Tendsto (fun δ : ℝ => ‖4 * δ / ε‖ₑ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by simpa using hc.enorm
    have h := (ENNReal.continuous_mul_const hB.eLpNorm_ne_top).tendsto 0 |>.comp hc0
    simpa only [Function.comp_def, zero_mul] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hd : 0 < δ := hδ
    calc
      eLpNorm (err δ) r μ ≤ eLpNorm (fun t => (4 * δ / ε) • B t) r μ := by
        apply eLpNorm_mono_ae (hmeas δ hd)
        filter_upwards [hbound δ hδ] with t ht
        have hnorm : ‖err δ t‖ ≤ (4 * δ / ε) * ‖B t‖ := Lp.norm_le_mul_norm_of_ae_le_mul ht
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hd.le) hε.le)]
        exact hnorm
      _ = _ := eLpNorm_const_smul (4 * δ / ε) B r μ
end Wiener.Resolutivity.Dirichlet
end
