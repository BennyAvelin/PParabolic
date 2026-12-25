/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- L1 convergence over every positive parameter carries integrals and their sign. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integral_tendsto_of_L1_positive {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℝ → α → ℝ) (g : α → ℝ)
    (hf : ∀ ε, 0 < ε → Integrable (f ε) μ) (hg : Integrable g μ)
    (hlim : Tendsto (fun ε : ℝ => eLpNorm (fun x => f ε x - g x) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ x, f ε x ∂μ) (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, g x ∂μ)) := by
  have hr : Tendsto (fun ε : ℝ => (eLpNorm (fun x => f ε x - g x) 1 μ).toReal)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    exact (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hlim
  have hd : Tendsto (fun ε : ℝ => ‖(∫ x, f ε x ∂μ) - ∫ x, g x ∂μ‖)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    · exact Eventually.of_forall fun ε => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hi : Integrable (fun x => f ε x - g x) μ := (hf ε hε).sub hg
      calc
        ‖(∫ x, f ε x ∂μ) - ∫ x, g x ∂μ‖ = ‖∫ x, f ε x - g x ∂μ‖ := by rw [integral_sub (hf ε hε) hg]
        _ ≤ ∫ x, ‖f ε x - g x‖ ∂μ := norm_integral_le_integral_norm _
        _ = (eLpNorm (fun x => f ε x - g x) 1 μ).toReal := by
          rw [integral_norm_eq_lintegral_eNorm hi.1, eLpNorm_one_eq_lintegral_eNorm hi.1]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hd

/-- A bounded fixed coefficient preserves L1 convergence along all positive parameters. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.weighted_L1_tendsto_positive {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℝ → α → ℝ) (g d : α → ℝ) (C : ℝ)
    (hdmeas : AEStronglyMeasurable d μ) (hd : ∀ x, ‖d x‖ ≤ C)
    (hlim : Tendsto (fun ε : ℝ => eLpNorm (fun x => f ε x - g x) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun ε : ℝ => eLpNorm (fun x => d x * (f ε x - g x)) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
    (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using ht)
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [(tendsto_order.1 hlim).2 ∞ ENNReal.zero_lt_top] with ε hε
    have hm := aestronglyMeasurable_of_eLpNorm_lt_top hε
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hdmeas.mul hm) ?_ 1
    exact Eventually.of_forall fun x => by
      change ‖d x * (f ε x - g x)‖ ≤ C * ‖f ε x - g x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _)

end Wiener.Resolutivity.Dirichlet
