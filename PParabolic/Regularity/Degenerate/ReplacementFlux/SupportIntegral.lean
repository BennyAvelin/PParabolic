/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- A bounded nonnegative cutoff supported in a measurable region transfers
an actual regional moment to the ambient integral. Ambient membership is
proved from the regional membership, rather than assumed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integrable_weighted_of_supported_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (hs : MeasurableSet s)
    (f w : α → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hi : Integrable f (μ.restrict s))
    (hw : AEStronglyMeasurable (fun x => w x*f x) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hb : ∀ x, 0 ≤ w x ∧ w x ≤ K)
    (hz : ∀ x ∉ s, w x = 0) :
    Integrable (fun x => w x*f x) μ ∧
      (∫ x, w x*f x ∂μ) ≤ K*(∫ x in s, f x ∂μ) := by
  have hI : Integrable (s.indicator f) μ := (integrable_indicator_iff hs).mpr hi
  have hdom : ∀ᵐ x ∂μ, ‖w x*f x‖ ≤ K*s.indicator f x := by
    filter_upwards [hn] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hb x).1 hx)]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      exact mul_le_mul_of_nonneg_right (hb x).2 hx
    · rw [hz x hxs,zero_mul,indicator_of_notMem hxs,mul_zero]
  have hwi := (hI.const_mul K).mono' hw hdom
  refine ⟨hwi,?_⟩
  calc
    _ ≤ ∫ x, K*s.indicator f x ∂μ := integral_mono_ae hwi (hI.const_mul K) (by
      filter_upwards [hdom] with x hx
      exact (le_abs_self _).trans hx)
    _ = _ := by rw [integral_const_mul,integral_indicator hs]
end Wiener.Necessity
