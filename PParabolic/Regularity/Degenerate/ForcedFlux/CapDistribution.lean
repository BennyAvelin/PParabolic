/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- The actual capped moment bounds the strict high-level set. Moment
membership is genuine; arbitrary raw values outside that level are allowed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.high_level_measure_le_capped_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (w : α → ℝ) (k q : ℝ) (hk : 0 < k)
    (hi : Integrable (fun x => |min (w x) k|^q) μ) :
    μ.real {x | k < w x} ≤ (∫ x, |min (w x) k|^q ∂μ)/(k^q) := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ |min (w x) k|^q := ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have H := mul_meas_ge_le_integral_of_nonneg hn hi (k^q)
  have hs : {x | k < w x} ⊆ {x | k^q ≤ |min (w x) k|^q} := by
    intro x hx
    change k < w x at hx
    change k^q ≤ |min (w x) k|^q
    rw [min_eq_right hx.le,abs_of_pos hk]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hk q)).mpr
  calc
    _ = k^q*μ.real {x | k < w x} := mul_comm _ _
    _ ≤ k^q*μ.real {x | k^q ≤ |min (w x) k|^q} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.rpow_nonneg hk.le _)
    _ ≤ _ := H
end Wiener.Necessity
