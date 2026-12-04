/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Monotone convergence over measurable exhaustions that cover almost everywhere. -/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Analysis.Internal

/-- Monotone convergence over an almost everywhere covering measurable exhaustion. -/
theorem lintegral_le_of_ae_exhaustion {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : α → ℝ≥0∞) (s : ℕ → Set α) (C : ℝ≥0∞)
    (hF : AEMeasurable F μ) (hs : ∀ k, MeasurableSet (s k))
    (hmono : Monotone s)
    (hcover : ∀ᵐ x ∂μ, ∃ k, x ∈ s k)
    (hbound : ∀ k, ∫⁻ x in s k, F x ∂μ ≤ C) :
    ∫⁻ x, F x ∂μ ≤ C := by
  let f (k : ℕ) (x : α) : ℝ≥0∞ := (s k).indicator F x
  have hf : ∀ k, AEMeasurable (f k) μ := fun k => hF.indicator (hs k)
  have hfm : ∀ᵐ x ∂μ, Monotone (fun k => f k x) := by
    filter_upwards with x
    intro i j hij
    change (s i).indicator F x ≤ (s j).indicator F x
    by_cases hi : x ∈ s i
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (hmono hij hi)]
    · by_cases hj : x ∈ s j
      · rw [Set.indicator_of_notMem hi, Set.indicator_of_mem hj]
        exact bot_le
      · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hj]
  have hftendsto : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (F x)) := by
    filter_upwards [hcover] with x hx
    obtain ⟨k₀, hk₀⟩ := hx
    have heventually : ∀ᶠ k in atTop, f k x = F x := by
      filter_upwards [Filter.eventually_atTop.2 ⟨k₀, fun k hk => hmono hk hk₀⟩]
        with k hk
      simp [f, hk]
    exact (tendsto_congr' heventually).2 tendsto_const_nhds
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hf hfm hftendsto
  have hbounded : ∀ᶠ k in atTop, (∫⁻ x, f k x ∂μ) ≤ C := by
    exact Filter.Eventually.of_forall fun k => by
      simpa [f, lintegral_indicator (hs k)] using hbound k
  exact le_of_tendsto hlim hbounded

end PParabolic.Analysis.Internal
