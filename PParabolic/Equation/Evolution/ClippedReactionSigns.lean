/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsBoundedNonincreasingReaction
end Wiener.Evolution.IsBoundedNonincreasingReaction


/-! Source clipped-reaction endpoint signs with the original real parameter N.
These signs are ingredients of interval invariance; no evolution bound is proved here. -/

public section
open MeasureTheory Filter

namespace Wiener.Evolution

/-- An almost-everywhere interval bound forces its ceiling to be nonnegative,
unless the underlying measure is zero. No measurability premise is needed. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.nonneg_bound_or_measure_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ψ : X → ℝ} {a : ℝ}
    (hψ : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ a) : 0 ≤ a ∨ μ = 0 := by
  by_cases hμ : μ = 0
  · exact Or.inr hμ
  · left
    let : NeZero μ := ⟨hμ⟩
    obtain ⟨x, hx⟩ := hψ.exists
    exact hx.1.trans hx.2

/-- Antitonicity and the literal clipping law imply both invariant-interval
endpoint signs without imposing any sign on the source real coefficient N. -/
private theorem clipped_reaction_endpoint_signs {f : ℝ → ℝ} (hf : Antitone f)
    {a N ψ : ℝ} (ha : 0 ≤ a) (hψ : ψ ≤ a)
    (hclip : ∀ s, f s = N * max (ψ - max s 0) 0) :
    f a = 0 ∧ 0 ≤ f 0 ∧
      (∀ s : ℝ, s ≤ 0 → 0 ≤ f s) ∧
      (∀ s : ℝ, a ≤ s → f s ≤ 0) := by
  have hfa : f a = 0 := by
    rw [hclip a, max_eq_left ha, max_eq_right (sub_nonpos.mpr hψ), mul_zero]
  have hf0 : 0 ≤ f 0 := by simpa only [hfa] using hf ha
  exact ⟨hfa, hf0, fun s hs => hf0.trans (hf hs),
    fun s hs => (hf hs).trans_eq hfa⟩

/-- The source endpoint signs and their full scalar tails hold on one common
space-time AE set, with the original real M and N and no spatial value bound. -/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_clipped_endpoint_signs
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M a N : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (ha : 0 ≤ a)
    {ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hψ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ψ y.1 y.2 ≤ a)
    (hclip : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
      g y.1 y.2 s = N * max (ψ y.1 y.2 - max s 0) 0) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      g y.1 y.2 a = 0 ∧ 0 ≤ g y.1 y.2 0 ∧
      (∀ s : ℝ, s ≤ 0 → 0 ≤ g y.1 y.2 s) ∧
      (∀ s : ℝ, a ≤ s → g y.1 y.2 s ≤ 0) := by
  filter_upwards [(PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hg := hg)), hψ, hclip] with y hy hbound hform
  exact Wiener.Evolution.clipped_reaction_endpoint_signs hy.2.2 ha hbound hform

end Wiener.Evolution
