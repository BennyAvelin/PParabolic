/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Series.Geometric
public import PParabolic.Boundary.Selection.Residue
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection


/-! Injective geometric block charging and exact half-weight accounting. -/
public section
open scoped BigOperators
namespace Wiener.Selection

/-- Dominate one charged block by a positive geometric series with the same spacing. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.dyadic_block_sum {α : Type*} [DecidableEq α] (D : Finset α)
    (g : α → ℕ) (hgpos : ∀ k ∈ D, 0 < g k) (hginj : Set.InjOn g D)
    (q : α → ℝ) (d C w : ℝ) (m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hweight : ∀ k ∈ D, q k ≤ C * (2 : ℝ) ^ (-((m * g k : ℕ) : ℝ) / d) * w)
    (hseries : C * (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / d)) ^ (n + 1)) ≤ 1) :
    (∑ k ∈ D, q k) ≤ w := by
  obtain ⟨hz0, hz1, _, _⟩ := PParabolic.Analysis.Internal.Selection.dyadic_series d hd m hm
  have hrewrite (k : α) :
      C * (2 : ℝ) ^ (-((m * g k : ℕ) : ℝ) / d) * w =
        (C * w) * ((2 : ℝ) ^ (-(m : ℝ) / d)) ^ (g k) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
    have he : -((m : ℝ) * (g k : ℝ)) / d = (-(m : ℝ) / d) * (g k : ℝ) := by ring
    rw [he]
    ring
  calc
    (∑ k ∈ D, q k) ≤ ∑ k ∈ D, (C * w) * ((2 : ℝ) ^ (-(m : ℝ) / d)) ^ (g k) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← hrewrite]
      exact hweight k hk
    _ ≤ (C * w) * (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / d)) ^ (n + 1)) :=
      PParabolic.Analysis.Internal.Selection.injective_geometric_majorant D g hgpos hginj _ _ hz0.le hz1 (mul_nonneg hC hw)
    _ = w * (C * (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / d)) ^ (n + 1))) := by ring
    _ ≤ w * 1 := mul_le_mul_of_nonneg_left hseries hw
    _ = w := mul_one w

/-- Exact partition accounting: every discarded point is charged once, and each block is
bounded by its selected point. The block functions are constructed inside this proof. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.charging_half (F S : Finset ℕ) (hSF : S ⊆ F) (q : ℕ → ℝ)
    (P : ℕ → ℕ → Prop)
    (hcover : ∀ k ∈ F, k ∉ S → ∃ i ∈ S, P i k)
    (hblock : ∀ i ∈ S, ∀ D : Finset {k // k ∈ F \ S},
      (∀ k ∈ D, P i k.val) → (∑ k ∈ D, q k.val) ≤ q i) :
    (∑ k ∈ F, q k) ≤ 2 * ∑ i ∈ S, q i := by
  classical
  have hc : ∀ k : {k // k ∈ F \ S}, ∃ i, i ∈ S ∧ P i k.val := by
    intro k
    exact hcover k.val (Finset.mem_sdiff.mp k.property).1 (Finset.mem_sdiff.mp k.property).2
  choose A hAS hAP using hc
  have hsum : (∑ k ∈ F \ S, q k) =
      ∑ i ∈ S, ∑ k : {k // k ∈ F \ S} with A k = i, q k.val := by
    rw [Finset.sum_subtype (F \ S) (fun _ => Iff.rfl) q]
    exact (Finset.sum_fiberwise_of_maps_to (fun k _ => hAS k) (fun k => q k.val)).symm
  have hdiscard : (∑ k ∈ F \ S, q k) ≤ ∑ i ∈ S, q i := by
    rw [hsum]
    apply Finset.sum_le_sum
    intro i hi
    apply hblock i hi
    intro k hk
    have hAi : A k = i := (Finset.mem_filter.mp hk).2
    exact hAi ▸ hAP k
  have hpartition := Finset.sum_sdiff (f := q) hSF
  linarith only [hdiscard, hpartition]

end Wiener.Selection
