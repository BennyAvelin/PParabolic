/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener
open scoped Topology

/-- The singular regularized source increments can be chosen with any
prescribed positive multiple of their tail sum below the source tolerance. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_regularized_small_tail_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) :
    let dSource : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j + (1 / 2 : ℝ) ^ j
    let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    let K : ℝ := 2 / (α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ N : ℕ, 1 ≤ N ∧
      let dseq : ℕ → ℝ := fun k => dSource (k + N)
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence α K dseq k
      (∀ i, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha i < dSource i) ∧
      (∑' k : ℕ, dseq k) < ε * a ∧
      Summable bseq ∧
      (∀ k : ℕ, 0 < bseq k ∧ α * bseq k ≤ bseq (k+1) ∧ bseq (k+1) ≤ α⁻¹ * bseq k) ∧
      C * (∑' k : ℕ, bseq k) < ε * a / 2 := by
  classical
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let K : ℝ := 2 / (α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let F : ℝ := K * ((1 + α) / (1 - α))
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hK : 0 < K := by
    dsimp [K, PParabolic.Capacity.Necessity.regularizationGamma]
    positivity
  have hF : 0 < F := by dsimp [F]; positivity
  let δ : ℝ := min (ε * a / 2) ((ε * a / 2) / (C * F + 1))
  have hden : 0 < C * F + 1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : δ * (C * F + 1) ≤ ε * a / 2 := by
    calc
      δ * (C * F + 1) ≤ ((ε * a / 2) / (C * F + 1)) * (C * F + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
      _ = ε * a / 2 := div_mul_cancel₀ _ (ne_of_gt hden)
  obtain ⟨N, hN, hsmall, hseq, _O, _L, _R, _ψ, _hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity hn p hpc hp2 T a ha hω δ hδ R0 hR0
  refine ⟨N, hN, ?_, ?_, hseq.1, hseq.2.2, ?_⟩
  · intro i
    exact lt_add_of_pos_right _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i)
  · have hδsmall : δ ≤ ε * a / 2 := min_le_left _ _
    exact hsmall.trans_le (hδsmall.trans (by nlinarith [mul_pos hε ha]))
  have hsum := hseq.2.1
  have h1 := mul_le_mul_of_nonneg_left hsum hC
  have h2 := mul_le_mul_of_nonneg_left (le_of_lt hsmall) (mul_nonneg hC hF.le)
  have hstrict : C * F * δ < ε * a / 2 := by nlinarith [hδbound]
  calc
    C * (∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence α K
        (fun j : ℕ => (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha (j + N) +
          (1 / 2 : ℝ) ^ (j + N))) k) ≤
        C * (F * (∑' j : ℕ, (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha (j + N) +
          (1 / 2 : ℝ) ^ (j + N)))) := h1
    _ ≤ C * F * δ := by nlinarith
    _ < ε * a / 2 := hstrict

end Wiener.Necessity
end
