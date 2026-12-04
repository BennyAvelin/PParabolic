/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IterationExcess
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener

/-- Reindex the source tail, preserving its successive ratios and its whole sum. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_integer_reindex (N : ℕ) (bseq : ℕ → ℝ) (α : ℝ)
    (hb : ∀ k, 0 < bseq k ∧ α*bseq k ≤ bseq (k+1) ∧ bseq (k+1) ≤ α⁻¹*bseq k)
    (hsum : Summable bseq) :
    let base : ℤ := (N:ℤ)-1
    let b : ℤ → ℝ := fun j => bseq (j-base).toNat
    (∀ j, base ≤ j → 0 < b j) ∧
    (∀ j, base ≤ j → α*b j ≤ b (j+1) ∧ b (j+1) ≤ α⁻¹*b j) ∧
    Summable (fun j : {j : ℤ // base ≤ j} => b j.val) ∧
    (∑' j : {j : ℤ // base ≤ j}, b j.val) = ∑' k : ℕ, bseq k := by
  classical
  let base : ℤ := (N:ℤ)-1
  let b : ℤ → ℝ := fun j => bseq (j-base).toNat
  let f : ℕ → {j : ℤ // base ≤ j} := fun k => ⟨base+k, by omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have h' := congrArg Subtype.val h
      dsimp [f] at h'
      omega
    · intro j
      refine ⟨(j.val-base).toNat, ?_⟩
      apply Subtype.ext
      dsimp [f]
      have hj : 0 ≤ j.val-base := by omega
      rw [Int.toNat_of_nonneg hj]
      omega
  let e : ℕ ≃ {j : ℤ // base ≤ j} := Equiv.ofBijective f hf
  have he (k : ℕ) : b (e k).val = bseq k := by
    change bseq ((base+(k:ℤ))-base).toNat = bseq k
    congr 1
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro j _hj
    exact (hb (j-base).toNat).1
  · intro j hj
    change α*b j ≤ b (j+1) ∧ b (j+1) ≤ α⁻¹*b j
    have hk : (j+1-base).toNat = (j-base).toNat+1 := by omega
    simpa only [b,hk] using (hb (j-base).toNat).2
  · change Summable (fun j : {j : ℤ // base ≤ j} => b j.val)
    apply (e.summable_iff).mp
    change Summable (fun k : ℕ => b (e k).val)
    simpa only [he] using hsum
  · calc
      (∑' j : {j : ℤ // base ≤ j}, b j.val) = ∑' k : ℕ, b (e k).val := (e.tsum_eq _).symm
      _ = ∑' k : ℕ, bseq k := by simp only [he]
end Wiener.Necessity
end
