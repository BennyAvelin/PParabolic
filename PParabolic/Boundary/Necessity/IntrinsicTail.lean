/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
The prescribed infinite tail bound for the literal compatible intrinsic recurrence. -/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.StrongWeak
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.BochnerIdeal
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import PParabolic.Boundary.Necessity.IntrinsicRecurrence
public import Mathlib.Data.PNat.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Order
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Necessity
private theorem infinite_intrinsic_tail_original
    (n N : ℕ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp : p < 2) (hC0 : 0 < C0) (hCθ : 0 < Cθ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j)
    (hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j)
    (hsum : Summable (fun j : {j : ℤ // (N : ℤ) - 1 ≤ j} => b j.val)) :
    let c := PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r
    c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧ Monotone c ∧
      (∀ j, 0 ≤ c j) ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Cθ *
          ((if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
            (p / (p + n * (p - 2))) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / (p + n * (p - 2))) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p) ^ (1 / (2 - p)))) ∧
      (∀ (J : ℤ) (_hJ : (N : ℤ) - 1 ≤ J) (j : ℤ)
        (_hj0 : (N : ℤ) - 1 ≤ j) (_hj1 : j ≤ J),
        c ⟨j, by omega⟩ ≤
          Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) ∧
      (∀ j : ℤ, (N : ℤ) - 1 ≤ j →
        (∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) ≤
          ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val) ∧
      ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ ≤
          Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val := by
  classical
  obtain ⟨hc0, hmono, hnonneg, hstep, hfinite⟩ :=
    PParabolic.Boundary.Internal.Necessity.infinite_intrinsic_recurrence_original n N p C0 Cθ b r hn hpc hp hC0 hCθ hb hr hintr
  have htail (j : ℤ) :
      (∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) ≤
        ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val := by
    let s := (Finset.Icc ((N : ℤ) - 1) j).subtype (fun k => (N : ℤ) - 1 ≤ k)
    have heq : (∑ k ∈ s, b k.val) = ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k := by
      exact Finset.sum_subtype_of_mem b (fun k hk => (Finset.mem_Icc.mp hk).1)
    rw [← heq]
    exact hsum.sum_le_tsum s (fun k _ => (hb k.val k.property).le)
  refine ⟨hc0, hmono, hnonneg, hstep, hfinite, fun j _ => htail j, ?_⟩
  intro j hj
  exact (hfinite j hj j hj le_rfl).trans
    (mul_le_mul_of_nonneg_left (htail j)
      (mul_nonneg hCθ.le (add_nonneg (Real.rpow_nonneg hC0.le _)
        (Real.rpow_nonneg (by norm_num) _))))


end Wiener.Necessity
end
