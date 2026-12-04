/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
import Mathlib.Tactic
public section
namespace Wiener.Necessity

/-- Accumulate removal costs while retaining the actual intermediate values. -/
private theorem restoration_telescope (u cost : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hstep : ∀ i < k, u (i+1) ≤ u i + C * cost i) :
    u k ≤ u 0 + C * ∑ i ∈ Finset.range k, cost i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprevious : ∀ i < k, u (i+1) ≤ u i + C*cost i := by
      intro i hi
      exact hstep i (Nat.lt_succ_of_lt hi)
    have hlast := hstep k (Nat.lt_succ_self k)
    have hbound := ih hprevious
    rw [Finset.sum_range_succ, mul_add]
    linarith

end Wiener.Necessity
