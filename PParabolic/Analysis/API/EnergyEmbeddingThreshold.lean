/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.EuclideanBall

/-! The energy embedding threshold in extended nonnegative real order. -/

@[expose] public section

open scoped ENNReal

namespace PParabolic.Analysis

/-- Every extended exponent above two exceeds the energy threshold, including infinity. -/
theorem embedding_threshold_of_two_lt {n : ℕ} {q : ℝ≥0∞} (hq : 2 < q) :
    ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 2)) < q := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
    apply (div_lt_iff₀ (by linarith : 0 < (n : ℝ) + 2)).2
    linarith
  calc
    ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 2)) < ENNReal.ofReal (2 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h
    _ = 2 := by norm_num
    _ < q := hq

end PParabolic.Analysis
