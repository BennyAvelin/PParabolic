/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Analysis.SmoothCompactCutoff

/-! Every smooth test on an open set is a difference of two nonnegative smooth tests. -/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace PParabolic.Analysis

variable {n : ℕ} {U : Set (Space n × ℝ)}

/-- On an open set, every smooth test `φ` is dominated by a nonnegative smooth test `ζ`
in the sense that `φ + ζ` is also nonnegative. The test `ζ` is a multiple of a cutoff that
equals one near the support of `φ`. -/
theorem exists_nonneg_smoothTest_add_nonneg (hU : IsOpen U) (φ : smoothTestSubmodule U) :
    ∃ ζ : smoothTestSubmodule U, (∀ y, 0 ≤ (ζ : Space n × ℝ → ℝ) y) ∧
      ∀ y, 0 ≤ ((φ + ζ : smoothTestSubmodule U) : Space n × ℝ → ℝ) y := by
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
    Internal.exists_smooth_compact_cutoff φ.property.2.1 hU φ.property.2.2
  obtain ⟨C, hC⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
  let ζ : smoothTestSubmodule U :=
    ⟨fun y => |C| * χ y, contDiff_const.mul hχ, hcχ.mul_left,
      (tsupport_mul_subset_right (f := fun _ => |C|) (g := χ)).trans hsχ⟩
  have hζ : ∀ y, 0 ≤ (ζ : Space n × ℝ → ℝ) y := fun y => mul_nonneg (abs_nonneg C) (hχ01 y).1
  refine ⟨ζ, hζ, fun y => ?_⟩
  change 0 ≤ (φ : Space n × ℝ → ℝ) y + |C| * χ y
  by_cases hy : y ∈ tsupport (φ : Space n × ℝ → ℝ)
  · have hχy : χ y = 1 := (eventually_nhdsSet_iff_forall.mp hχone y hy).self_of_nhds
    rw [hχy, mul_one]
    have hbound := (abs_le.mp (show |(φ : Space n × ℝ → ℝ) y| ≤ C by
      simpa only [Real.norm_eq_abs] using hC y)).1
    linarith only [hbound, le_abs_self C]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_add]
    exact hζ y

/-- On an open set, every smooth test is a difference of two pointwise nonnegative smooth
tests. -/
theorem exists_nonneg_smoothTest_sub (hU : IsOpen U) (φ : smoothTestSubmodule U) :
    ∃ ψ ζ : smoothTestSubmodule U, (∀ y, 0 ≤ (ψ : Space n × ℝ → ℝ) y) ∧
      (∀ y, 0 ≤ (ζ : Space n × ℝ → ℝ) y) ∧ φ = ψ - ζ := by
  obtain ⟨ζ, hζ, hsum⟩ := exists_nonneg_smoothTest_add_nonneg hU φ
  exact ⟨φ + ζ, ζ, hsum, hζ, by abel⟩

end PParabolic.Analysis
