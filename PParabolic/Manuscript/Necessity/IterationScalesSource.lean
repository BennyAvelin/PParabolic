/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
public import PParabolic.Boundary.Necessity.IterationTimeIdentities
public section
noncomputable section

namespace Wiener.Necessity

/-- Assuming `hn` and `hpc` give `2 ≤ n` and `2n/(n+1) < p`, `_hp2` gives
`p < 2`, `_hbsummable` and `_hratio` give summability and ratio bounds for `b`,
and `hb` and `hj` give positivity of `b j` and `j ≥ N-1`, the intrinsic
radius, dyadic time, iteration time, and interval satisfy the stated identities. -/
theorem iteration_scales_source
    (n N : ℕ) (p : ℝ) (b : ℤ → ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (_hp2 : p < 2)
    (_hbsummable : Summable (fun k : ℕ => b ((N : ℤ) - 1 + (k : ℤ))))
    (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j)
    (_hratio : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p))) * b j ≤ b (j + 1) ∧
      b (j + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p))))⁻¹ * b j)
    (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) :
    PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j ∧
    PParabolic.Boundary.Necessity.iterationTime j = -2 * PParabolic.Capacity.Necessity.dyadicTime j ∧
    PParabolic.Boundary.Internal.Necessity.iterationInterval j = Set.Ioo (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime j) := by
  have hp0 : 0 < p := PParabolic.Capacity.Internal.Necessity.source_exponent_pos n p hn hpc
  have hradius := PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p (b j) j hp0 (hb j hj)
  have htime := PParabolic.Boundary.Internal.Necessity.iteration_time_identities j
  exact ⟨hradius, htime.2.1, rfl⟩

end Wiener.Necessity

/-! The intrinsic radius is defined from the dyadic time scale
`dyadicTime j = 2^(-j)`. The iteration time is `-2 * dyadicTime j`, and the
iteration interval has endpoints at consecutive iteration times. -/
