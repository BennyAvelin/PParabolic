/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.CapMomentMembership
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity
/-- Exact source cap coefficient, preserving zero source mass. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_cap_moment_coefficient (C : ℝ≥0) (E k M a : ℝ)
    (hM : 0 ≤ M) (ha : 0 ≤ a) :
    (C:ℝ≥0∞)*(ENNReal.ofReal M)^a*ENNReal.ofReal (E*k*M) =
      ENNReal.ofReal ((C:ℝ)*E*k*M^(1+a)) := by
  rw [ENNReal.coe_nnreal_eq C,ENNReal.ofReal_rpow_of_nonneg hM ha,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg C) (Real.rpow_nonneg hM a))]
  congr 1
  rw [Real.rpow_one_add' hM (by positivity : 1+a ≠ 0)]
  ring
/-- Exact high-level power after division by the cap moment threshold. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_cap_distribution_normalization (B M k a q : ℝ) (hk : 0 < k) :
    B*k*M^(1+a)/k^q = B*M^(1+a)*k^(1-q) := by
  rw [Real.rpow_sub hk,Real.rpow_one]
  ring
end Wiener.Necessity
