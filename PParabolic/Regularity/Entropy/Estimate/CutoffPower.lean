/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Pow
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Smooth integer-power weights and their literal physical gradients. -/

public section
noncomputable section
open Set
open scoped ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- Actual Euclidean-gradient formula for the source integer-power cutoff. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.gradient_cutoff_pow {n : ℕ} {η : PParabolic.Space n → ℝ}
    (hη : ContDiff ℝ ∞ η) (k : ℕ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => η y ^ k) x =
      ((k : ℝ) * η x ^ (k - 1)) • PParabolic.FunctionSpaces.smoothSpatialGradient η x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => η y ^ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
    ((k : ℝ) * η x ^ (k - 1)) * fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hd := ((hη.differentiable (by norm_num)) x).hasFDerivAt.pow k
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]

/-- Positive integer powers retain the actual compact interior support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tsupport_cutoff_pow_subset {n : ℕ} (η : PParabolic.Space n → ℝ)
    {k : ℕ} (hk : 0 < k) : tsupport (fun x => η x ^ k) ⊆ tsupport η := by
  apply closure_mono
  intro x hx
  contrapose! hx
  apply Function.notMem_support.mpr
  rw [Function.notMem_support.mp hx, zero_pow hk.ne']

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.hasCompactSupport_cutoff_pow {n : ℕ} {η : PParabolic.Space n → ℝ}
    (hcη : HasCompactSupport η) {k : ℕ} (hk : 0 < k) :
    HasCompactSupport (fun x => η x ^ k) :=
  hcη.isCompact.of_isClosed_subset isClosed_closure (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tsupport_cutoff_pow_subset η hk)

/-- The weight inherits bounds and the physical-gradient bound independently
of all states of the solution. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.cutoff_pow_bounds {n : ℕ} {η : PParabolic.Space n → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {K : ℝ} (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ K)
    (k : ℕ) :
    (∀ x, 0 ≤ η x ^ k ∧ η x ^ k ≤ 1) ∧
    (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => η y ^ k) x‖ ≤ (k : ℝ) * K) := by
  refine ⟨fun x => ⟨pow_nonneg (hη01 x).1 k,
    pow_le_one₀ (hη01 x).1 (hη01 x).2⟩, ?_⟩
  intro x
  rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.gradient_cutoff_pow hη k x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (hη01 x).1 _))]
  calc
    (k : ℝ) * η x ^ (k - 1) * ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤
        (k : ℝ) * 1 * K :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (hη01 x).1 (hη01 x).2)
          (Nat.cast_nonneg k))
        (hgrad x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (by norm_num))
    _ = (k : ℝ) * K := by rw [mul_one]

end Wiener.LocalEnergy.Entropy.Estimate
