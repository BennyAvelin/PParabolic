/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.Young
public import PParabolic.Regularity.Entropy.Calculus.Cutoff
public import PParabolic.Regularity.Entropy.Estimate.CutoffPower
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The actual entropy flux-error absorption, with zero cutoff values included. -/

public section
noncomputable section
open scoped ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- The source cross term is absorbed with a coefficient depending only on p.
The remainder is the literal division-free monomial. At eta=0 both sides have
the proved zero value; no quotient convention is an extra assumption. -/
private theorem exists_entropy_cutoff_flux_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (v d : PParabolic.HilbertVec n)
      (e s η : ℝ) (k : ℕ),
      0 < e → 0 ≤ s → 0 ≤ η → p.val < (k : ℝ) →
      |PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s * inner ℝ (PParabolic.Equation.pFlux p v) (((k : ℝ) * η ^ (k - 1)) • d)| ≤
        (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s * ‖v‖ ^ p.val * η ^ k +
          C * e ^ (1 - p.val) * (1+s) ^ ((p.val-1)*(1+e)) *
            (k : ℝ) ^ p.val * η ^ ((k : ℝ)-p.val) * ‖d‖ ^ p.val := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_flux_entropy_young_constant p
  refine ⟨C, hC, ?_⟩
  intro n v d e s η k he hs hη hk
  have hk1 : 1 < k := by exact_mod_cast (p.one_lt.trans hk)
  by_cases hη0 : η = 0
  · subst η
    have hkm : k - 1 ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    simp only [zero_pow hkm, mul_zero, zero_smul, inner_zero_right,
      zero_pow hk0, Real.zero_rpow (sub_pos.mpr hk).ne', abs_zero, zero_add, zero_mul, le_refl]
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hcoeff : 0 ≤ (k : ℝ) * η ^ (k - 1) :=
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hη _)
    have h := hY n v (((k : ℝ) * η ^ (k - 1)) • d)
      (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s) (η ^ k) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature_pos he s) (pow_pos hηpos k)
    have hrem : C * (|PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s| ^ p.val / PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s ^ (p.val - 1)) *
        ‖((k : ℝ) * η ^ (k - 1)) • d‖ ^ p.val / (η ^ k) ^ (p.val - 1) =
        C * (|PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s| ^ p.val / PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s ^ (p.val - 1)) *
          ((k : ℝ) ^ p.val * η ^ ((k : ℝ) - p.val) * ‖d‖ ^ p.val) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
      have hq := PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoff_quotient p.one_lt hk hη (norm_nonneg d)
      calc
        _ = C * (|PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s| ^ p.val / PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s ^ (p.val - 1)) *
            ((((k : ℝ) * η ^ (k - 1)) * ‖d‖) ^ p.val /
              (η ^ k) ^ (p.val - 1)) := by ring
        _ = _ := by rw [hq]
    rw [hrem] at h
    have hquot := PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_quotient_le he p.pos.le hs
    have hfactor : 0 ≤ (k : ℝ) ^ p.val * η ^ ((k : ℝ)-p.val) * ‖d‖ ^ p.val :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (Real.rpow_nonneg hη _)) (Real.rpow_nonneg (norm_nonneg d) _)
    have herror := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hquot hC) hfactor
    calc
      _ ≤ _ := h
      _ ≤ (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s * ‖v‖ ^ p.val * η ^ k +
          C * (e ^ (1-p.val) * (1+s) ^ ((p.val-1)*(1+e))) *
            ((k : ℝ) ^ p.val * η ^ ((k : ℝ)-p.val) * ‖d‖ ^ p.val) :=
        add_le_add_right herror _
      _ = _ := by ring

/-- The absorption theorem applies to the actual physical gradient of eta^k,
not to an abstract vector assumed to have the product-gradient formula. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_gradient_flux_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (η : PParabolic.Space n → ℝ), ContDiff ℝ ∞ η →
      ∀ (x : PParabolic.Space n) (v : PParabolic.HilbertVec n) (e s : ℝ) (k : ℕ),
      0 < e → 0 ≤ s → 0 ≤ η x → p.val < (k : ℝ) →
      |PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s * inner ℝ (PParabolic.Equation.pFlux p v)
        (PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => η y ^ k) x)| ≤
        (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s * ‖v‖ ^ p.val * η x ^ k +
          C * e ^ (1-p.val) * (1+s) ^ ((p.val-1)*(1+e)) *
            (k : ℝ) ^ p.val * η x ^ ((k : ℝ)-p.val) *
              ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ^ p.val := by
  obtain ⟨C, hC, hY⟩ := Wiener.LocalEnergy.Entropy.Estimate.exists_entropy_cutoff_flux_constant p
  refine ⟨C, hC, ?_⟩
  intro n η hη x v e s k he hs hηx hk
  rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.gradient_cutoff_pow hη]
  exact hY n v (PParabolic.FunctionSpaces.smoothSpatialGradient η x) e s (η x) k he hs hηx hk

end Wiener.LocalEnergy.Entropy.Estimate
