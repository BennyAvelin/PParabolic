/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Calculus.Scalar
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy


/-! Natural entropy cutoff powers and their zero-safe quotient algebra. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Entropy

/-- A natural cutoff power chosen solely from `p`, strictly beyond the source threshold. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower (p : ℝ) : ℕ := ⌈p/(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p)⌉₊ + 1

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt {p : ℝ} : p/(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p) < (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p : ℝ) := by
  have h := Nat.le_ceil (p/(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p))
  unfold PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower
  push_cast
  linarith

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt_p {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    p < (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p : ℝ) := by
  have ha := PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha_mem_Ioo hp hp2
  have h : p ≤ p/(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p) := (le_div_iff₀ (by linarith only [ha.2])).mpr (by nlinarith only [ha.1, hp])
  exact h.trans_lt PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_two_le {p : ℝ} (hp : 1 < p) (hp2 : p < 2) : 2 ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p := by
  have h : (1 : ℝ) < PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p := hp.trans (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt_p hp hp2)
  have : 1 < PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p := by exact_mod_cast h
  omega

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoff_residual_pos {p : ℝ} :
    0 < (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p : ℝ)-p/(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p) := sub_pos.mpr PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt

/-- The literal derivative quotient equals the division-free cutoff expression,
including at zero. The strict inequality `p < k` fixes its zero value. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoff_quotient {p η g : ℝ} {k : ℕ}
    (hp : 1 < p) (hk : p < (k : ℝ)) (hη : 0 ≤ η) (hg : 0 ≤ g) :
    ((k : ℝ)*η^(k-1)*g)^p / (η^k : ℝ)^(p-1) =
      (k : ℝ)^p * η^((k : ℝ)-p) * g^p := by
  have hk1 : 1 < k := by exact_mod_cast (hp.trans hk)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hη0 : η = 0
  · subst η
    have hkm : k-1 ≠ 0 := by omega
    simp only [zero_pow hkm, mul_zero, zero_mul, Real.zero_rpow (ne_of_gt (by linarith : 0 < p)),
      zero_div, Real.zero_rpow (ne_of_gt (sub_pos.mpr hk))]
  · have hηp : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    rw [Real.mul_rpow (mul_nonneg hk0 (pow_nonneg hη _)) hg,
      Real.mul_rpow hk0 (pow_nonneg hη _), ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul hη, ← Real.rpow_mul hη]
    have hpow : η^((k-1 : ℕ)*p) / η^((k : ℝ)*(p-1)) = η^((k : ℝ)-p) := by
      rw [← Real.rpow_sub hηp]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    rw [← hpow]
    ring

/-- Factorization used by Holder. It remains valid at a zero cutoff; a residual
exponent equal to zero is allowed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoff_holder_factorization {p a η u g : ℝ} {k : ℕ}
    (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) (hη : 0 ≤ η) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (_hk : p/(1-a) ≤ (k : ℝ)) (hkp : p < (k : ℝ)) :
    (1+u)^a * η^((k : ℝ)-p) * g^p =
      ((1+u)*η^k)^a * (η^((k : ℝ)-p/(1-a))*g^(p/(1-a)))^(1-a) := by
  have hb : 0 < 1+u := by linarith
  have hden : 1-a ≠ 0 := ne_of_gt (sub_pos.mpr ha1)
  by_cases hη0 : η = 0
  · subst η
    have hk0 : k ≠ 0 := by
      intro h
      have hcast : (k : ℝ) = 0 := by simp only [h, Nat.cast_zero]
      linarith
    simp only [Real.zero_rpow (ne_of_gt (sub_pos.mpr hkp)), mul_zero,
      zero_mul, zero_pow hk0, Real.zero_rpow ha.ne']
  · have hηp : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    rw [Real.mul_rpow hb.le (pow_nonneg hη _),
      Real.mul_rpow (Real.rpow_nonneg hη _) (Real.rpow_nonneg hg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hη, ← Real.rpow_mul hη, ← Real.rpow_mul hg]
    have hexp : p/(1-a)*(1-a) = p := div_mul_cancel₀ p hden
    rw [hexp]
    have he : (k : ℝ)-p = (k : ℝ)*a + ((k : ℝ)-p/(1-a))*(1-a) := by
      field_simp
      ring
    rw [he, Real.rpow_add hηp]
    ring

end Wiener.LocalEnergy.Entropy
end
