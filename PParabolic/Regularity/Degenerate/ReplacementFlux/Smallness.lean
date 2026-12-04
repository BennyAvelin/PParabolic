/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RegularizedMass
public import PParabolic.Analysis.Exponent
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Filter
open scoped Topology
namespace Wiener.Necessity

/-- A genuine strict margin chosen before source/physical parameters preserves
both smoothing smallness and unit-normalized cutoff-error smallness. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_regularization_smallness_margin (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (R L D S V : ℝ), 0 < R →
      D*S^r ≤ c0*R^L →
      ∀ᶠ eps in 𝓝 (0 : ℝ), D*(S+eps*V)^r < c*R^L ∧ D*(S+eps*V)^r < R^L := by
  let c0 := min (c/2) (1/2)
  have h0 : 0 < c0 := lt_min (by linarith) (by norm_num)
  refine ⟨c0,h0,?_⟩
  intro R L D S V hR hsmall
  have hpow : 0 < R^L := Real.rpow_pos_of_pos hR _
  have hcc : c0 < c := (min_le_left _ _).trans_lt (by linarith)
  have hc1 : c0 < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs1 : D*S^r < c*R^L := hsmall.trans_lt (mul_lt_mul_of_pos_right hcc hpow)
  have hs2 : D*S^r < 1*R^L := hsmall.trans_lt (mul_lt_mul_of_pos_right hc1 hpow)
  have H1 := PParabolic.Regularity.Internal.Necessity.eventually_shifted_mass_small S V D c R r L hr hs1
  have H2 := PParabolic.Regularity.Internal.Necessity.eventually_shifted_mass_small S V D 1 R r L hr hs2
  simpa only [one_mul] using H1.and H2

/-- Unit-normalized source smallness bounds the exact cutoff error ratio. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.cutoff_error_ratio_le_one (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R D S : ℝ) (hR : 0 < R) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hs : D*S^(p.val-2) ≤ R^((n:ℝ)*(p.val-2)+p.val)) :
    R^(-p.val)*(D*S^(p.val-2))^(p.val/((n:ℝ)*(p.val-2)+p.val)) ≤ 1 := by
  let L := (n:ℝ)*(p.val-2)+p.val
  have hL : 0 < L := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (by linarith)) p.pos
  have H := Real.rpow_le_rpow (mul_nonneg hD (Real.rpow_nonneg hS _)) hs (div_nonneg p.pos.le hL.le)
  have he : (R^L)^(p.val/L) = R^p.val := by
    rw [← Real.rpow_mul hR.le]
    congr 1
    field_simp
  have hi : R^(-p.val)*R^p.val = 1 := by
    rw [Real.rpow_neg hR.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hR p.val).ne']
  calc
    _ ≤ R^(-p.val)*(R^L)^(p.val/L) := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hR.le _)
    _ = 1 := by rw [he,hi]
end Wiener.Necessity
