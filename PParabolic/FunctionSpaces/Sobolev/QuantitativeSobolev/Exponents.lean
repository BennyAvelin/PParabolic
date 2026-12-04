/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module

public import PParabolic.Analysis.Exponent
namespace Wiener
end Wiener


/-! # Literal admissible Sobolev exponents for both Moser tracks -/

@[expose] public section

namespace Wiener

/-- Critical kappa below dimension; a fixed finite kappa in the remaining range. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.moserSobolevKappa (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  if p.val < (n : ℝ) then (n : ℝ) / ((n : ℝ) - p.val) else 2

/-- Below dimension use the original gradient exponent; otherwise lower it to
make the value exponent exactly `2*p`. Both formulas depend only on n and p. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  if p.val < (n : ℝ) then p.val else 2 * p.val * (n : ℝ) / ((n : ℝ) + 2 * p.val)

/-- The literal exponents cover every p>1 in dimension at least two. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    1 < PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p ∧
    1 ≤ PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent n p ∧
    PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent n p ≤ p.val ∧
    PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent n p < (n : ℝ) ∧
    (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val)⁻¹ =
      (PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent n p)⁻¹ - (n : ℝ)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le two_pos hn2
  by_cases hpn : p.val < (n : ℝ)
  · simp only [PParabolic.FunctionSpaces.Internal.moserSobolevKappa, PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent, if_pos hpn]
    have hgap : 0 < (n : ℝ) - p.val := sub_pos.mpr hpn
    refine ⟨(one_lt_div hgap).2 (by linarith only [p.pos]), p.one_lt.le, le_rfl, hpn, ?_⟩
    field_simp [hn0.ne', p.pos.ne']
  · have hnp : (n : ℝ) ≤ p.val := le_of_not_gt hpn
    have hden : 0 < (n : ℝ) + 2 * p.val := by linarith only [hn0, p.pos]
    simp only [PParabolic.FunctionSpaces.Internal.moserSobolevKappa, PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent, if_neg hpn]
    refine ⟨by norm_num, (le_div_iff₀ hden).2 ?_, (div_le_iff₀ hden).2 ?_,
      (div_lt_iff₀ hden).2 ?_, ?_⟩
    · nlinarith only [hn2, hnp, p.pos]
    · nlinarith only [hnp, p.pos]
    · nlinarith only [hn0]
    · field_simp [hn0.ne', p.pos.ne']
      ring

/-- In the singular range, the literal interpolation exponent is exactly p/n. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.moserSobolevKappa_theta_critical {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpn : p.val < (n : ℝ)) :
    1 - (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p)⁻¹ = p.val / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  simp only [PParabolic.FunctionSpaces.Internal.moserSobolevKappa, if_pos hpn]
  field_simp [hn0.ne']
  ring

/-- The physical parabolic radius exponent is nonnegative for the fixed choice.
It vanishes exactly in the critical branch and remains positive above dimension. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.moserSobolev_radius_exponent_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    0 ≤ p.val - (n : ℝ) * ((PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p) := by
  have hκ := (PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p).1
  have hθ : (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p =
      1 - (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p)⁻¹ := by
    field_simp [(zero_lt_one.trans hκ).ne']
  rw [hθ]
  by_cases hpn : p.val < (n : ℝ)
  · rw [PParabolic.FunctionSpaces.Internal.moserSobolevKappa_theta_critical hn p hpn]
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn))
    have he : (n : ℝ) * (p.val / (n : ℝ)) = p.val := by field_simp
    rw [he, sub_self]
  · simp only [PParabolic.FunctionSpaces.Internal.moserSobolevKappa, if_neg hpn]
    norm_num
    linarith only [le_of_not_gt hpn, p.pos]

end Wiener
