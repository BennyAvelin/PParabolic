/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeExponents
public import PParabolic.Regularity.Degenerate.ReplacementFlux.Smallness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- The cutoff moment has the same source scale as the primitive correction
under the unit-normalized source smallness, with its exact radius factor. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_cutoff_moment_bound (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R D S K : ℝ) (hR : 0 < R) (hD : 0 < D) (hS : 0 < S) (hK : 0 ≤ K)
    (hs : D*S^(p.val-2) ≤ R^((n:ℝ)*(p.val-2)+p.val)) :
    let L := (n:ℝ)*(p.val-2)+p.val
    let beta := (p.val-2)/(2*(p.val-1))
    let gamma := 1/(2*(p.val-1))
    K*(R^(-p.val)*S^(1+p.val*(p.val-2+beta)/L)*D^(1+gamma-(n:ℝ)*(p.val-2+beta)/L)) ≤
      K*(S^(1+p.val*beta/L)*D^(gamma-(n:ℝ)*beta/L)) := by
  dsimp only
  rw [PParabolic.Regularity.Internal.Necessity.homogeneous_cutoff_error_monomial n p hp R D S hR hD hS]
  apply mul_le_mul_of_nonneg_left _ hK
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hD.le _))
    (PParabolic.Regularity.Internal.Necessity.cutoff_error_ratio_le_one n p hp R D S hR hD.le hS.le hs)

/-- Algebraic absorption of the two quantitatively estimated energy terms.
This helper does not assert that the actual source energy terms satisfy
these estimates; their analytic identification remains a separate obligation. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.weighted_energy_absorption (beta E J K1 K2 C B : ℝ)
    (hb : 0 < beta) (_hC : 0 ≤ C)
    (hprincipal : J ≤ E) (henergy : (beta/2)*E ≤ K1*B+C*(K2*B)) :
    J ≤ ((2/beta)*(K1+C*K2))*B := by
  have hmain : (beta/2)*J ≤ (K1+C*K2)*B := by
    calc
      _ ≤ (beta/2)*E := mul_le_mul_of_nonneg_left hprincipal (by positivity)
      _ ≤ _ := henergy.trans_eq (by ring)
  have hb2 : 0 < beta/2 := by positivity
  have hid : (beta/2)*(((2/beta)*(K1+C*K2))*B) = (K1+C*K2)*B := by
    field_simp
  rw [← hid] at hmain
  exact (mul_le_mul_iff_right₀ hb2).mp hmain
end Wiener.Necessity
