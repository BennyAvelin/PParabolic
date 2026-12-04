/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Bounded iteration with the explicit geometric absorption factor. -/

public section
noncomputable section

open Filter Finset Set
open scoped Topology

namespace Wiener.LocalEnergy.Moser.Iteration

/-- The finite iteration displays both the terminal term and every gap cost. -/
private theorem sequence_hole_filling_finite {theta t D : ℝ} {x : ℕ → ℝ}
    (htheta : 0 ≤ theta)
    (hstep : ∀ j, x j ≤ theta*x (j+1)+D*t^j) (n : ℕ) :
    x 0 ≤ theta^n*x n + D*∑ j ∈ range n, (theta*t)^j := by
  induction n with
  | zero => simp only [pow_zero, one_mul, range_zero, sum_empty, mul_zero, add_zero, le_refl]
  | succ n ih =>
    have hs := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg htheta n)
    rw [sum_range_succ, pow_succ]
    calc
      x 0 ≤ theta^n*x n+D*∑ j ∈ range n, (theta*t)^j := ih
      _ ≤ theta^n*(theta*x (n+1)+D*t^n)+D*∑ j ∈ range n, (theta*t)^j :=
        add_le_add hs le_rfl
      _ = theta^n*theta*x (n+1)+D*((∑ j ∈ range n, (theta*t)^j)+(theta*t)^n) := by
        rw [mul_pow]
        ring

/-- Boundedness kills the terminal term. No sign assumption on `x` is needed. -/
private theorem bounded_sequence_hole_filling {theta t D B : ℝ} {x : ℕ → ℝ}
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (ht0 : 0 ≤ t) (hq : theta*t < 1)
    (hbound : ∀ j, x j ≤ B)
    (hstep : ∀ j, x j ≤ theta*x (j+1)+D*t^j) :
    x 0 ≤ D/(1-theta*t) := by
  have hq0 : 0 ≤ theta*t := mul_nonneg htheta0 ht0
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq).tendsto_sum_nat
  have hterminal := (tendsto_pow_atTop_nhds_zero_of_lt_one htheta0 htheta1).mul_const B
  have hlim : Tendsto
      (fun n : ℕ => theta^n*B+D*∑ j ∈ range n, (theta*t)^j) atTop
      (𝓝 (D/(1-theta*t))) := by
    simpa only [zero_mul, zero_add, div_eq_mul_inv] using
      hterminal.add (hgeom.const_mul D)
  apply ge_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    (sequence_hole_filling_finite htheta0 hstep n).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg htheta0 n)) le_rfl)

/-- An explicit admissible geometric ratio, including theta=0. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio {theta b : ℝ}
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) (hb : 0 < b) :
    ∃ lambda : ℝ, 0 < lambda ∧ lambda < 1 ∧ theta*lambda^(-b) < 1 := by
  let t : ℝ := (1+theta)/2
  have ht0 : 0 < t := by dsimp [t]; linarith only [htheta0]
  have ht1 : t < 1 := by dsimp [t]; linarith only [htheta1]
  have hthetat : theta < t := by dsimp [t]; linarith only [htheta1]
  refine ⟨t^(b⁻¹), Real.rpow_pos_of_pos ht0 _,
    Real.rpow_lt_one ht0.le ht1 (inv_pos.mpr hb), ?_⟩
  rw [← Real.rpow_mul ht0.le, show b⁻¹ * (-b) = -1 by field_simp,
    Real.rpow_neg_one]
  exact (mul_inv_lt_iff₀ ht0).2 (by simpa only [one_mul] using hthetat)

/-- The source radii increase from `sigma` to `rho`. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius (sigma rho lambda : ℝ) (j : ℕ) : ℝ :=
  rho-(rho-sigma)*lambda^j

private theorem fillingRadius_gap (sigma rho lambda : ℝ) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius sigma rho lambda (j+1)-PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius sigma rho lambda j =
      (rho-sigma)*(1-lambda)*lambda^j := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius, pow_succ]
  ring

/-- A scalar radius inequality gives the geometric factor in the degenerate
Moser iteration. The boundedness input is the bounded-source assumption. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling {M : ℝ → ℝ} {sigma rho theta b C B lambda : ℝ}
    (hsr : sigma < rho) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hlambda0 : 0 < lambda) (hlambda1 : lambda < 1)
    (hsmall : theta*lambda^(-b) < 1)
    (hbound : ∀ r ∈ Ico sigma rho, M r ≤ B)
    (hstep : ∀ r s, sigma ≤ r → r < s → s < rho →
      M r ≤ theta*M s+C*(s-r)^(-b)) :
    M sigma ≤ C*(rho-sigma)^(-b)*(1-lambda)^(-b)/
      (1-theta*lambda^(-b)) := by
  have hgap : 0 < rho-sigma := sub_pos.mpr hsr
  have hlamgap : 0 < 1-lambda := sub_pos.mpr hlambda1
  have hrad (j : ℕ) : PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius sigma rho lambda j ∈ Ico sigma rho := by
    have hpow0 := pow_pos hlambda0 j
    have hpow1 := pow_le_one₀ hlambda0.le hlambda1.le (n := j)
    constructor
    · dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius]
      nlinarith only [mul_le_mul_of_nonneg_left hpow1 hgap.le]
    · dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius]
      exact sub_lt_self rho (mul_pos hgap hpow0)
  have hseq : ∀ j, M (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius sigma rho lambda j) ≤
      theta*M (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius sigma rho lambda (j+1))+
        (C*(rho-sigma)^(-b)*(1-lambda)^(-b))*(lambda^(-b))^j := by
    intro j
    have hstrict : PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius sigma rho lambda j < PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius sigma rho lambda (j+1) := by
      apply lt_of_sub_pos
      rw [Wiener.LocalEnergy.Moser.Iteration.fillingRadius_gap]
      exact mul_pos (mul_pos hgap hlamgap) (pow_pos hlambda0 j)
    have h := hstep _ _ (hrad j).1 hstrict (hrad (j+1)).2
    rw [Wiener.LocalEnergy.Moser.Iteration.fillingRadius_gap, Real.mul_rpow (mul_nonneg hgap.le hlamgap.le)
      (pow_nonneg hlambda0.le j), Real.mul_rpow hgap.le hlamgap.le,
      ← Real.rpow_pow_comm hlambda0.le] at h
    convert h using 1
    ring
  have h := Wiener.LocalEnergy.Moser.Iteration.bounded_sequence_hole_filling htheta0 htheta1
    (Real.rpow_nonneg hlambda0.le _) hsmall
    (fun j => hbound _ (hrad j)) hseq
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.fillingRadius, pow_zero, mul_one, sub_sub_cancel] using h

end Wiener.LocalEnergy.Moser.Iteration
