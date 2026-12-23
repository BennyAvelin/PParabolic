/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.FluxPairing

/-! Differentiability of the Euclidean p-flux for `p > 2`: its derivative at the origin and away from it, and
`C¹` regularity. -/

public section
noncomputable section
open Filter
open scoped Topology
namespace Wiener.Replacement

theorem _root_.PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val) :
    HasFDerivAt (PParabolic.Equation.pFlux (n := n) p) (0 : PParabolic.HilbertVec n →L[ℝ] PParabolic.HilbertVec n) 0 := by
  have hr : 0 < p.val-2 := sub_pos.mpr hp
  apply HasFDerivAt.of_isLittleO
  simp only [PParabolic.Equation.Internal.pFlux_zero, zero_apply, sub_zero]
  rw [← Asymptotics.isLittleO_norm_left, ← Asymptotics.isLittleO_norm_right]
  have hsmall : (fun x : PParabolic.HilbertVec n => ‖x‖^(p.val-2)) =o[𝓝 0] (fun _ => (1:ℝ)) := by
    apply (Asymptotics.isLittleO_const_iff one_ne_zero).mpr
    simpa only [norm_zero, Real.zero_rpow hr.ne'] using
      ((continuous_norm.rpow_const (fun _ => Or.inr hr.le)).tendsto (0 : PParabolic.HilbertVec n))
  have hprod := (Asymptotics.isBigO_refl (fun x : PParabolic.HilbertVec n => ‖x‖) (𝓝 0)).mul_isLittleO hsmall
  have heq : (fun x : PParabolic.HilbertVec n => ‖PParabolic.Equation.pFlux p x‖) = (fun x => ‖x‖*‖x‖^(p.val-2)) := by
    funext x
    rw [PParabolic.Equation.Internal.norm_pFlux, mul_comm, ← Real.rpow_add_one' (norm_nonneg x) (by linarith only [hr])]
    congr 1
    ring
  rw [← heq] at hprod
  simpa only [mul_one] using hprod


theorem _root_.PParabolic.Existence.Internal.Replacement.fderiv_pFlux_nonzero_source {n : ℕ} (p : PParabolic.Exponent)
    (ξ : PParabolic.HilbertVec n) (hξ : ξ ≠ 0) (h : PParabolic.HilbertVec n) :
    fderiv ℝ (PParabolic.Equation.pFlux p) ξ h = ‖ξ‖^(p.val-2) • h +
      ((p.val-2)*‖ξ‖^(p.val-4)*inner ℝ ξ h) • ξ := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hd := ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.rpow_const
    (p := (p.val-2)/2) (Or.inl (pow_ne_zero 2 hn.ne'))).smul (hasFDerivAt_id ξ)
  have heq : (fun x : PParabolic.HilbertVec n => (‖x‖^2 : ℝ)^((p.val-2)/2) • x) = PParabolic.Equation.pFlux p := by
    funext x
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 2
    ring
  change HasFDerivAt (fun x : PParabolic.HilbertVec n => (‖x‖^2 : ℝ)^((p.val-2)/2) • x) _ ξ at hd
  rw [heq] at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  have hpow : (‖ξ‖^2 : ℝ)^((p.val-2)/2) = ‖ξ‖^(p.val-2) := by
    rw [← Real.rpow_natCast_mul hn.le]
    congr 1
    ring
  have hpow' : (‖ξ‖^2 : ℝ)^((p.val-2)/2-1) = ‖ξ‖^(p.val-4) := by
    rw [← Real.rpow_natCast_mul hn.le]
    congr 1
    ring
  rw [hpow, hpow']
  congr 1
  congr 1
  ring

private theorem norm_fderiv_pFlux_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (ξ : PParabolic.HilbertVec n) :
    ‖fderiv ℝ (PParabolic.Equation.pFlux p) ξ‖ ≤ (p.val-1)*‖ξ‖^(p.val-2) := by
  by_cases hξ : ξ = 0
  · rw [hξ, (PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p hp).fderiv, norm_zero,
      norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sub_pos.mpr p.one_lt).le (Real.rpow_nonneg (norm_nonneg ξ) _))
  intro h
  rw [PParabolic.Existence.Internal.Replacement.fderiv_pFlux_nonzero_source p ξ hξ h]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hr : 0 ≤ p.val-2 := (sub_pos.mpr hp).le
  have hpw : ‖ξ‖^(p.val-4)*‖ξ‖*‖ξ‖ = ‖ξ‖^(p.val-2) := by
    calc
      _ = ‖ξ‖^(p.val-4)*‖ξ‖^(2:ℝ) := by rw [Real.rpow_two]; ring
      _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
  calc
    _ ≤ ‖‖ξ‖^(p.val-2) • h‖ + ‖((p.val-2)*‖ξ‖^(p.val-4)*inner ℝ ξ h) • ξ‖ := norm_add_le _ _
    _ = ‖ξ‖^(p.val-2)*‖h‖ + ((p.val-2)*‖ξ‖^(p.val-4)*|inner ℝ ξ h|)*‖ξ‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hr, abs_of_nonneg (Real.rpow_nonneg hn.le _)]
    _ ≤ ‖ξ‖^(p.val-2)*‖h‖ + ((p.val-2)*‖ξ‖^(p.val-4)*(‖ξ‖*‖h‖))*‖ξ‖ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ h) (mul_nonneg hr (Real.rpow_nonneg hn.le (p.val-4)))) hn.le)
    _ = (‖ξ‖^(p.val-2)+(p.val-2)*(‖ξ‖^(p.val-4)*‖ξ‖*‖ξ‖))*‖h‖ := by ring
    _ = _ := by rw [hpw]; ring

theorem _root_.PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ContDiff ℝ 1 (PParabolic.Equation.pFlux (n := n) p) := by
  have hoff (ξ : PParabolic.HilbertVec n) (hξ : ξ ≠ 0) : ContDiffAt ℝ 2 (PParabolic.Equation.pFlux p) ξ := by
    exact ((contDiffAt_id.norm ℝ hξ).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hξ)).smul contDiffAt_id
  apply contDiff_one_iff_fderiv.mpr
  constructor
  · intro ξ
    by_cases hξ : ξ = 0
    · simpa only [hξ] using (PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p hp).differentiableAt
    · exact (hoff ξ hξ).differentiableAt (by norm_num)
  · apply continuous_iff_continuousAt.mpr
    intro ξ
    by_cases hξ : ξ = 0
    · subst ξ
      change Tendsto (fderiv ℝ (PParabolic.Equation.pFlux p)) (𝓝 0) (𝓝 (fderiv ℝ (PParabolic.Equation.pFlux p) 0))
      rw [(PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p hp).fderiv]
      apply squeeze_zero_norm' (Eventually.of_forall (Wiener.Replacement.norm_fderiv_pFlux_source p hp))
      simpa only [norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero] using
        (((continuous_norm.rpow_const (fun _ => Or.inr (sub_pos.mpr hp).le)).const_mul (p.val-1)).tendsto
          (0 : PParabolic.HilbertVec n))
    · exact (hoff ξ hξ).continuousAt_fderiv (by norm_num)

end Wiener.Replacement
