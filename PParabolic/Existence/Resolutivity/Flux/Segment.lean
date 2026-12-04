/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
open Set MeasureTheory Filter Wiener.Replacement
open scoped Topology
namespace Wiener.Resolutivity

/-- The source's second segment term, with both exceptional cases fixed to zero. -/
@[expose] def _root_.PParabolic.Existence.Internal.Resolutivity.fluxSegmentK {n : ℕ} (p : PParabolic.Exponent) (d z : PParabolic.HilbertVec n) : PParabolic.HilbertVec n :=
  if p.val = 2 ∨ z = 0 then 0 else
    (‖z‖ ^ (p.val - 4) * inner ℝ z d) • z

private theorem flux_deriv_decomp {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (d z : PParabolic.HilbertVec n) :
    fderiv ℝ (PParabolic.Equation.pFlux p) z d = ‖z‖ ^ (p.val - 2) • d +
      (p.val - 2) • PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d z := by
  rcases hp.eq_or_lt with he | he
  · have hp2 : p.val = 2 := he.symm
    have hf : PParabolic.Equation.pFlux (n := n) p = fun z => z := funext (PParabolic.Existence.Internal.Replacement.pFlux_eq_of_val_two p hp2)
    simp only [hf, fderiv_fun_id, ContinuousLinearMap.id_apply, hp2, sub_self,
      Real.rpow_zero, one_smul, zero_smul, add_zero]
  · by_cases hz : z = 0
    · subst z
      simp only [(PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p he).fderiv, zero_apply,
        norm_zero, Real.zero_rpow (sub_pos.mpr he).ne', zero_smul, PParabolic.Existence.Internal.Resolutivity.fluxSegmentK,
        or_true, ↓reduceIte, smul_zero, add_zero]
    · rw [PParabolic.Existence.Internal.Replacement.fderiv_pFlux_nonzero_source p z hz d]
      simp only [PParabolic.Existence.Internal.Resolutivity.fluxSegmentK, ne_of_gt he, hz, or_self, ↓reduceIte, smul_smul]
      congr 1
      congr 1
      ring

private theorem continuous_fluxSegmentK {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (d : PParabolic.HilbertVec n) : Continuous (PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d) := by
  rcases hp.eq_or_lt with he | he
  · have hp2 : p.val = 2 := he.symm
    have hid : PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d = fun _ => 0 := by
      funext z
      simp only [PParabolic.Existence.Internal.Resolutivity.fluxSegmentK, hp2, true_or, ↓reduceIte]
    rw [hid]
    exact continuous_const
  · have hcont : Continuous (fun z : PParabolic.HilbertVec n => fderiv ℝ (PParabolic.Equation.pFlux p) z d -
        ‖z‖ ^ (p.val - 2) • d) :=
      (((PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p he).continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
        ((continuous_norm.rpow_const (fun _ => Or.inr (sub_pos.mpr he).le)).smul continuous_const)
    have hid : PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d = fun z : PParabolic.HilbertVec n =>
        (p.val - 2)⁻¹ • (fderiv ℝ (PParabolic.Equation.pFlux p) z d - ‖z‖ ^ (p.val - 2) • d) := by
      funext z
      rw [flux_deriv_decomp p hp, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ (sub_pos.mpr he).ne', one_smul]
    rw [hid]
    exact (continuous_const : Continuous (fun _ : PParabolic.HilbertVec n => (p.val - 2)⁻¹)).smul hcont

private theorem fluxSegmentK_nonneg {n : ℕ} (p : PParabolic.Exponent) (d z : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d z) d := by
  by_cases h : p.val = 2 ∨ z = 0
  · simp only [PParabolic.Existence.Internal.Resolutivity.fluxSegmentK, h, ↓reduceIte, inner_zero_left, le_refl]
  · simp only [PParabolic.Existence.Internal.Resolutivity.fluxSegmentK, h, ↓reduceIte, inner_smul_left, starRingEnd_apply,
      star_trivial]
    have hsq := mul_nonneg (Real.rpow_nonneg (norm_nonneg z) (p.val - 4)) (sq_nonneg (inner ℝ z d))
    nlinarith only [hsq]

private theorem fluxSegmentK_norm_le {n : ℕ} (p : PParabolic.Exponent)
    (d z : PParabolic.HilbertVec n) : ‖PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d z‖ ≤ ‖d‖ * ‖z‖ ^ (p.val - 2) := by
  by_cases h : p.val = 2 ∨ z = 0
  · simp only [PParabolic.Existence.Internal.Resolutivity.fluxSegmentK, h, ↓reduceIte, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hz : z ≠ 0 := by tauto
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpow : ‖z‖ ^ (p.val - 4) * ‖z‖ * ‖z‖ = ‖z‖ ^ (p.val - 2) := by
      calc
        _ = ‖z‖ ^ (p.val - 4) * ‖z‖ ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
    simp only [PParabolic.Existence.Internal.Resolutivity.fluxSegmentK, h, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hn.le _)]
    calc
      _ ≤ (‖z‖ ^ (p.val - 4) * (‖z‖ * ‖d‖)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_real_inner_le_norm z d) (Real.rpow_nonneg hn.le _)) hn.le
      _ = ‖d‖ * (‖z‖ ^ (p.val - 4) * ‖z‖ * ‖z‖) := by ring
      _ = _ := by rw [hpow]

/-- For `p ≥ 2`, the segment integrands are continuous and satisfy the derivative, pairing, and norm estimates. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.pFlux_segment {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (y d : PParabolic.HilbertVec n) :
    let z := fun t : ℝ => y + t • d
    let K := fun t : ℝ => PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d (z t)
    Continuous (fun t => ‖z t‖ ^ (p.val - 2)) ∧ Continuous K ∧
    Continuous (fun t => inner ℝ (K t) d) ∧
    Continuous (fun t => ‖z t‖ ^ (p.val - 2) • d + (p.val - 2) • K t) ∧
    (∀ t, 0 ≤ inner ℝ (K t) d) ∧
    PParabolic.Equation.pFlux p (y + d) - PParabolic.Equation.pFlux p y =
      ∫ t : ℝ in 0..1, ‖z t‖ ^ (p.val - 2) • d + (p.val - 2) • K t ∧
    inner ℝ (PParabolic.Equation.pFlux p (y + d) - PParabolic.Equation.pFlux p y) d =
      ‖d‖ ^ 2 * (∫ t : ℝ in 0..1, ‖z t‖ ^ (p.val - 2)) +
        (p.val - 2) * (∫ t : ℝ in 0..1, inner ℝ (K t) d) ∧
    ‖PParabolic.Equation.pFlux p (y + d) - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * ‖d‖ * (∫ t : ℝ in 0..1, ‖z t‖ ^ (p.val - 2)) := by
  dsimp only
  let z : ℝ → PParabolic.HilbertVec n := fun t => y + t • d
  let K : ℝ → PParabolic.HilbertVec n := fun t => PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d (z t)
  let w : ℝ → ℝ := fun t => ‖z t‖ ^ (p.val - 2)
  let F : ℝ → PParabolic.HilbertVec n := fun t => w t • d + (p.val - 2) • K t
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hw : Continuous w := (hz.norm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp)))
  have hk : Continuous K := (Wiener.Resolutivity.continuous_fluxSegmentK p hp d).comp hz
  have hkd : Continuous (fun t => inner ℝ (K t) d) := hk.inner continuous_const
  have hF : Continuous F := (hw.smul continuous_const).add ((continuous_const : Continuous (fun _ : ℝ => p.val - 2)).smul hk)
  have hfd : ∀ t, fderiv ℝ (PParabolic.Equation.pFlux p) (z t) d = F t := fun t => Wiener.Resolutivity.flux_deriv_decomp p hp d (z t)
  have hdiff : Differentiable ℝ (PParabolic.Equation.pFlux (n := n) p) := by
    rcases hp.eq_or_lt with he | he
    · have hf : PParabolic.Equation.pFlux (n := n) p = fun x => x := funext (PParabolic.Existence.Internal.Replacement.pFlux_eq_of_val_two p he.symm)
      rw [hf]
      exact differentiable_id
    · exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p he).differentiable (by norm_num)
  have hder (t : ℝ) : HasDerivAt (fun t => PParabolic.Equation.pFlux p (z t)) (F t) t := by
    have hz' : HasDerivAt z d t := by
      simpa only [z, id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add y
    rw [← hfd t]
    exact (hdiff (z t)).hasFDerivAt.comp_hasDerivAt t hz'
  have hi : (∫ t : ℝ in 0..1, F t) = PParabolic.Equation.pFlux p (y+d) - PParabolic.Equation.pFlux p y := by
    simpa only [z, one_smul, zero_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hF.intervalIntegrable 0 1)
  have hinner : inner ℝ (PParabolic.Equation.pFlux p (y+d) - PParabolic.Equation.pFlux p y) d =
      ‖d‖ ^ 2 * (∫ t : ℝ in 0..1, w t) +
        (p.val - 2) * (∫ t : ℝ in 0..1, inner ℝ (K t) d) := by
    rw [← hi, real_inner_comm]
    change ((innerSL ℝ) d) (∫ t : ℝ in 0..1, F t) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm ((innerSL ℝ) d) (hF.intervalIntegrable 0 1)]
    have hfinner : (fun t => ((innerSL ℝ) d) (F t)) =
        fun t => ‖d‖ ^ 2 * w t + (p.val - 2) * inner ℝ (K t) d := by
      funext t
      simp only [F, innerSL_apply_apply, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm d (K t)]
      ring
    rw [hfinner, intervalIntegral.integral_add ((hw.const_mul (‖d‖ ^ 2)).intervalIntegrable 0 1)
      ((hkd.const_mul (p.val - 2)).intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hpoint (t : ℝ) : ‖F t‖ ≤ (p.val - 1) * ‖d‖ * w t := by
    have hr : 0 ≤ p.val - 2 := sub_nonneg.mpr hp
    calc
      _ ≤ ‖w t • d‖ + ‖(p.val - 2) • K t‖ := norm_add_le _ _
      _ = w t * ‖d‖ + (p.val - 2) * ‖K t‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), w]
      _ ≤ w t * ‖d‖ + (p.val - 2) * (‖d‖ * w t) :=
        by simpa only [K, w, add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left (Wiener.Resolutivity.fluxSegmentK_norm_le p d (z t)) hr) (w t * ‖d‖)
      _ = _ := by ring
  have hn : ‖PParabolic.Equation.pFlux p (y+d) - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * ‖d‖ * (∫ t : ℝ in 0..1, w t) := by
    rw [← hi, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono (by norm_num) (hF.norm.intervalIntegrable 0 1)
        ((continuous_const.mul hw).intervalIntegrable 0 1) hpoint)
  exact ⟨hw, hk, hkd, hF, fun t => Wiener.Resolutivity.fluxSegmentK_nonneg p d (z t), hi.symm, hinner, hn⟩

end Wiener.Resolutivity
