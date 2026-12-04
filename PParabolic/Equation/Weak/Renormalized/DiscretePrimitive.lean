/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.Translations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! The discrete convex primitive inequality and passage onto a compact C1
cutoff. Arbitrary primitive constants are retained. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.convex_primitive_difference_le {J N : ℝ → ℝ}
    (hJ : ∀ x, HasDerivAt J (N x) x) (hc : ConvexOn ℝ univ J) (x y : ℝ) :
    J y - J x ≤ (y-x)*N y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hs := hc.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) hxy (hJ y)
    rw [slope_def_field] at hs
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mp hs |>.trans_eq (mul_comm _ _)
  · simp only [sub_self, zero_mul, le_refl]
  · have hs := hc.le_slope_of_hasDerivAt (mem_univ y) (mem_univ x) hyx (hJ y)
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr hyx)).mp hs
    nlinarith only [hm]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasDerivAt_time_section_C1 {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (x : PParabolic.Space n) (t : ℝ) :
    HasDerivAt (fun s => q (x,s)) (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t)) t := by
  exact ((hq.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.compact_C1_lipschitz {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    ∃ C : ℝ≥0, LipschitzWith C q := by
  obtain ⟨C, hC⟩ := (hq.continuous_fderiv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    (hcq.fderiv (𝕜 := ℝ)).norm
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ q 0)).trans (hC (mem_range_self 0))
  refine ⟨⟨C,hC0⟩, lipschitzWith_of_nnnorm_fderiv_le
    (hq.differentiable (by norm_num)) (fun y => ?_)⟩
  exact_mod_cast hC (mem_range_self y)

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient {n : ℕ} (h : ℝ) (q : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ := h⁻¹*(q (y.1,y.2-h)-q y)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.norm_backwardCutoffQuotient_le {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hL : LipschitzWith C q) {h : ℝ} (hh : 0 < h)
    (y : PParabolic.Space n × ℝ) : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient h q y‖ ≤ C := by
  have hb := hL.dist_le_mul (y.1,y.2-h) y
  have hd : dist (y.1,y.2-h) y = h := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left,
      abs_neg, abs_of_pos hh, max_eq_right hh.le]
  rw [Real.dist_eq, hd] at hb
  change ‖h⁻¹*(q (y.1,y.2-h)-q y)‖ ≤ C
  rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  calc
    _ ≤ h⁻¹*((C : ℝ)*h) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
    _ = C := by rw [mul_left_comm, inv_mul_cancel₀ hh.ne', mul_one]

private theorem tendsto_backwardCutoffQuotient {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) {s : ℕ → ℝ} (hs : ∀ k, 0 < s k)
    (hst : Tendsto s atTop (𝓝 0)) (y : PParabolic.Space n × ℝ) :
    Tendsto (fun k => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient (s k) q y) atTop
      (𝓝 (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y)) := by
  have hneg : Tendsto (fun k => -s k) atTop (𝓝[<] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using hst.neg,
      Eventually.of_forall (fun k => neg_neg_of_pos (hs k))⟩
  have ht := ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasDerivAt_time_section_C1 hq y.1 y.2).tendsto_slope_zero_left.comp hneg).neg
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient, smul_eq_mul, inv_neg, neg_mul, neg_neg,
    sub_eq_add_neg, Function.comp_def, Prod.mk.eta] using ht

/-- Move the discrete derivative onto the cutoff by literal Lebesgue
translation, before passing to the cutoff's actual time derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_discrete_primitive_pairing {n : ℕ} {w q : PParabolic.Space n × ℝ → ℝ}
    (hw : Integrable w volume) (hq : Continuous q) (hcq : HasCompactSupport q)
    (h : ℝ) :
    (∫ y, (h⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h w y-w y))*q y) =
      ∫ y, w y * PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient h q y := by
  have hqtop : MemLp q ∞ volume := hq.memLp_of_hasCompactSupport hcq
  have hqshift : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h) q) ∞ volume :=
    hqtop.comp_measurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving volume (-h))
  have hshift := (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving volume h).integrable_comp_of_integrable hw
  have hwshift : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h w) volume := hshift
  have h₁ : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h w y*q y) volume := by
    have hi := hwshift.smul_of_top_right hqtop
    change Integrable (fun y => q y*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h w y) volume at hi
    simpa only [mul_comm] using hi
  have h₂ : Integrable (fun y => w y*q y) volume := by
    have hi := hw.smul_of_top_right hqtop
    change Integrable (fun y => q y*w y) volume at hi
    simpa only [mul_comm] using hi
  have h₃ : Integrable (fun y => w y*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h) q y) volume := by
    have hi := hw.smul_of_top_right hqshift
    change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h) q y*w y) volume at hi
    simpa only [mul_comm] using hi
  have heq : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h w y*q y) = ∫ y, w y*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h) q y := by
    have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving
      (volume : Measure (PParabolic.Space n)) h
    have hemb := (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (PParabolic.Space n))
      (MeasurableEquiv.addRight h)).measurableEmbedding
    have hi := hp.integral_comp hemb (fun y => w y*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h) q y)
    simpa only [Function.comp_def, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate, add_neg_cancel_right, Prod.mk.eta,
      ← Measure.volume_eq_prod] using hi
  calc
    _ = h⁻¹*((∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h w y*q y)-(∫ y, w y*q y)) := by
      rw [← integral_sub h₁ h₂, ← integral_const_mul]
      congr 1
      funext y
      ring
    _ = h⁻¹*((∫ y, w y*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h) q y)-(∫ y, w y*q y)) := by rw [heq]
    _ = _ := by
      rw [← integral_sub h₃ h₂, ← integral_const_mul]
      congr 1
      funext y
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate, sub_eq_add_neg]
      ring

private theorem tendsto_integral_discrete_primitive {n : ℕ} {w q : PParabolic.Space n × ℝ → ℝ}
    (hw : Integrable w volume) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, ((s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) w y-w y))*q y)
      atTop (𝓝 (-(∫ y, w y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y))) := by
  obtain ⟨C,hC⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.compact_C1_lipschitz hq hcq
  have hc (k : ℕ) : Continuous (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient (s k) q) := by
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient
    fun_prop
  have ht := tendsto_integral_of_dominated_convergence (fun y => (C : ℝ)*‖w y‖)
    (fun k => hw.1.mul (hc k).aestronglyMeasurable)
    (hw.norm.const_mul (C : ℝ)) (fun k => Eventually.of_forall fun y => by
      change ‖w y*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient (s k) q y‖ ≤ (C : ℝ)*‖w y‖
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.norm_backwardCutoffQuotient_le hC (hs k) y)
        (norm_nonneg (w y))).trans_eq (mul_comm _ _))
    (f := fun y => w y * (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y))
    (Eventually.of_forall fun y => tendsto_const_nhds.mul
      (tendsto_backwardCutoffQuotient hq hs hst y))
  simpa only [Pi.mul_apply, mul_neg, integral_neg,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_discrete_primitive_pairing hw hq.continuous hcq]
    using ht

/-- Restoring J(0) costs exactly the integral of a compact time derivative,
which is zero on the actual product Lebesgue measure. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) = 0 := by
  have hti : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) volume :=
    ((hq.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcq.fderiv_apply ℝ (0,1))
  rw [Measure.volume_eq_prod, integral_prod _ hti]
  have hzero (x : PParabolic.Space n) : (∫ t, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t)) = 0 := by
    have hqt : ContDiff ℝ 1 (fun t => q (x,t)) :=
      hq.comp (contDiff_const.prodMk contDiff_id)
    have hcqt : HasCompactSupport (fun t => q (x,t)) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hcq x
    have heq (t : ℝ) : deriv (fun r => q (x,r)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasDerivAt_time_section_C1 hq x t).deriv
    have hderi : Integrable (fun t => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t)) volume := by
      have hi : Integrable (deriv (fun t => q (x,t))) volume :=
        (hqt.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hcqt.deriv
      change Integrable (fun t => deriv (fun r => q (x,r)) t) volume at hi
      simpa only [heq] using hi
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasDerivAt_time_section_C1 hq x) hderi
      (hqt.continuous.integrable_of_hasCompactSupport hcqt)
  simp only [hzero, integral_zero]

end Wiener.LocalEnergy.Weak.Renormalized
