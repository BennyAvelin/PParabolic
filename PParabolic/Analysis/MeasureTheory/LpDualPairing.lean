/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PParabolic.Analysis.EnergyDiagonal
import PParabolic.Analysis.MeasureTheory.LpPowerLimits

/-! Dual pairing estimates for strong Lp convergence and terminal tails. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Analysis

/-- Strong space-time L² convergence preserves the integral pairing with a fixed L² function. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm_sub_zero {n : ℕ}
    (Q : Set (Space n × ℝ))
    (U : Space n × ℝ → ℝ) (A : ℕ → Space n × ℝ → ℝ)
    (hU2 : MemLp U 2 (volume.restrict Q))
    (hAmem : ∀ j, MemLp (A j) 2 (volume.restrict Q))
    {f : Space n × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict Q))
    (hAconv : Tendsto (fun j => eLpNorm (A j - f) 2
      (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, U z * A j z ∂volume.restrict Q) atTop
      (𝓝 (∫ z, U z * f z ∂volume.restrict Q)) := by
  have hUzero : Tendsto (fun _ : ℕ => eLpNorm (U - U) 2
      (volume.restrict Q)) atTop (𝓝 0) := by
    simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds
  exact PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    (fun _ : ℕ => hU2) hAmem hU2 hf hUzero hAconv

/-- A bounded terminal-window weight has an integral pairing controlled by both Lp tails. -/
theorem abs_integral_weighted_inner_le_tail
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : Exponent) (hp : 2 < p.val) (J : X →L[ℝ] H)
    (f g : ℝ → X) (hf : MemLp f p.q volume) (hg : MemLp g p.q volume)
    (w : ℝ → ℝ) (hw : Measurable w) (T : ℝ) (hT : 1 ≤ T)
    (hwBound : ∀ t ∈ Ioc T (2 * T), |w t| ≤ T⁻¹) :
    Integrable (fun t => w t * inner ℝ (J (f t)) (J (g t)))
        (volume.restrict (Ioc T (2 * T))) ∧
      |∫ t, w t * inner ℝ (J (f t)) (J (g t))
          ∂volume.restrict (Ioc T (2 * T))| ≤
        ‖J‖ ^ 2 *
          (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
          (eLpNorm g p.q (volume.restrict (Ioi T))).toReal *
          T ^ (-2 / p.val) := by
  let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
  have hwindow : μ univ = ENNReal.ofReal T := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    congr 1
    ring
  have hμfinite : μ univ < ∞ := by
    rw [hwindow]
    exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  have hq2 : (2 : ℝ≥0∞) ≤ p.q := by
    have hreal : (2 : ℝ) ≤ p.val := hp.le
    have hq : ENNReal.ofReal (2 : ℝ) ≤ p.q := by
      rw [PParabolic.Exponent.q]
      exact ENNReal.ofReal_le_ofReal hreal
    simpa using hq
  let _ : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hJf : MemLp (fun t => J (f t)) p.q μ :=
    J.comp_memLp' (hf.restrict (Ioc T (2 * T)))
  have hJg : MemLp (fun t => J (g t)) p.q μ :=
    J.comp_memLp' (hg.restrict (Ioc T (2 * T)))
  have hJf2 : MemLp (fun t => J (f t)) 2 μ := hJf.mono_exponent hq2
  have hJg2 : MemLp (fun t => J (g t)) 2 μ := hJg.mono_exponent hq2
  have hprod : Integrable (fun t => ‖J (f t)‖ * ‖J (g t)‖) μ :=
    hJf2.norm.integrable_mul hJg2.norm
  have hpair : Integrable (fun t => inner ℝ (J (f t)) (J (g t))) μ :=
    hprod.mono' (hJf2.aestronglyMeasurable.inner hJg2.aestronglyMeasurable)
      (ae_of_all μ fun t => norm_inner_le_norm _ _)
  have hwBoundAe : ∀ᵐ t ∂μ, ‖w t‖ ≤ T⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hwBound t ht
  have hweighted : Integrable (fun t => w t * inner ℝ (J (f t)) (J (g t))) μ :=
    hpair.bdd_mul hw.aestronglyMeasurable hwBoundAe
  have hupper : Integrable (fun t => T⁻¹ * (‖J (f t)‖ * ‖J (g t)‖)) μ := by
    simpa only [mul_comm] using hprod.const_mul (T⁻¹)
  have hpoint :
      (fun t => |w t * inner ℝ (J (f t)) (J (g t))|) ≤ᵐ[μ]
        fun t => T⁻¹ * (‖J (f t)‖ * ‖J (g t)‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [abs_mul]
    calc
      |w t| * |inner ℝ (J (f t)) (J (g t))| ≤
          T⁻¹ * |inner ℝ (J (f t)) (J (g t))| :=
        mul_le_mul_of_nonneg_right (hwBound t ht) (abs_nonneg _)
      _ ≤ T⁻¹ * (‖J (f t)‖ * ‖J (g t)‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  have hholderRaw := integral_mul_norm_le_Lp_mul_Lq
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
    (by simpa using hJf2) (by simpa using hJg2)
  have hholder :
      (∫ t, ‖J (f t)‖ * ‖J (g t)‖ ∂μ) ≤
        (eLpNorm (fun t => J (f t)) 2 μ).toReal *
          (eLpNorm (fun t => J (g t)) 2 μ).toReal := by
    have hnormf := hJf2.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    have hnormg := hJg2.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    rw [hnormf, hnormg,
      show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
      ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
      ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
    simpa only [one_div] using hholderRaw
  have hfirst := PParabolic.eLpNorm_two_comp_restrict_Ioc_le_tail hp J f hf T hT
  have hsecond := PParabolic.eLpNorm_two_comp_restrict_Ioc_le_tail hp J g hg T hT
  have hcoeff : T⁻¹ * T ^ (1 / 2 - 1 / p.val) * T ^ (1 / 2 - 1 / p.val) =
      T ^ (-2 / p.val) := by
    have hTpos : 0 < T := by linarith
    have hinv : T⁻¹ = T ^ (-1 : ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_neg (by linarith : 0 ≤ T) (1 : ℝ)).symm
    rw [hinv, ← Real.rpow_add hTpos (-1) (1 / 2 - 1 / p.val),
      ← Real.rpow_add hTpos (-1 + (1 / 2 - 1 / p.val)) (1 / 2 - 1 / p.val)]
    congr 1
    ring
  refine ⟨hweighted, ?_⟩
  calc
    |∫ t, w t * inner ℝ (J (f t)) (J (g t)) ∂μ| ≤
        ∫ t, |w t * inner ℝ (J (f t)) (J (g t))| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t, T⁻¹ * (‖J (f t)‖ * ‖J (g t)‖) ∂μ :=
      integral_mono_ae hweighted.norm hupper hpoint
    _ = T⁻¹ * ∫ t, ‖J (f t)‖ * ‖J (g t)‖ ∂μ := by rw [integral_const_mul]
    _ ≤ T⁻¹ * ((eLpNorm (fun t => J (f t)) 2 μ).toReal *
        (eLpNorm (fun t => J (g t)) 2 μ).toReal) :=
      mul_le_mul_of_nonneg_left hholder (by positivity)
    _ ≤ T⁻¹ * ((‖J‖ * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
          T ^ (1 / 2 - 1 / p.val)) *
        (‖J‖ * (eLpNorm g p.q (volume.restrict (Ioi T))).toReal *
          T ^ (1 / 2 - 1 / p.val))) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul hfirst hsecond (by positivity) (by positivity)
      · positivity
    _ = ‖J‖ ^ 2 * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
          (eLpNorm g p.q (volume.restrict (Ioi T))).toReal *
          (T⁻¹ * T ^ (1 / 2 - 1 / p.val) * T ^ (1 / 2 - 1 / p.val)) := by ring
    _ = ‖J‖ ^ 2 * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
          (eLpNorm g p.q (volume.restrict (Ioi T))).toReal * T ^ (-2 / p.val) := by
      rw [hcoeff]

end PParabolic.Analysis
