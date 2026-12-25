/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Spatial
public import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace Wiener
end Wiener


/-! # Parabolic Sobolev interpolation for actual zero-trace slices -/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter

namespace Wiener

private theorem spatial_interpolation
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p q d : ℝ) (hp : 0 < p) (hqp : p < q) (hd : 0 < d)
    (f : α → E) (g : α → F) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ)
    (B : ℝ≥0∞)
    (hSob : eLpNorm f (ENNReal.ofReal q) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (p + d * (1 - p / q)) ∂μ) ≤
      B ^ p * (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) *
        (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) := by
  have hq : 0 < q := hp.trans hqp
  have hθ : 0 ≤ 1 - p / q := sub_nonneg.mpr ((div_le_one hq).2 hqp.le)
  have hpow : p / q + (1 - p / q) = 1 := by ring
  have hfN : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.enorm
  have hH := ENNReal.lintegral_mul_norm_pow_le
    (hfN.pow_const q) (hfN.pow_const d)
    (div_nonneg hp.le hq.le) hθ hpow
  have hsplit (x : α) : ‖f x‖ₑ ^ (p + d * (1 - p / q)) =
      (‖f x‖ₑ ^ q) ^ (p / q) * (‖f x‖ₑ ^ d) ^ (1 - p / q) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have hcancel : q * (p / q) = p := by field_simp
    rw [hcancel, ENNReal.rpow_add_of_nonneg p (d * (1 - p / q)) hp.le (mul_nonneg hd.le hθ)]
  have hnormq : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (p / q) =
      eLpNorm f (ENNReal.ofReal q) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hnormp : eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  calc
    (∫⁻ x, ‖f x‖ₑ ^ (p + d * (1 - p / q)) ∂μ) =
        ∫⁻ x, (‖f x‖ₑ ^ q) ^ (p / q) * (‖f x‖ₑ ^ d) ^ (1 - p / q) ∂μ := by
      apply lintegral_congr
      exact hsplit
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (p / q) *
        (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) := hH
    _ = eLpNorm f (ENNReal.ofReal q) μ ^ p *
        (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) := by rw [hnormq]
    _ ≤ (B * eLpNorm g (ENNReal.ofReal p) μ) ^ p *
        (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) := by
      exact mul_le_mul' (ENNReal.rpow_le_rpow hSob hp.le) le_rfl
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hnormp]; ring

/-- Parabolic interpolation from actual zero-trace slices. The value exponent
is `p+d*(1-p/q)`; no lower bound on `d` other than positivity is required.
The finite essential time moment is the literal energy norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.parabolic_sobolev
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDbounded : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (r q : ℝ≥0) (hr : 1 ≤ r)
    (hrp : (r : ℝ) ≤ p.val) (hrn : (r : ℝ) < (n : ℝ))
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹)
    (hqp : p.val < (q : ℝ)) (d : ℝ) (hd : 0 < d)
    (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n)
    (hslices : ∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f t =ᵐ[volume.restrict D] u.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)))
    (hM : essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν ≠ ⊤) :
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + d * (1 - p.val / (q : ℝ)))
      ∂volume.restrict D ∂ν) ≤
    (((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n) *
      (volume D) ^ (1 / (r : ℝ) - 1 / p.val)) ^ p.val *
    (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^
      (1 - p.val / (q : ℝ)) *
    (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) := by
  let B : ℝ≥0∞ :=
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n) *
      (volume D) ^ (1 / (r : ℝ) - 1 / p.val)
  let M := essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν
  have hθ : 0 ≤ 1 - p.val / (q : ℝ) :=
    sub_nonneg.mpr ((div_le_one (p.pos.trans hqp)).2 hqp.le)
  have hB : B ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
    apply (ENNReal.rpow_lt_top_of_nonneg _ hDbounded.measure_lt_top.ne).ne
    exact sub_nonneg.mpr (one_div_le_one_div_of_le
      (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)) hrp)
  have hcoef : B ^ p.val * M ^ (1 - p.val / (q : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg p.pos.le hB)
      (ENNReal.rpow_ne_top_of_nonneg hθ hM)
  have hpoint : ∀ᵐ t ∂ν,
      (∫⁻ x, ‖f t x‖ₑ ^ (p.val + d * (1 - p.val / (q : ℝ))) ∂volume.restrict D) ≤
      (B ^ p.val * M ^ (1 - p.val / (q : ℝ))) *
        (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) := by
    filter_upwards [hslices, ENNReal.ae_le_essSup
      (μ := ν) (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D)] with t ht hm
    obtain ⟨u, hfu, hgu⟩ := ht
    have hf : AEStronglyMeasurable (f t) (volume.restrict D) :=
      u.toW1pFunction.memLp.aestronglyMeasurable.congr hfu.symm
    have hg : AEStronglyMeasurable (g t) (volume.restrict D) := by
      have hm : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x))
          p.q (volume.restrict D) :=
        MemLp.of_eval_piLp (fun i => u.toW1pFunction.gradMemLp i)
      exact hm.aestronglyMeasurable.congr hgu.symm
    have hSob : eLpNorm (f t) (ENNReal.ofReal (q : ℝ)) (volume.restrict D) ≤
        B * eLpNorm (g t) (ENNReal.ofReal p.val) (volume.restrict D) := by
      rw [← ENNReal.coe_nnreal_eq, eLpNorm_congr_ae hfu, eLpNorm_congr_ae hgu]
      exact (PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev_physical (u := u) hDbounded p r q hr hrp hrn hq)
    exact (Wiener.spatial_interpolation (volume.restrict D) p.val (q : ℝ) d p.pos hqp hd
      (f t) (g t) hf hg B hSob).trans (by gcongr)
  exact (lintegral_mono_ae hpoint).trans_eq (lintegral_const_mul' _ _ hcoef)

end Wiener
