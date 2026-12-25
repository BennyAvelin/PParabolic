/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundEnergyGN
import PParabolic.Analysis.L1LqCompactness
namespace Wiener
end Wiener


public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_zeroTrace_nash_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp u.toFun 1 (volume.restrict D) →
        MemLp u.toFun 2 (volume.restrict D) ∧
        eLpNorm u.toFun 2 (volume.restrict D) ≤
          (C : ℝ≥0∞) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) ^
            ((n : ℝ) * p.val / (2 * ((n : ℝ) * p.val + p.val - (n : ℝ)))) *
          eLpNorm u.toFun 1 (volume.restrict D) ^
            (1 - (n : ℝ) * p.val / (2 * ((n : ℝ) * p.val + p.val - (n : ℝ)))) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let q : ℝ := p.val + p.val / (n : ℝ)
  have hq : 2 < q := by
    have hpdiv : 0 < p.val / (n : ℝ) := div_pos p.pos hn0
    dsimp [q]
    linarith only [hp, hpdiv]
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have Hmoment : ∃ C₀ : ℝ≥0, 0 < C₀ ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp u.toFun 1 (volume.restrict D) →
        (∫⁻ x, ‖u.toFun x‖ₑ ^ q ∂volume.restrict D) ≤
          (C₀ : ℝ≥0∞) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D) *
          (∫⁻ x, ‖u.toFun x‖ₑ ^ (1 : ℝ) ∂volume.restrict D) ^ (p.val / (n : ℝ)) := by
    by_cases hpn : p.val < (n : ℝ)
    · obtain ⟨C₀, hC₀, H⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_subcritical_spatial_moment_constant hn p hpn
      refine ⟨C₀, hC₀, ?_⟩
      intro D hD u hu
      simpa only [q, mul_one] using (H D hD 1 (by norm_num) u (by simpa only [ENNReal.ofReal_one] using hu)).2
    · obtain ⟨C₀, hC₀, H⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_gn_constant hn p (le_of_not_gt hpn)
      refine ⟨C₀, hC₀, ?_⟩
      intro D hD u hu
      simpa only [q, mul_one] using (H 1 le_rfl p.one_lt.le D hD u (by simpa only [ENNReal.ofReal_one] using hu)).2
  obtain ⟨C₀, _hC₀, H⟩ := Hmoment
  let β := PParabolic.Analysis.l1LqInterpolationExponent q
  let t : ℝ := (1 - β) / q
  let θ : ℝ := (n : ℝ) * p.val / (2 * ((n : ℝ) * p.val + p.val - (n : ℝ)))
  have hβ0 : 0 ≤ β := (PParabolic.Analysis.l1LqInterpolationExponent_pos hq).le
  have hβ1 : 0 ≤ 1 - β := (sub_pos.mpr (PParabolic.Analysis.Internal.l1LqInterpolationExponent_lt_one hq)).le
  have ht : 0 ≤ t := div_nonneg hβ1 hq0.le
  have hq1 : q - 1 ≠ 0 := (sub_pos.mpr (lt_trans (by norm_num) hq)).ne'
  have htval : t = 1 / (2 * (q - 1)) := by
    dsimp [t, β, PParabolic.Analysis.l1LqInterpolationExponent]
    field_simp [hq0.ne', hq1]
    ring
  have hden : 0 < (n : ℝ) * p.val + p.val - (n : ℝ) := by
    have := mul_pos hn0 (sub_pos.mpr (show 1 < p.val from p.one_lt))
    nlinarith only [this, p.pos]
  have hθeq : p.val * t = θ := by
    rw [htval]
    dsimp [q, θ]
    field_simp [hn0.ne', hden.ne']
  have hUeq : β + (p.val / (n : ℝ)) * t = 1 - θ := by
    rw [← hθeq]
    have hqt : q * t = 1 - β := by dsimp [t]; field_simp
    dsimp [q] at hqt
    nlinarith only [hqt]
  have hθ0 : 0 ≤ θ := by rw [← hθeq]; exact mul_nonneg p.pos.le ht
  have hθ1 : 0 ≤ 1 - θ := by
    rw [← hUeq]
    exact add_nonneg hβ0 (mul_nonneg (div_nonneg p.pos.le hn0.le) ht)
  let C : ℝ≥0 := C₀ ^ t + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D hD u hu
  let μ := volume.restrict D
  let G : ℝ≥0∞ := eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ
  let U : ℝ≥0∞ := eLpNorm u.toFun 1 μ
  have hGmem : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ :=
    MemLp.of_eval_piLp u.gradMemLp
  have hGpow : G ^ p.val = ∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂μ := by
    change eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) (ENNReal.ofReal p.val) μ ^ p.val = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr p.pos).ne'
      ENNReal.ofReal_ne_top hGmem.aestronglyMeasurable, ENNReal.toReal_ofReal p.pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel p.pos.ne', ENNReal.rpow_one]
  have hqpow : eLpNorm u.toFun (ENNReal.ofReal q) μ ^ q =
      ∫⁻ x, ‖u.toFun x‖ₑ ^ q ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top u.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hm : eLpNorm u.toFun (ENNReal.ofReal q) μ ^ q ≤
      (C₀ : ℝ≥0∞) * G ^ p.val * U ^ (p.val / (n : ℝ)) := by
    rw [hqpow, hGpow]
    change _ ≤ (C₀ : ℝ≥0∞) * _ *
      (eLpNorm u.toFun 1 (volume.restrict D)) ^ (p.val / (n : ℝ))
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
    simpa only [ENNReal.rpow_one] using H D hD u hu
  have hroot : eLpNorm u.toFun (ENNReal.ofReal q) μ ≤
      ((C₀ : ℝ≥0∞) * G ^ p.val * U ^ (p.val / (n : ℝ))) ^ (1 / q) := by
    have h := ENNReal.rpow_le_rpow hm (one_div_nonneg.mpr hq0.le)
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] using h
  have hcoef : (C₀ : ℝ≥0∞) ^ t ≤ (C : ℝ≥0∞) := by
    rw [← ENNReal.coe_rpow_of_nonneg C₀ ht]
    exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)
  have hbound : eLpNorm u.toFun 2 μ ≤ (C : ℝ≥0∞) * G ^ θ * U ^ (1 - θ) := by
    calc
      _ ≤ U ^ β * eLpNorm u.toFun (ENNReal.ofReal q) μ ^ (1 - β) :=
        PParabolic.Analysis.Internal.eLpNorm_two_le_one_rpow_mul_q_rpow u.memLp.aestronglyMeasurable hq
      _ ≤ U ^ β * (((C₀ : ℝ≥0∞) * G ^ p.val * U ^ (p.val / (n : ℝ))) ^ (1 / q)) ^ (1 - β) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hroot hβ1)
      _ = U ^ β * ((C₀ : ℝ≥0∞) * G ^ p.val * U ^ (p.val / (n : ℝ))) ^ t := by
        rw [← ENNReal.rpow_mul]
        congr 2
        dsimp [t]
        ring
      _ = (C₀ : ℝ≥0∞) ^ t * G ^ (p.val * t) *
          (U ^ β * U ^ ((p.val / (n : ℝ)) * t)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ht, ENNReal.mul_rpow_of_nonneg _ _ ht,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        ac_rfl
      _ = (C₀ : ℝ≥0∞) ^ t * G ^ θ * U ^ (1 - θ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hβ0 (mul_nonneg (div_nonneg p.pos.le hn0.le) ht), hθeq, hUeq]
      _ ≤ _ := mul_le_mul' (mul_le_mul' hcoef le_rfl) le_rfl
  have hG : G ≠ ⊤ := hGmem.eLpNorm_ne_top
  have hfinite : (C : ℝ≥0∞) * G ^ θ * U ^ (1 - θ) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hθ0 hG))
      (ENNReal.rpow_lt_top_of_nonneg hθ1 hu.eLpNorm_ne_top)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hbound.trans_lt hfinite), hbound⟩

end Wiener
