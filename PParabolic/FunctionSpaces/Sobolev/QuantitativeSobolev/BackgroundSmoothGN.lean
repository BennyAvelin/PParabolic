/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.NormPow
namespace Wiener
end Wiener


public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Wiener

private theorem three_weight_holder
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) :
    (∫⁻ x, f x ^ a * g x ^ b * h x ^ c ∂μ) ≤
      (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b *
        (∫⁻ x, h x ∂μ) ^ c := by
  let F : Fin 3 → X → ℝ≥0∞ := ![f, g, h]
  let w : Fin 3 → ℝ := ![a, b, c]
  have hm (i : Fin 3) (_hi : i ∈ Finset.univ) : AEMeasurable (F i) μ := by
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  have hw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simpa [w, Fin.sum_univ_succ, add_assoc] using habc
  have hpos (i : Fin 3) (_hi : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have H := ENNReal.lintegral_prod_norm_pow_le Finset.univ hm hw hpos
  simpa [F, w, Fin.prod_univ_succ, mul_assoc] using H

/-- The compact smooth Gagliardo--Nirenberg inequality, with a constant uniform
in the lower moment exponent on the full source interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_smooth_compact_highExponent_gn_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpn : (n : ℝ) ≤ p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (d : ℝ), 1 ≤ d → d ≤ p.val →
      ∀ z : PParabolic.Space n → ℝ, ContDiff ℝ 1 z → HasCompactSupport z →
        (∫⁻ x, ‖z x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂volume) ≤
          (C : ℝ≥0∞) *
          (∫⁻ x, ‖fderiv ℝ z x‖ₑ ^ p.val ∂volume) *
          (∫⁻ x, ‖z x‖ₑ ^ d ∂volume) ^ (p.val / (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hnR
  have hpn0 : 0 < p.val := p.pos
  let q : ℝ≥0 := NNReal.conjExponent n
  have hq : NNReal.HolderConjugate (n : ℝ≥0) q :=
    .conjExponent (by exact_mod_cast (show 1 < n by omega))
  have hqSpace : NNReal.HolderConjugate (Module.finrank ℝ (PParabolic.Space n)) q := by
    simpa only [PParabolic.Space, Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hq
  have hqinv : 1 / (q : ℝ) = 1 - 1 / (n : ℝ) := by
    simpa only [one_div, NNReal.coe_natCast] using hq.coe.one_sub_inv.symm
  let K : ℝ≥0 := eLpNormLESNormFDerivOneConst (volume : Measure (PParabolic.Space n)) q
  let A : ℝ := ((n : ℝ) - 1) * (p.val + p.val * p.val / (n : ℝ)) / (n : ℝ)
  have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith only [hnR]
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  let amax : ℝ≥0 := ⟨A, hA0⟩
  let C : ℝ≥0 := (K * amax) ^ p.val + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro d hd hdp z hz hzc
  let s : ℝ := p.val + p.val * d / (n : ℝ)
  let α : ℝ := ((n : ℝ) - 1) * s / (n : ℝ)
  let β : ℝ := 1 - 1 / (n : ℝ) - 1 / p.val
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hα1 : 1 < α := by
    have hfrac : 1 ≤ ((n : ℝ) - 1) := by linarith only [hnR]
    have hmul : (n : ℝ) ≤ ((n : ℝ) - 1) * p.val := by
      calc
        (n : ℝ) ≤ ((n : ℝ) - 1) * (n : ℝ) := by nlinarith only [hnR]
        _ ≤ ((n : ℝ) - 1) * p.val := mul_le_mul_of_nonneg_left hpn (by positivity)
    dsimp [α, s]
    apply (lt_div_iff₀ hn0).2
    have hprod : 0 < ((n : ℝ) - 1) * (p.val * d / (n : ℝ)) := by positivity
    nlinarith only [hmul, hprod]
  have hαA : α ≤ A := by
    dsimp [α, A, s]
    gcongr
  have hβ : 0 ≤ β := by
    have h1 : 1 / p.val ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 hpn
    have h2 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
    dsimp [β]
    linarith only [h1, h2]
  have hsplit : α - 1 = s * β + d * (1 / (n : ℝ)) := by
    dsimp [α, β, s]
    field_simp [hn0.ne', p.pos.ne']
    ring
  have hweights : 1 / p.val + β + 1 / (n : ℝ) = 1 := by dsimp [β]; ring
  let I : ℝ≥0∞ := ∫⁻ x, ‖z x‖ₑ ^ s ∂volume
  let E : ℝ≥0∞ := ∫⁻ x, ‖fderiv ℝ z x‖ₑ ^ p.val ∂volume
  let M : ℝ≥0∞ := ∫⁻ x, ‖z x‖ₑ ^ d ∂volume
  have hI : I ≠ ⊤ := by
    have hm := hz.continuous.memLp_of_hasCompactSupport (μ := volume)
      (p := ENNReal.ofReal s) hzc
    have H := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr hs0)) ENNReal.ofReal_ne_top hm.eLpNorm_lt_top
    simpa only [I, ENNReal.toReal_ofReal hs0.le] using H.ne
  by_cases hIz : I = 0
  · change I ≤ _
    rw [hIz]
    exact zero_le
  let a : ℝ≥0 := ⟨α, (zero_lt_one.trans hα1).le⟩
  let v : PParabolic.Space n → ℝ := fun x => ‖z x‖ ^ α
  have hv : ContDiff ℝ 1 v := hz.norm_rpow hα1
  have hvc : HasCompactSupport v := hzc.norm.rpow_const (zero_lt_one.trans hα1).ne'
  have hαq : α * (q : ℝ) = s := by
    have := hqinv
    dsimp [α]
    field_simp [hn0.ne', hq.coe.symm.pos.ne'] at this ⊢
    nlinarith only [this]
  have hSob : I ^ (1 / (q : ℝ)) ≤ (K : ℝ≥0∞) *
      (a : ℝ≥0∞) * E ^ (1 / p.val) * I ^ β * M ^ (1 / (n : ℝ)) := by
    calc
      I ^ (1 / (q : ℝ)) = eLpNorm v q volume := by
        rw [eLpNorm_nnreal_eq_lintegral hq.symm.pos.ne' hv.continuous.aestronglyMeasurable]
        congr 2
        apply lintegral_congr
        intro x
        simp only [v, Real.enorm_rpow_of_nonneg (norm_nonneg _) (zero_lt_one.trans hα1).le,
          ← ENNReal.rpow_mul, hαq, enorm_norm]
      _ ≤ (K : ℝ≥0∞) * eLpNorm (fderiv ℝ v) 1 volume :=
        eLpNorm_le_eLpNorm_fderiv_one volume hv hvc hqSpace
      _ = (K : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ v x‖ₑ ∂volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hv.continuous_fderiv (by norm_num)).aestronglyMeasurable]
      _ ≤ (K : ℝ≥0∞) * (a : ℝ≥0∞) *
          ∫⁻ x, ‖z x‖ₑ ^ (α - 1) * ‖fderiv ℝ z x‖ₑ ∂volume := by
        rw [mul_assoc]
        apply mul_le_mul' le_rfl
        calc
          _ ≤ ∫⁻ x, (a : ℝ≥0∞) *
              (‖z x‖ₑ ^ (α - 1) * ‖fderiv ℝ z x‖ₑ) ∂volume := by
            apply lintegral_mono
            intro x
            simpa only [v, a, mul_assoc] using!
              (eNorm_fderiv_norm_rpow_le (hz.differentiable one_ne_zero)
                (show (1 : ℝ≥0) < a from hα1) (x := x))
          _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ (K : ℝ≥0∞) * (a : ℝ≥0∞) *
          (E ^ (1 / p.val) * I ^ β * M ^ (1 / (n : ℝ))) := by
        apply mul_le_mul' le_rfl
        have hh := Wiener.three_weight_holder (μ := (volume : Measure (PParabolic.Space n)))
          (((hz.continuous_fderiv (by norm_num)).aemeasurable.enorm).pow_const p.val)
          ((hz.continuous.aemeasurable.enorm).pow_const s)
          ((hz.continuous.aemeasurable.enorm).pow_const d)
          (one_div_nonneg.mpr p.pos.le) hβ (one_div_nonneg.mpr hn0.le) hweights
        have hpoint (x : PParabolic.Space n) :
            (‖fderiv ℝ z x‖ₑ ^ p.val) ^ (1 / p.val) *
              (‖z x‖ₑ ^ s) ^ β * (‖z x‖ₑ ^ d) ^ (1 / (n : ℝ)) =
              ‖z x‖ₑ ^ (α - 1) * ‖fderiv ℝ z x‖ₑ := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            mul_one_div_cancel p.pos.ne', ENNReal.rpow_one]
          rw [mul_assoc, mul_comm (‖fderiv ℝ z x‖ₑ),
            ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hs0.le hβ)
              (mul_nonneg hd0.le (one_div_nonneg.mpr hn0.le))]
          congr 2
          exact hsplit.symm
        simpa only [hpoint] using hh
      _ = _ := by ring
  have hIβ0 : I ^ β ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hIz) hI).ne'
  have hIβtop : I ^ β ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hβ hI
  have hcancel : I ^ (1 / p.val) ≤
      (K : ℝ≥0∞) * (a : ℝ≥0∞) * E ^ (1 / p.val) * M ^ (1 / (n : ℝ)) := by
    have he : 1 / p.val = 1 / (q : ℝ) - β := by rw [hqinv]; dsimp [β]; ring
    conv_lhs => rw [he, ENNReal.rpow_sub _ _ hIz hI]
    rw [ENNReal.div_le_iff hIβ0 hIβtop]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hSob
  have hraise := ENNReal.rpow_le_rpow hcancel p.pos.le
  have hfinal : I ≤ ((K : ℝ≥0∞) * (a : ℝ≥0∞)) ^ p.val * E * M ^ (p.val / (n : ℝ)) := by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel p.pos.ne', ENNReal.rpow_one, mul_assoc, one_div_mul_eq_div] using hraise
  have hcoef : ((K : ℝ≥0∞) * (a : ℝ≥0∞)) ^ p.val ≤ (C : ℝ≥0∞) := by
    calc
      _ ≤ ((K : ℝ≥0∞) * (amax : ℝ≥0∞)) ^ p.val := by
        apply ENNReal.rpow_le_rpow _ p.pos.le
        exact mul_le_mul' le_rfl (ENNReal.coe_le_coe.mpr hαA)
      _ ≤ (C : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul, ← ENNReal.coe_rpow_of_nonneg _ p.pos.le]
        exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)
  exact hfinal.trans (mul_le_mul' (mul_le_mul' hcoef le_rfl) le_rfl)

end Wiener
