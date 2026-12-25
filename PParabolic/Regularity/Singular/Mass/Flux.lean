/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerDual
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Holder flux control with the exact source energy and volume exponents. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular

/-- The cutoff-flux Holder step on any finite measure space. For the annular
application the measure is the actual annulus/time slice, and K is the
physical gradient bound. No PDE estimate is an assumption of this calculus lemma. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_flux_holder
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {n : ℕ} (p : PParabolic.Exponent) {F G : α → PParabolic.HilbertVec n}
    (hF : MemLp F p.q μ) (hG : AEStronglyMeasurable G μ)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ x ∂μ, ‖G x‖ ≤ K) :
    |∫ x, inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x) ∂μ| ≤
      K * (∫ x, ‖F x‖ ^ p.val ∂μ) ^ ((p.val-1)/p.val) *
        μ.real univ ^ (1/p.val) := by
  have hGmem : MemLp G p.q μ := MemLp.of_bound hG K hb
  let f := hF.toLp F
  let g := hGmem.toLp G
  have heq : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x) ∂μ) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (f x)) (g x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp,hGmem.coeFn_toLp] with x hfx hgx
    rw [hfx,hgx]
  have hq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hI : 0 ≤ ∫ x, ‖F x‖ ^ p.val ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hfnorm : ‖f‖ ^ (p.val-1) =
      (∫ x, ‖F x‖ ^ p.val ∂μ) ^ ((p.val-1)/p.val) := by
    dsimp only [f]
    rw [Lp.norm_toLp,hF.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top,
      PParabolic.Exponent.q_toReal,ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
      ← Real.rpow_mul hI]
    congr 1
    rw [div_eq_mul_inv,mul_comm]
  have hgnorm : ‖g‖ ≤ μ.real univ ^ (1/p.val) * K := by
    have hm := eLpNorm_le_of_ae_bound (p := p.q) hG hb
    have ht : μ univ ^ p.q.toReal⁻¹ * ENNReal.ofReal K ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
        (inv_nonneg.mpr (by rw [PParabolic.Exponent.q_toReal]; exact p.pos.le)) (measure_ne_top μ univ))
        ENNReal.ofReal_ne_top
    have hr := ENNReal.toReal_mono ht hm
    rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hK,
      PParabolic.Exponent.q_toReal] at hr
    simpa only [g,Lp.norm_toLp,Measure.real,one_div] using hr
  calc
    _ ≤ ‖f‖ ^ (p.val-1) * ‖g‖ := by
      rw [heq]
      exact PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p f g
    _ ≤ ‖f‖ ^ (p.val-1) * (μ.real univ ^ (1/p.val)*K) :=
      mul_le_mul_of_nonneg_left hgnorm (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [hfnorm]; ring

/-- Localize the gradient energy with a plateau weight before applying Holder.
Only the test-gradient support matters, so no unweighted energy outside the
annulus enters the estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_weighted_flux_holder
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {n : ℕ} (p : PParabolic.Exponent) {F G : α → PParabolic.HilbertVec n} {η : α → ℝ}
    (hF : MemLp F p.q μ) (hG : AEStronglyMeasurable G μ)
    (hη : AEStronglyMeasurable η μ)
    (hη01 : ∀ᵐ x ∂μ, 0 ≤ η x ∧ η x ≤ 1)
    (hηG : ∀ᵐ x ∂μ, G x ≠ 0 → η x = 1)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ x ∂μ, ‖G x‖ ≤ K) :
    |∫ x, inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x) ∂μ| ≤
      K * (∫ x, ‖F x‖ ^ p.val * η x ^ p.val ∂μ) ^ ((p.val-1)/p.val) *
        μ.real univ ^ (1/p.val) := by
  have hWF : MemLp (fun x => η x • F x) p.q μ := by
    apply hF.of_le (hη.smul hF.aestronglyMeasurable)
    filter_upwards [hη01] with x hx
    change ‖η x • F x‖ ≤ ‖F x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x) ∂μ) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (η x • F x)) (G x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hηG] with x hx
    by_cases hgx : G x = 0
    · rw [hgx,inner_zero_right,inner_zero_right]
    · rw [hx hgx,one_smul]
  have henergy : (∫ x, ‖η x • F x‖ ^ p.val ∂μ) =
      ∫ x, ‖F x‖ ^ p.val * η x ^ p.val ∂μ := by
    apply integral_congr_ae
    filter_upwards [hη01] with x hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx.1,
      Real.mul_rpow hx.1 (norm_nonneg _),mul_comm]
  rw [hflux]
  have hholder := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_flux_holder p hWF hG hK hb
  rw [henergy] at hholder
  exact hholder

end Wiener.LocalEnergy.Singular
