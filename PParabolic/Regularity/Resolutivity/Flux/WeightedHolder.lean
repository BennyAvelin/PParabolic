/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.HolderRoots
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Resolutivity

/-- The source quotient, with zero on nonpositive weights in the singular range. -/
@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.HilbertVec n) (S : ℝ) : ℝ :=
  ‖d‖ ^ (2 : ℝ) / (max S 0) ^ (2 - p.val)

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_pos {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.HilbertVec n)
    (S : ℝ) (hS : 0 < S) : PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p d S =
      ‖d‖ ^ (2 : ℝ) / S ^ (2 - p.val) := by
  simp only [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity, max_eq_left hS.le]

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_nonpos {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (d : PParabolic.HilbertVec n) (S : ℝ) (hS : S ≤ 0) : PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p d S = 0 := by
  simp only [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity, max_eq_right hS,
    Real.zero_rpow (sub_pos.mpr hp).ne', div_zero]

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_two {n : ℕ} (p : PParabolic.Exponent) (hp : p.val = 2)
    (d : PParabolic.HilbertVec n) (S : ℝ) : PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p d S = ‖d‖ ^ (2 : ℝ) := by
  simp only [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity, hp, sub_self, Real.rpow_zero, div_one]

private theorem scalar_density_bound (p : PParabolic.Exponent)
    (a s : ℝ) (ha : 0 ≤ a) (hs : a ≤ s) :
    a ^ (2 : ℝ) / s ^ (2 - p.val) ≤ s ^ p.val := by
  have hs0 : 0 ≤ s := ha.trans hs
  by_cases hsz : s = 0
  · have : a = 0 := by linarith
    subst s
    subst a
    simp only [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), zero_div]
    exact Real.rpow_nonneg (le_refl 0) _
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
  have hd : 0 < s ^ (2 - p.val) := Real.rpow_pos_of_pos hsp _
  apply (div_le_iff₀ hd).2
  have hsq : a ^ (2 : ℝ) ≤ s ^ (2 : ℝ) := Real.rpow_le_rpow ha hs (by norm_num)
  calc
    _ ≤ s ^ (2 : ℝ) := hsq
    _ = s ^ p.val * s ^ (2 - p.val) := by
      rw [← Real.rpow_add hsp]
      congr 1
      ring

private theorem scalar_density_identity (p : PParabolic.Exponent)
    (a s : ℝ) (ha : 0 ≤ a) (hs : a ≤ s) :
    (a ^ (2 : ℝ) / s ^ (2 - p.val)) ^ (p.val / 2) *
      (s ^ p.val) ^ ((2 - p.val) / 2) = a ^ p.val := by
  have hs0 : 0 ≤ s := ha.trans hs
  by_cases hsz : s = 0
  · have : a = 0 := by linarith
    subst s
    subst a
    simp only [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), zero_div,
      Real.zero_rpow p.pos.ne', Real.zero_rpow (div_ne_zero p.pos.ne' (by norm_num : (2 : ℝ) ≠ 0)), zero_mul]
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
  rw [Real.div_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hs0 _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hs0, ← Real.rpow_mul hs0]
  have he : (2 : ℝ) * (p.val / 2) = p.val := by ring
  have he' : (2 - p.val) * (p.val / 2) = p.val * ((2 - p.val) / 2) := by ring
  rw [he, he', div_mul_cancel₀ _ ((Real.rpow_pos_of_pos hsp _).ne')]

private theorem moment_power_bound (p : PParabolic.Exponent)
    (A B D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : D ≤ A ^ (p.val / 2) * B ^ ((2 - p.val) / 2)) :
    D ^ (2 / p.val) ≤ A * (B ^ (1 / p.val)) ^ (2 - p.val) := by
  have hq : 0 ≤ 2 / p.val := div_nonneg (by norm_num) p.pos.le
  have hbound := Real.rpow_le_rpow hD h hq
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hA, ← Real.rpow_mul hB] at hbound
  have e1 : p.val / 2 * (2 / p.val) = 1 := by field_simp [p.pos.ne']
  have e2 : (2 - p.val) / 2 * (2 / p.val) = (1 / p.val) * (2 - p.val) := by field_simp [p.pos.ne']
  rw [e1, Real.rpow_one, e2, Real.rpow_mul hB] at hbound
  exact hbound

/-- Weighted Hölder on an arbitrary measure space, including the quadratic endpoint. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.weighted_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2) (d : α → PParabolic.HilbertVec n) (S : α → ℝ)
    (hd : AEStronglyMeasurable d μ) (hS : Measurable S)
    (hdi : Integrable (fun x => ‖d x‖ ^ p.val) μ)
    (hSi : Integrable (fun x => ‖S x‖ ^ p.val) μ)
    (hdom : ∀ᵐ x ∂μ, ‖d x‖ ≤ S x) :
    (eLpNorm d p.q μ).toReal ^ (2 : ℝ) ≤
      (∫ x, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d x) (S x) ∂μ) *
        (eLpNorm S p.q μ).toReal ^ (2 - p.val) := by
  let g : α → ℝ := fun x => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d x) (S x)
  have hgmeas : AEStronglyMeasurable g μ := by
    have hm : Measurable (fun x => (max (S x) 0) ^ (2 - p.val)) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hp)).measurable.comp
        ((continuous_id.max continuous_const).measurable.comp hS)
    exact (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp_aemeasurable hd.norm.aemeasurable).div hm.aemeasurable).aestronglyMeasurable
  have hgnonneg : ∀ x, 0 ≤ g x := fun x => div_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (le_max_right _ _) _)
  have hbound : ∀ᵐ x ∂μ, g x ≤ ‖S x‖ ^ p.val := by
    filter_upwards [hdom] with x hx
    have hs : 0 ≤ S x := (norm_nonneg _).trans hx
    change ‖d x‖ ^ (2 : ℝ) / (max (S x) 0) ^ (2 - p.val) ≤ ‖S x‖ ^ p.val
    rw [max_eq_left hs, Real.norm_of_nonneg hs]
    exact Wiener.Resolutivity.scalar_density_bound p _ _ (norm_nonneg _) hx
  have hgi : Integrable g μ := hSi.mono' hgmeas (by
    filter_upwards [hbound] with x hx
    simpa only [Real.norm_of_nonneg (hgnonneg x)] using hx)
  have hD : 0 ≤ ∫ x, ‖d x‖ ^ p.val ∂μ := integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hA : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hgnonneg
  have hB : 0 ≤ ∫ x, ‖S x‖ ^ p.val ∂μ := integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hmoment : (∫ x, ‖d x‖ ^ p.val ∂μ) ≤
      (∫ x, g x ∂μ) ^ (p.val / 2) * (∫ x, ‖S x‖ ^ p.val ∂μ) ^ ((2 - p.val) / 2) := by
    by_cases he : p.val = 2
    · have heq : g =ᵐ[μ] (fun x => ‖d x‖ ^ p.val) := by
        filter_upwards [] with x
        simp only [g, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity, he, sub_self, Real.rpow_zero, div_one]
      rw [integral_congr_ae heq, he]
      simp only [show (2 : ℝ) / 2 = 1 by norm_num, sub_self, zero_div,
        Real.rpow_one, Real.rpow_zero, mul_one, le_refl]
    · have hp' : p.val < 2 := lt_of_le_of_ne hp he
      let r : PParabolic.Exponent := ⟨2 / p.val, (one_lt_div p.pos).2 hp'⟩
      have hr1 : 1 / r.val = p.val / 2 := by dsimp [r]; field_simp [p.pos.ne']
      have hr2 : 1 / r.conjugate = (2 - p.val) / 2 := by
        dsimp [r, PParabolic.Exponent.conjugate]; field_simp [p.pos.ne']
      obtain ⟨_, hh⟩ := PParabolic.Regularity.Internal.Necessity.integral_holder_roots μ r hgi hSi
        (Filter.Eventually.of_forall hgnonneg)
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
      have hid : (fun x => (g x) ^ (1 / r.val) * (‖S x‖ ^ p.val) ^ (1 / r.conjugate))
          =ᵐ[μ] (fun x => ‖d x‖ ^ p.val) := by
        filter_upwards [hdom] with x hx
        have hs : 0 ≤ S x := (norm_nonneg _).trans hx
        rw [hr1, hr2]
        change (‖d x‖ ^ (2 : ℝ) / (max (S x) 0) ^ (2 - p.val)) ^ (p.val / 2) * _ = _
        rw [max_eq_left hs, Real.norm_of_nonneg hs]
        exact Wiener.Resolutivity.scalar_density_identity p _ _ (norm_nonneg _) hx
      rw [integral_congr_ae hid, hr1, hr2] at hh
      exact hh
  have hm := Wiener.Resolutivity.moment_power_bound p _ _ _ hA hB hD hmoment
  have hdmem : MemLp d p.q μ := (integrable_norm_rpow_iff (p := p.q) hd
    (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top).mp (by simpa only [p.q_toReal] using hdi)
  have hdL : (eLpNorm d p.q μ).toReal = (∫ x, ‖d x‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [toReal_eLpNorm hdmem.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := p.q) (ENNReal.ofReal_pos.mpr p.pos).ne'
        ENNReal.ofReal_ne_top hdmem.aestronglyMeasurable, p.q_toReal, one_div]
  have hsL : (eLpNorm S p.q μ).toReal = (∫ x, ‖S x‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [toReal_eLpNorm hS.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := p.q) (ENNReal.ofReal_pos.mpr p.pos).ne'
        ENNReal.ofReal_ne_top hS.aestronglyMeasurable, p.q_toReal, one_div]
  rw [hdL, hsL, ← Real.rpow_mul hD]
  have he : (1 / p.val) * 2 = 2 / p.val := by ring
  rw [he]
  exact hm

end Wiener.Resolutivity
