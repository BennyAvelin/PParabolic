/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.LpDuality.ScalarTruncation
public import PParabolic.Analysis.LpDuality.Pairing
namespace Wiener
end Wiener
namespace Wiener.LpDuality
end Wiener.LpDuality


/-! Derive conjugate integrability and the sharp norm bound from bounded radial tests. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace Wiener.LpDuality

theorem _root_.PParabolic.Analysis.Internal.LpDuality.conjugate_memLp_of_indicator_pairing {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (r : PParabolic.Exponent)
    (T : Lp ℝ r.q μ →L[ℝ] ℝ) (g : α → ℝ)
    (hgMeas : Measurable g) (hg : Integrable g μ)
    (hset : ∀ (s : Set α) (hs : MeasurableSet s),
      T (indicatorConstLp r.q hs (measure_ne_top μ s) (1 : ℝ)) = ∫ x in s, g x ∂μ) :
    MemLp g r.dual.q μ ∧
      eLpNorm g r.dual.q μ ≤ ENNReal.ofReal ‖T‖ := by
  let q : ℝ := r.dual.q.toReal
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  have hrRealOne : 1 < r.q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by norm_num) r.q_lt_top.ne).mpr r.q_one_lt
  have hqOne : 1 < q := by
    change 1 < r.dual.q.toReal
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by norm_num)
      r.dual.q_lt_top.ne).mpr r.dual.q_one_lt
  have hreal : r.q.toReal.HolderConjugate q :=
    ENNReal.HolderConjugate.toReal hrRealOne
  have hgAE : AEStronglyMeasurable g μ := hgMeas.aestronglyMeasurable
  have hbound : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ‖T‖ := by
    apply PParabolic.Analysis.Internal.LpDuality.eLpNorm_le_of_scalarTruncated_cross_bound
      hqOne hgAE
    intro n
    let h : α → ℝ :=
      PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g
    have hh : MemLp h r.q μ :=
      PParabolic.Analysis.Internal.LpDuality.memLp_scalarRadialTruncation
        hqOne n hgAE
    let u : Lp ℝ r.q μ := hh.toLp h
    let J : ℝ≥0∞ :=
      ∫⁻ x, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g x ∂μ
    have hmomentNorm : (eLpNorm h r.q μ) ^ r.q.toReal = J := by
      change
        (eLpNorm
          (PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation
            r.dual.q.toReal n g) r.q μ) ^ r.q.toReal = _
      exact PParabolic.Analysis.Internal.LpDuality.eLpNorm_scalarRadialTruncation_rpow_eq_scalarTruncatedMoment
        r n g hgAE
    have hJtop : J ≠ ∞ := by
      rw [← hmomentNorm]
      exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hh.eLpNorm_ne_top
    have hhBound (x : α) :
        ‖h x‖ ≤ (n : ℝ) ^ (q - 1) := by
      rw [Real.norm_eq_abs,
        PParabolic.Analysis.Internal.LpDuality.abs_scalarRadialTruncation hqOne n g]
      by_cases hx : |g x| ≤ (n : ℝ)
      · rw [if_pos hx]
        exact Real.rpow_le_rpow (abs_nonneg _) hx (sub_pos.mpr hqOne).le
      · rw [if_neg hx]
        exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hhMeas : Measurable h := by
      dsimp [h, PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation]
      apply Measurable.indicator
      · exact (hgMeas.norm.pow_const (q - 2)).mul hgMeas
      · exact measurableSet_le hgMeas.norm measurable_const
    have hprod : Integrable (fun x => h x * g x) μ := by
      exact hg.bdd_mul hhMeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hhBound)
    have hprodNonneg : ∀ᵐ x ∂μ, 0 ≤ h x * g x := by
      apply Filter.Eventually.of_forall
      intro x
      rw [show h x * g x =
          if |g x| ≤ (n : ℝ) then |g x| ^ q else 0 by
        exact PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation_mul_self
          hqOne n g x]
      split_ifs
      · exact Real.rpow_nonneg (abs_nonneg _) _
      · exact le_rfl
    have hJIntegral : J = ENNReal.ofReal (∫ x, h x * g x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hprod hprodNonneg]
      apply lintegral_congr
      intro x
      rw [show h x * g x =
          if |g x| ≤ (n : ℝ) then |g x| ^ q else 0 by
        exact PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation_mul_self
          hqOne n g x]
      by_cases hx : |g x| ≤ (n : ℝ)
      · have hxmem : x ∈ {y | |g y| ≤ (n : ℝ)} := hx
        rw [if_pos hx, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment,
          Set.indicator_of_mem hxmem]
        rw [← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
            (zero_le_one.trans hqOne.le)]
      · have hxmem : x ∉ {y | |g y| ≤ (n : ℝ)} := hx
        rw [if_neg hx, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment,
          Set.indicator_of_notMem hxmem, ENNReal.ofReal_zero]
    have hpair : T u = ∫ x, g x * h x ∂μ :=
      PParabolic.Analysis.Internal.LpDuality.pairing_bounded r.q_lt_top.ne T g h hgMeas hg hhMeas hh
        ((n : ℝ) ^ (q - 1)) hhBound hset
    have hpair' : T u = ∫ x, h x * g x ∂μ := by
      calc
        T u = ∫ x, g x * h x ∂μ := hpair
        _ = ∫ x, h x * g x ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          exact mul_comm _ _
    have hTbound : |T u| ≤ ‖T‖ * ‖u‖ := by
      simpa only [Real.norm_eq_abs] using T.le_opNorm u
    have hUnorm : ENNReal.ofReal ‖u‖ = eLpNorm h r.q μ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
      apply eLpNorm_congr_ae
      exact MemLp.coeFn_toLp hh
    have hrRealZero : r.q.toReal ≠ 0 :=
      ne_of_gt (lt_trans zero_lt_one hrRealOne)
    have hroot : eLpNorm h r.q μ = J ^ r.q.toReal⁻¹ := by
      calc
        eLpNorm h r.q μ =
            ((eLpNorm h r.q μ) ^ r.q.toReal) ^ r.q.toReal⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hrRealZero, ENNReal.rpow_one]
        _ = J ^ r.q.toReal⁻¹ := by rw [hmomentNorm]
    refine ⟨hJtop, ?_⟩
    calc
      J = ENNReal.ofReal (T u) := by rw [hJIntegral, hpair']
      _ ≤ ENNReal.ofReal |T u| := ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ENNReal.ofReal (‖T‖ * ‖u‖) := ENNReal.ofReal_le_ofReal hTbound
      _ = ENNReal.ofReal ‖T‖ * ENNReal.ofReal ‖u‖ := ENNReal.ofReal_mul (norm_nonneg T)
      _ = ENNReal.ofReal ‖T‖ * eLpNorm h r.q μ := by rw [hUnorm]
      _ = ENNReal.ofReal ‖T‖ * J ^ r.q.toReal⁻¹ := by rw [hroot]
      _ = ENNReal.ofReal ‖T‖ * J ^ (1 - q⁻¹) := by rw [hreal.symm.one_sub_inv]
  have hqExponent : ENNReal.ofReal q = r.dual.q :=
    ENNReal.ofReal_toReal r.dual.q_lt_top.ne
  have hbound' : eLpNorm g r.dual.q μ ≤ ENNReal.ofReal ‖T‖ := by
    rwa [hqExponent] at hbound
  have hgMem : MemLp g r.dual.q μ :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans r.dual.q_one_lt)).2
      (hbound'.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hgMem, hbound'⟩

end Wiener.LpDuality
