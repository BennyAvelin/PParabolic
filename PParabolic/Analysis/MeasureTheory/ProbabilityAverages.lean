/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging over a probability measure preserves uniform section bounds. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PParabolic.Analysis

set_option linter.style.haveILetI false in
/-- Averaging over a probability measure preserves a common bound on the
section `Lᵖ` norms. -/
theorem eLpNorm_integral_prod_le_of_ae_eLpNorm_le {A B X : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {μ : Measure A} {ν : Measure B}
    [SFinite μ] [IsProbabilityMeasure ν] (q : ℝ≥0∞)
    (hq1 : 1 ≤ q) (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {F : A × B → X} (hF : AEStronglyMeasurable F (μ.prod ν))
    {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) q μ ≤ C := by
  letI : Fact (1 ≤ q) := ⟨hq1⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF.integral_prod_right', one_div]
  apply (ENNReal.rpow_inv_le_iff (ENNReal.toReal_pos hq0 hqtop)).2
  calc
    ∫⁻ t, ‖∫ s, F (t, s) ∂ν‖ₑ ^ q.toReal ∂μ ≤
        ∫⁻ t, ∫⁻ s, ‖F (t, s)‖ₑ ^ q.toReal ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t, s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t, s)) q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_eNorm ht] using
            eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := fun s => F (t, s)) hq1)
      convert ENNReal.rpow_le_rpow hn (ENNReal.toReal_pos hq0 hqtop).le using 1
      rw [eLpNorm_eq_eLpNorm' hq0 hqtop ht,
        ← lintegral_rpow_enorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hq0 hqtop)]
    _ = ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ^ q.toReal ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const _)
    _ ≤ ∫⁻ _s, C ^ q.toReal ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC, hF.prodMk_right] with s hs hsm
      rw [eLpNorm_eq_eLpNorm' hq0 hqtop hsm] at hs
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm'
        (ENNReal.toReal_pos hq0 hqtop)]
      exact ENNReal.rpow_le_rpow hs (ENNReal.toReal_pos hq0 hqtop).le
    _ = C ^ q.toReal := by simp only [lintegral_const, measure_univ, mul_one]

end PParabolic.Analysis
