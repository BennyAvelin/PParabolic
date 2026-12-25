/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! Energy and concentration estimates for probability averages. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces.Evolution
/-- The energy of a probability average is bounded by the average energy. -/
theorem probability_average_energy_le
    {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (p : Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    (∫⁻ t, ‖∫ s, F (t,s) ∂ν‖ₑ ^ p.val ∂μ) ≤
      ∫⁻ s, ∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ ∂ν := by
  calc
    _ ≤ ∫⁻ t, ∫⁻ s, ‖F (t,s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t,s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t,s)) p.q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_eNorm ht] using
            eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := fun s => F (t,s))
               (show 1 ≤ p.q from Fact.out))
      convert ENNReal.rpow_le_rpow hn p.pos.le using 1
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) ht,
        p.q_toReal, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    _ = _ := lintegral_lintegral_swap (hF.enorm.pow_const _)

/-- Split probability-average energy into near and far contributions. -/
theorem probability_average_near_far
    {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (p : Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν))
    (S : Set B) (hS : MeasurableSet S) (C M : ℝ≥0∞)
    (hglobal : ∀ s, (∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ) ≤ M)
    (hnear : ∀ s ∉ S, (∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ) ≤ C) :
    (∫⁻ t, ‖∫ s, F (t,s) ∂ν‖ₑ ^ p.val ∂μ) ≤ C + M * ν S := by
  calc
    _ ≤ ∫⁻ s, ∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ ∂ν :=
      probability_average_energy_le μ ν p hF
    _ ≤ ∫⁻ s, C + S.indicator (fun _ => M) s ∂ν := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ S
      · simpa only [indicator_of_mem hs] using (hglobal s).trans (le_add_left le_rfl)
      · simpa only [indicator_of_notMem hs, add_zero] using hnear s hs
    _ = C + M * ν S := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator hS, lintegral_const]
      simp

/-- Near/far control implies convergence of probability-average energy to zero. -/
theorem tendsto_probability_average_energy_zero
    {A B X ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (l : Filter ι)
    (ν : ι → Measure B) (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    (p : Exponent) (F : ι → A × B → X) (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) (μ.prod (ν i)))
    (hglobal : ∀ᶠ i in l, ∀ s, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ M)
    (hconcentration : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set B, MeasurableSet S ∧
      Tendsto (fun i => ν i S) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ s ∉ S, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ ε) :
    Tendsto (fun i => ∫⁻ t, ‖∫ s, F i (t,s) ∂(ν i)‖ₑ ^ p.val ∂μ) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨S,hS,hfar,hnear⟩ := hconcentration (ε/2) (ENNReal.half_pos hε.ne')
  have hfar' : Tendsto (fun i => M * ν i S) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((ENNReal.continuous_const_mul hM).continuousAt.tendsto.comp hfar)
  have hsmall : ∀ᶠ i in l, M * ν i S ≤ ε/2 :=
    ENNReal.tendsto_nhds_zero.mp hfar' (ε/2) (ENNReal.half_pos hε.ne')
  filter_upwards [hF,hglobal,hnear,hsmall,hprob] with i hi hiM hiC hiS hiProb
  let _ : IsProbabilityMeasure (ν i) := hiProb
  exact (probability_average_near_far μ (ν i) p hi S hS (ε/2) M hiM hiC).trans
    (by simpa only [add_comm, ENNReal.add_halves] using add_le_add_left hiS (ε/2))

end PParabolic.FunctionSpaces.Evolution
