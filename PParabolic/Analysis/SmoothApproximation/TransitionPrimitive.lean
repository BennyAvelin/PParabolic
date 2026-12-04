/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PParabolic.Analysis.TestFunctions.TimeCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The primitive of the smooth transition and its derivative estimates. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PParabolic.Analysis

/-- The primitive of `Real.smoothTransition`. -/
def smoothTransitionPrimitive (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, Real.smoothTransition s

/-- The derivative of `Real.smoothTransition` vanishes on the nonpositive half-line. -/
theorem deriv_smoothTransition_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    deriv Real.smoothTransition r = 0 := by
  by_cases hr0 : r = 0
  · subst r
    have hleft (x : ℝ) (hx : x < 0) : deriv Real.smoothTransition x = 0 := by
      have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
        filter_upwards [eventually_lt_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      simpa only [deriv_const] using heq.deriv_eq
    have hcont : Continuous (deriv Real.smoothTransition) := by
      exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
        (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)))
    have hleft' : deriv Real.smoothTransition =ᶠ[𝓝[<] (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hleft x hx
    have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[<] (0 : ℝ))
        (𝓝 (deriv Real.smoothTransition 0)) :=
      hcont.continuousAt.tendsto.mono_left inf_le_left
    have hconst : Tendsto (fun _ : ℝ => 0) (𝓝[<] (0 : ℝ))
        (𝓝 (deriv Real.smoothTransition 0)) := hlim.congr' hleft'
    have := tendsto_nhds_unique hconst tendsto_const_nhds
    simpa using this
  · have hrlt : r < 0 := lt_of_le_of_ne hr hr0
    have heq : Real.smoothTransition =ᶠ[𝓝 r] (fun _ : ℝ => 0) := by
      filter_upwards [eventually_lt_nhds hrlt] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    simpa only [deriv_const] using heq.deriv_eq

/-- The derivative of `smoothTransitionPrimitive` is `Real.smoothTransition`. -/
theorem hasDerivAt_smoothTransitionPrimitive (r : ℝ) :
    HasDerivAt smoothTransitionPrimitive (Real.smoothTransition r) r := by
  change HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, Real.smoothTransition s)
    (Real.smoothTransition r) r
  exact intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable 0 r)
    (Real.smoothTransition.continuous.stronglyMeasurableAtFilter volume (𝓝 r))
    Real.smoothTransition.continuous.continuousAt

/-- The derivative of `Real.smoothTransition` has a nonnegative uniform bound. -/
theorem exists_nonneg_bound_abs_deriv_smoothTransition :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r, |deriv Real.smoothTransition r| ≤ L := by
  refine ⟨smoothTransitionDerivativeBound, smoothTransitionDerivativeBound_nonneg, ?_⟩
  intro r
  exact abs_deriv_smoothTransition_le_bound r

end PParabolic.Analysis

end
