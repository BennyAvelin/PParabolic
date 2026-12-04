/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.GraphCarrier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

def smoothHinge (c δ s : ℝ) : ℝ :=
  ∫ t in c..s, Real.smoothTransition ((t - c) / δ)

theorem smoothHinge_spec (c δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothHinge c δ) ∧
    (∀ s, 0 ≤ deriv (smoothHinge c δ) s ∧ deriv (smoothHinge c δ) s ≤ 1) ∧
    (∀ s, |smoothHinge c δ s - max (s - c) 0| ≤ δ) ∧
    (∀ s ≤ c, deriv (smoothHinge c δ) s = 0) ∧
    (∀ s, c + δ ≤ s → deriv (smoothHinge c δ) s = 1) := by
  let F : ℝ → ℝ := fun t => Real.smoothTransition ((t - c) / δ)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    dsimp [F]
    fun_prop
  have hFcont : Continuous F := hF.continuous
  have hFint (a b : ℝ) : IntervalIntegrable F volume a b := hFcont.intervalIntegrable _ _
  have hhas : ∀ s, HasDerivAt (smoothHinge c δ) (F s) s := by
    intro s
    change HasDerivAt (fun x => ∫ t in c..x, F t) (F s) s
    exact intervalIntegral.integral_hasDerivAt_right (hFint c s)
      (hFcont.stronglyMeasurableAtFilter volume (𝓝 s)) hFcont.continuousAt
  have hderiv (s : ℝ) : deriv (smoothHinge c δ) s = F s := by
    exact (hhas s).deriv
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothHinge c δ) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨?_, ?_⟩
    · intro s
      exact (hhas s).differentiableAt
    · change ContDiff ℝ (⊤ : ℕ∞) (deriv (smoothHinge c δ))
      have heq : deriv (smoothHinge c δ) = F := funext hderiv
      rw [heq]
      exact hF
  have hFbounds (t : ℝ) : 0 ≤ F t ∧ F t ≤ 1 := by
    constructor
    · exact Real.smoothTransition.nonneg _
    · exact Real.smoothTransition.le_one _
  have hbelow (s : ℝ) (hs : s ≤ c) : F s = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact (div_le_iff₀ hδ).2 (by simpa using sub_nonpos.mpr hs)
  have habove (s : ℝ) (hs : c + δ ≤ s) : F s = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hδ]
    linarith
  have hzero (s : ℝ) (hs : s ≤ c) : smoothHinge c δ s = 0 := by
    change (∫ t in c..s, F t) = 0
    calc
      (∫ t in c..s, F t) = ∫ t in c..s, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        apply hbelow
        change t ∈ Ioc (min c s) (max c s) at ht
        simpa [max_eq_left hs] using ht.2
      _ = 0 := by simp
  have hnonneg (s : ℝ) (hs : c ≤ s) : 0 ≤ smoothHinge c δ s := by
    change 0 ≤ ∫ t in c..s, F t
    exact intervalIntegral.integral_nonneg hs fun t ht => (hFbounds t).1
  have hle_length (s : ℝ) (hs : c ≤ s) : smoothHinge c δ s ≤ s - c := by
    change (∫ t in c..s, F t) ≤ s - c
    calc
      (∫ t in c..s, F t) ≤ ∫ t in c..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hs (hFint c s) intervalIntegrable_const
          (fun t ht => (hFbounds t).2)
      _ = s - c := by simp
  have hstrip (s : ℝ) (hs : c ≤ s) (hsδ : s ≤ c + δ) :
      |smoothHinge c δ s - (s - c)| ≤ δ := by
    have hlow := hnonneg s hs
    have hhigh := hle_length s hs
    rw [abs_of_nonpos (sub_nonpos.mpr hhigh)]
    have hsBound : s - c ≤ δ := by linarith
    linarith
  have htail (s : ℝ) (hs : c + δ ≤ s) :
      |smoothHinge c δ s - (s - c)| ≤ δ := by
    have hsplit : smoothHinge c δ s = smoothHinge c δ (c + δ) + (s - (c + δ)) := by
      change (∫ t in c..s, F t) = (∫ t in c..c + δ, F t) + (s - (c + δ))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hFint c (c + δ)) (hFint (c + δ) s)]
      have hlast : (∫ t in c + δ..s, F t) = s - (c + δ) := by
        calc
          (∫ t in c + δ..s, F t) = ∫ t in c + δ..s, (1 : ℝ) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with t ht
            have hmin : min (c + δ) s = c + δ := min_eq_left hs
            change t ∈ Ioc (min (c + δ) s) (max (c + δ) s) at ht
            rw [hmin] at ht
            exact habove t (le_of_lt ht.1)
          _ = s - (c + δ) := by simp
      rw [hlast]
    have hfirstNonneg := hnonneg (c + δ) (le_add_of_nonneg_right hδ.le)
    have hfirstLe := hle_length (c + δ) (le_add_of_nonneg_right hδ.le)
    have halg : smoothHinge c δ s - (s - c) = smoothHinge c δ (c + δ) - δ := by
      rw [hsplit]
      ring
    rw [halg, abs_of_nonpos (by linarith [hfirstLe])]
    linarith
  refine ⟨hsmooth, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [hderiv]
    exact hFbounds s
  · intro s
    by_cases hsc : s ≤ c
    · simpa [hzero s hsc, max_eq_right (sub_nonpos.mpr hsc)] using hδ.le
    · have hcs : c ≤ s := le_of_lt (lt_of_not_ge hsc)
      by_cases hsδ : s ≤ c + δ
      · simpa [max_eq_left (sub_nonneg.mpr hcs)] using hstrip s hcs hsδ
      · have hsδ' : c + δ ≤ s := le_of_lt (lt_of_not_ge hsδ)
        simpa [max_eq_left (sub_nonneg.mpr hcs)] using htail s hsδ'
  · intro s hs
    rw [hderiv]
    simp [F, hbelow s hs]
  · intro s hs
    rw [hderiv]
    exact habove s hs

end PParabolic.FunctionSpaces.Internal.Periodic
