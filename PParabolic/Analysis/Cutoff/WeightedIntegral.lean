/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral estimates for products of monotone cutoff factors. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace PParabolic.Analysis

/--
The increasing lower
cutoff contributes with the favorable sign, and the decreasing upper cutoff
has total derivative mass one. -/
theorem integral_neg_deriv_mul_le_of_monotone_cutoffs
    (ell q f : ℝ → ℝ) (M : ℝ)
    (hell : ∀ t, 0 ≤ ell t ∧ ell t ≤ 1)
    (hq : ∀ t, 0 ≤ q t)
    (hellderiv : ∀ t, 0 ≤ deriv ell t)
    (hqderiv : ∀ t, deriv q t ≤ 0)
    (hderiv : ∀ t,
      deriv (fun r => ell r * q r) t = deriv ell t * q t + ell t * deriv q t)
    (hmass : ∫ t, -deriv q t = 1)
    (hfnonneg : ∀ t, 0 ≤ f t)
    (hfb : ∀ t, deriv q t ≠ 0 → f t ≤ M)
    (hleft : Integrable (fun t => -deriv (fun r => ell r * q r) t * f t))
    (hmiddle : Integrable (fun t => -deriv q t * f t))
    (hderivInt : Integrable (deriv q)) :
    ∫ t, -deriv (fun r => ell r * q r) t * f t ≤ M := by
  have hpoint (t : ℝ) :
      -deriv (fun r => ell r * q r) t * f t ≤ -deriv q t * f t := by
    rw [hderiv t]
    have hell' := hell t
    have hq' := hq t
    have helld' := hellderiv t
    have hqd' := hqderiv t
    calc
      -(deriv ell t * q t + ell t * deriv q t) * f t =
          -(deriv ell t * q t * f t) + ell t * (-deriv q t * f t) := by ring
      _ ≤ ell t * (-deriv q t * f t) := by
        have hprod : 0 ≤ deriv ell t * q t * f t :=
          mul_nonneg (mul_nonneg helld' hq') (hfnonneg t)
        nlinarith
      _ ≤ 1 * (-deriv q t * f t) :=
        mul_le_mul_of_nonneg_right hell'.2
          (mul_nonneg (neg_nonneg.mpr hqd') (hfnonneg t))
      _ = -deriv q t * f t := one_mul _
  have hpoint' (t : ℝ) : -deriv q t * f t ≤ M * (-deriv q t) := by
    by_cases hqzero : deriv q t = 0
    · simp [hqzero]
    · calc
        -deriv q t * f t ≤ -deriv q t * M :=
          mul_le_mul_of_nonneg_left (hfb t hqzero)
            (neg_nonneg.mpr (hqderiv t))
        _ = M * (-deriv q t) := mul_comm _ _
  have hright : Integrable (fun t => M * (-deriv q t)) :=
    hderivInt.neg.const_mul M
  calc
    _ ≤ ∫ t, -deriv q t * f t := integral_mono hleft hmiddle hpoint
    _ ≤ ∫ t, M * (-deriv q t) := integral_mono hmiddle hright hpoint'
    _ = M := by rw [integral_const_mul, hmass, mul_one]

end PParabolic.Analysis
