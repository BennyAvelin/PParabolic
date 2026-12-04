/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.CutoffFamily
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Strong C1 cutoff dependence follows from continuous actual derivatives
in the bounded-function norm; no derivative of the solution is involved. -/

public section
noncomputable section

open MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace Wiener.LocalEnergy.Power

/-- Pointwise temporal derivatives identify a genuine strong derivative once
the derivative family is continuous in the uniform spatial norm. The proof
uses the actual Banach-valued primitive and continuous point evaluations. -/
private theorem hasDerivAt_bcf_of_pointwise {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q dq : ℝ → X →ᵇ E} (hdq : Continuous dq)
    (hpoint : ∀ t x, HasDerivAt (fun s => q s x) (dq t x) t) (t : ℝ) :
    HasDerivAt q (dq t) t := by
  have hprimitive (s : ℝ) : q s = q 0 + ∫ r in (0 : ℝ)..s, dq r := by
    ext x
    let L : (X →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
    change q s x = q 0 x + L (∫ r in (0 : ℝ)..s, dq r)
    rw [← L.intervalIntegral_comp_comm (hdq.intervalIntegrable 0 s)]
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hpoint r x) ((L.continuous.comp hdq).intervalIntegrable 0 s)
    change (∫ r in (0 : ℝ)..s, dq r x) = q s x - q 0 x at he
    change q s x = q 0 x + ∫ r in (0 : ℝ)..s, dq r x
    rw [he]
    rw [← add_sub_assoc, add_sub_cancel_left]
  have hfun : q = fun s => q 0 + ∫ r in (0 : ℝ)..s, dq r := funext hprimitive
  have hd := (intervalIntegral.integral_hasDerivAt_right (hdq.intervalIntegrable 0 t)
    hdq.aestronglyMeasurable.stronglyMeasurableAtFilter hdq.continuousAt).const_add (q 0)
  rw [← hfun] at hd
  exact hd

/-- Genuine C1 regularity is a conclusion, not a supplied regularity witness. -/
private theorem contDiff_bcf_of_pointwise {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q dq : ℝ → X →ᵇ E} (hdq : Continuous dq)
    (hpoint : ∀ t x, HasDerivAt (fun s => q s x) (dq t x) t) :
    ContDiff ℝ 1 q := by
  have hd (t : ℝ) := hasDerivAt_bcf_of_pointwise hdq hpoint t
  have heq : deriv q = dq := funext (fun t => (hd t).deriv)
  exact contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, heq.symm ▸ hdq⟩

end Wiener.LocalEnergy.Power
