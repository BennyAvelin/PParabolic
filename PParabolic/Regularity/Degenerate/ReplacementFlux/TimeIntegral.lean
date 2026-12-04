/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeWeights
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- The actual source time carrier has the exact positive-power primitive. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.source_time_power_integral {b T : ℝ} (hbt : b < T) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (t.val-b)^(a-1)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (t.val-b)^(a-1) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = (T-b)^a/a := by
  refine ⟨PParabolic.Regularity.Internal.Necessity.integrable_source_time_power hbt ha,?_⟩
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T) (fun s : ℝ => (s-b)^(a-1))]
  have H : (∫ t in b..T, (t-b)^(a-1)) = (T-b)^a/a := by
    rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ => s^(a-1)) b]
    have hh := integral_rpow (a := (0:ℝ)) (b := T-b) (r := a-1) (Or.inl (by linarith : -1 < a-1))
    simpa only [sub_self,sub_add_cancel,Real.zero_rpow ha.ne',sub_zero] using hh
  rw [intervalIntegral.integral_of_le hbt.le,integral_Ioc_eq_integral_Ioo] at H
  exact H

/-- Exact source monomial after applying the actual spatial moment bound. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.weighted_height_monomial (C S t q a d r : ℝ) (hC : 0 ≤ C) (hS : 0 < S) (ht : 0 < t) :
    t^q*(C*t^(-a)*S^d)^(r-1)*S = C^(r-1)*S^(1+d*(r-1))*t^(q-a*(r-1)) := by
  have hs : (S^d)^(r-1)*S = S^(1+d*(r-1)) := by
    rw [← Real.rpow_mul hS.le]
    calc
      _ = S^(d*(r-1))*S^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hS]; congr 1; ring
  have htime : t^q*(t^(-a))^(r-1) = t^(q-a*(r-1)) := by
    rw [← Real.rpow_mul ht.le,← Real.rpow_add ht]
    congr 1
    ring
  rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg hS.le _),
    Real.mul_rpow hC (Real.rpow_nonneg ht.le _)]
  calc
    _ = C^(r-1)*((S^d)^(r-1)*S)*(t^q*(t^(-a))^(r-1)) := by ring
    _ = _ := by rw [hs,htime]
end Wiener.Necessity
