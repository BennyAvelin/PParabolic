/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellData
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Norm-power contraction of literal Bochner cell averages, including genuine
V-star profiles. No continuity or boundedness of an input profile is assumed. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Wiener.Replacement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem convexOn_norm_rpow (p : PParabolic.Exponent) :
    ConvexOn ℝ univ (fun x : E => ‖x‖ ^ p.val) := by
  have hn : ConvexOn ℝ (univ : Set E) norm := convexOn_norm convex_univ
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  calc
    _ ≤ (a * ‖x‖ + b * ‖y‖) ^ p.val := Real.rpow_le_rpow (norm_nonneg _)
      (by simpa only [smul_eq_mul] using hn.2 hx hy ha hb hab) p.pos.le
    _ ≤ _ := by simpa only [smul_eq_mul] using
      (convexOn_rpow p.one_lt.le).2 (norm_nonneg x) (norm_nonneg y) ha hb hab

/-- Jensen on the actual probability cell, for any Banach-valued Lp profile. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.norm_integral_rpow_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (p : PParabolic.Exponent) {f : α → E} (hf : MemLp f p.q ν) :
    ‖∫ t, f t ∂ν‖ ^ p.val ≤ ∫ t, ‖f t‖ ^ p.val ∂ν := by
  have hi : Integrable (fun t => ‖f t‖ ^ p.val) ν := by
    simpa only [p.q_toReal] using hf.integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr p.pos) ENNReal.ofReal_ne_top
  exact (Wiener.Replacement.convexOn_norm_rpow (E := E) p).map_integral_le
    ((Real.continuous_rpow_const p.pos.le).comp continuous_norm).continuousOn
    isClosed_univ (ae_of_all ν fun _ => mem_univ _) (hf.integrable (show 1 ≤ p.q from Fact.out)) hi

omit [CompleteSpace E] in
/-- The normalized measure is precisely the source Bochner mean. -/
private theorem integral_normalizedCell {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hst : s.val < t.val) (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) :
    (∫ τ, f τ ∂PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) =
      (t.val - s.val)⁻¹ • ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  rw [PParabolic.Existence.Internal.Replacement.normalizedCellMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hst).le]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Given full-interval Lp data supplies actual normalized-cell Lp membership. -/
private theorem memLp_normalizedTimeCell {b T : ℝ} (p : PParabolic.Exponent)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    MemLp f p.q (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) := by
  rw [PParabolic.Existence.Internal.Replacement.normalizedCellMeasure]
  exact (hf.mono_measure Measure.restrict_le_self).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hst)))

/-- Exact cell Jensen estimate, before summation. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.norm_uniformTimeAverage_rpow_le {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (p : PParabolic.Exponent) {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (k : Fin K) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK f k‖ ^ p.val ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
        ∫ τ, ‖f τ‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
  let s := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
  let t := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
  have hst := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k
  have hJ := PParabolic.Existence.Internal.Replacement.norm_integral_rpow_le (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) p
    (Wiener.Replacement.memLp_normalizedTimeCell p hf s t hst)
  rw [Wiener.Replacement.integral_normalizedCell, Wiener.Replacement.integral_normalizedCell] at hJ
  simpa only [s, t, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, smul_eq_mul] using hJ

/-- The full discrete norm-power sum contracts the actual source norm-power
integral, with coefficient one. In particular this applies to V-star forcing. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.sum_uniformTimeAverage_rpow_le {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (p : PParabolic.Exponent) {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK f k‖ ^ p.val) ≤
      ∫ τ, ‖f τ‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    PParabolic.Existence.Internal.Replacement.norm_uniformTimeAverage_rpow_le hbt hK p hf k
  have hi : Integrable (fun τ => ‖f τ‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [p.q_toReal] using hf.integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr p.pos) ENNReal.ofReal_ne_top
  have hb := mul_le_mul_of_nonneg_left hs hh.le
  rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul,
    ← PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hi] at hb
  exact hb

end Wiener.Replacement
