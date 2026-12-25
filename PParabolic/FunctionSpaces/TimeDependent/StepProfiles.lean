/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Literal piecewise constant profiles on the original open time interval.
All cells are left open and right closed within this carrier. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Evolution

variable {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)

/-- The source step profile, with no endpoint extension or default value. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile {E : Type*} (a : Fin K → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : E :=
  a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply {E : Type*} (a : Fin K → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t = a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t) := rfl

/-- The profile equals its coefficient at every time in the literal source cell. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell {E : Type*} (a : Fin K → E) (k : Fin K)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ht : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t = a k := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr ht]

/-- Internal grid nodes take the value on the preceding cell. -/
private theorem uniformStepProfile_of_eq_uniformTime_succ {E : Type*} (a : Fin K → E)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (k : Fin K)
    (ht : t.val = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t = a k := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_of_eq_uniformTime_succ hbt hK t k ht]

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_one {E : Type*} (a : Fin 1 → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (by decide : 0 < 1) a t = a 0 := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_one]

/-- Exact indicator expansion on the whole time carrier. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_sum_indicator {E : Type*} [AddCommMonoid E]
    (a : Fin K → E) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a =
      fun t => ∑ k : Fin K, {s : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK s = k}.indicator
        (fun _ => a k) t := by
  classical
  funext t
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)]
  · simp only [ite_true, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  · intro k _ hk
    exact if_neg (Ne.symm hk)
  · intro h
    exact (h (Finset.mem_univ _)).elim

variable {E : Type*} [NormedAddCommGroup E]

/-- Finite source profiles are strongly measurable without any assumption on coefficients. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.stronglyMeasurable_uniformStepProfile (a : Fin K → E) :
    StronglyMeasurable (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_sum_indicator]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ =>
    stronglyMeasurable_const.indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k)

private theorem aestronglyMeasurable_uniformStepProfile (a : Fin K → E) :
    AEStronglyMeasurable (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.stronglyMeasurable_uniformStepProfile hbt hK a).aestronglyMeasurable

/-- Measurability for the Borel measurable structure on the coefficient space. -/
private theorem measurable_uniformStepProfile [MeasurableSpace E] [BorelSpace E]
    (a : Fin K → E) : Measurable (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.stronglyMeasurable_uniformStepProfile hbt hK a).measurable

/-- Every finite-valued source profile is integrable on the finite source interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile (a : Fin K → E) :
    Integrable (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_sum_indicator]
  exact integrable_finsetSum _ fun k _ =>
    (integrable_const (a k)).indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k)

/-- All exponents, including infinity, are allowed for a finite-valued profile. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile (a : Fin K → E) (r : ℝ≥0∞) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_sum_indicator]
  exact memLp_finsetSum _ fun k _ =>
    (memLp_const (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (p := r) (a k)).indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k).nullMeasurableSet

/-- Exact Bochner integral, retaining the physical cell length. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile [NormedSpace ℝ E] [CompleteSpace E]
    (a : Fin K → E) :
    (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K • ∑ k, a k := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_sum_indicator, integral_finsetSum]
  · simp_rw [integral_indicator_const _ (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK _),
      PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_real_uniformCellIndex_fiber hbt hK]
    exact Finset.smul_sum.symm
  · intro k _
    exact (integrable_const (a k)).indicator
      (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k)

/-- Exact Bochner integral on each literal source cell, including the last cell. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile_cell [NormedSpace ℝ E] [CompleteSpace E]
    (a : Fin K → E) (k : Fin K) :
    (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K • a k := by
  change (∫ t in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ), PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  calc
    _ = ∫ _ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ), a k ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      setIntegral_congr_fun (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _) fun t ht =>
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hK a k t ht
    _ = _ := by
      rw [setIntegral_const, ← PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber,
        PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_real_uniformCellIndex_fiber]

/-- Actual norm powers are themselves finite source profiles, even for arbitrary real powers. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_norm_rpow_uniformStepProfile (a : Fin K → E) (r : ℝ) :
    Integrable (fun t => ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t‖ ^ r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK (fun k => ‖a k‖ ^ r)

/-- Exact norm-power integral with no unspecified normalization factor. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile (a : Fin K → E) (r : ℝ) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t‖ ^ r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖a k‖ ^ r :=
  PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile hbt hK (fun k => ‖a k‖ ^ r)

/-- Exact norm-power integral on each literal cell. -/
private theorem integral_norm_rpow_uniformStepProfile_cell (a : Fin K → E) (r : ℝ) (k : Fin K) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t‖ ^ r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖a k‖ ^ r :=
  PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile_cell hbt hK (fun j => ‖a j‖ ^ r) k

end Wiener.Evolution
end
