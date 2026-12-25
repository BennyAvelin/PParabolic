/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Literal finite space-time fields from the existing representatives of spatial Lp
coefficients. The original open time carrier and preceding-cell convention are retained.
No general product/Bochner representation theorem is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Evolution

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} {q : ℝ≥0∞} {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)

/-- Evaluate the actual spatial Lp coefficient on the literal source time cell.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile (a : Fin K → Lp E q μ) (z : α × PParabolic.FunctionSpaces.Evolution.Time b T) : E :=
  a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK z.2) z.1

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile_apply (a : Fin K → Lp E q μ)
    (x : α) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a (x, t) = a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t) x := rfl

/-- Every time section is exactly the existing Lp step class, at every spatial point.
-/
private theorem uniformStepProductProfile_section (a : Fin K → Lp E q μ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (fun x => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a (x, t)) =
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t : Lp E q μ) : α → E) := rfl

/-- Each interior partition point belongs to the preceding cell.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile_eq_on_cell (a : Fin K → Lp E q μ) (k : Fin K)
    (x : α) (t : PParabolic.FunctionSpaces.Evolution.Time b T)
    (ht : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a (x, t) = a k x := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile_apply, (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr ht]

/-- Internal nodes retain the actual preceding coefficient, pointwise in space.
-/
private theorem uniformStepProductProfile_of_eq_uniformTime_succ (a : Fin K → Lp E q μ)
    (x : α) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (k : Fin K)
    (ht : t.val = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a (x, t) = a k x := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile_apply, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_of_eq_uniformTime_succ hbt hK t k ht]

/-- Finite indicator expansion on the whole space-time carrier.
-/
private theorem uniformStepProductProfile_eq_sum_indicator (a : Fin K → Lp E q μ) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a = fun z =>
      ∑ k : Fin K, {y : α × PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2 = k}.indicator
        (fun y => a k y.1) z := by
  classical
  funext z
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK z.2)]
  · simp only [ite_true, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile]
  · intro k _ hk
    exact if_neg (Ne.symm hk)
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Joint measurability uses the genuine spatial SFinite measure and finite cell indicators.
-/
private theorem aestronglyMeasurable_uniformStepProductProfile [SFinite μ]
    (a : Fin K → Lp E q μ) :
    AEStronglyMeasurable (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  rw [uniformStepProductProfile_eq_sum_indicator]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
    (Lp.aestronglyMeasurable (a k)).comp_fst.indicator
      ((PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k).preimage measurable_snd)

/-- Only the coefficient exponent is asserted for the space-time field.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProductProfile [SFinite μ] (a : Fin K → Lp E q μ) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a) q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  rw [Wiener.Evolution.uniformStepProductProfile_eq_sum_indicator]
  exact memLp_finsetSum _ fun k _ =>
    ((Lp.memLp (a k)).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).indicator
      ((PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k).preimage measurable_snd).nullMeasurableSet

variable [Fact (1 ≤ q)]

/-- Exact spatial energy of the existing representative of an Lp class.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp (hq : q ≠ ∞) (a : Lp E q μ) :
    (∫ x, ‖a x‖ ^ q.toReal ∂μ) = ‖a‖ ^ q.toReal := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q)).ne'
  have he := (Lp.memLp a).eLpNorm_eq_integral_rpow_norm hq0 hq
  rw [Lp.norm_def, he, ENNReal.toReal_ofReal
    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)]
  exact (Real.rpow_inv_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (ENNReal.toReal_pos hq0 hq).ne').symm

/-- The spatial integral at each time is the energy of that exact step class.
-/
private theorem integral_norm_rpow_uniformStepProductProfile_section (hq : q ≠ ∞)
    (a : Fin K → Lp E q μ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (∫ x, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a (x, t)‖ ^ q.toReal ∂μ) =
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t‖ ^ q.toReal :=
  PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp hq (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t)

/-- Product and time energies agree by actual Fubini on these finite fields.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProductProfile [SFinite μ] (hq : q ≠ ∞)
    (a : Fin K → Lp E q μ) :
    (∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a z‖ ^ q.toReal ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q)).ne'
  rw [integral_prod_symm _ ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProductProfile hbt hK a).integrable_norm_rpow hq0 hq)]
  simp_rw [Wiener.Evolution.integral_norm_rpow_uniformStepProductProfile_section hbt hK hq]

/-- The physical cell length is the exact normalization in the product energy.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProductProfile_eq_sum [SFinite μ] (hq : q ≠ ∞)
    (a : Fin K → Lp E q μ) :
    (∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile hbt hK a z‖ ^ q.toReal ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖a k‖ ^ q.toReal := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProductProfile hbt hK hq,
    PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]

end Wiener.Evolution
end
