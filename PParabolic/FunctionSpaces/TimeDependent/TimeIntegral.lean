/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Bounded


/-! Integral bridges for the literal open time carrier and its source cells. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Wiener.Evolution

variable {b T : ℝ}

/-- Pullback integration is ordinary Lebesgue integration on the source open interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (f : ℝ → ℝ) :
    (∫ t, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ x in Ioo b T, f x :=
  integral_subtype_comap measurableSet_Ioo f

/-- A source cell integral is the real interval integral; the excluded terminal point is null. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val)
    (f : ℝ → ℝ) :
    (∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, f x := by
  change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  have hi : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => f τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator f τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val)
      (g := f) (x := τ) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  rw [hi, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp, setIntegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)] with x hx
  apply propext
  change (x ∈ Ioo b T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  have hx' : x ∈ Ioo s.val t.val ↔ x ∈ Ioc s.val t.val := Iff.of_eq hx
  constructor
  · exact And.right
  · intro h
    have h' := hx'.mpr h
    exact ⟨⟨lt_of_le_of_lt s.property.1 h'.1,
      lt_of_lt_of_le h'.2 t.property.2⟩, h⟩

/-- Integrable functions split over the literal finite source cells. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice {K : ℕ} (hbt : b < T) (hK : 0 < K)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∑ k : Fin K,
      ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
  have h := integral_iUnion_fintype
    (fun k : Fin K => PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ))
    (PParabolic.FunctionSpaces.Internal.Evolution.pairwiseDisjoint_uniformTime_cell hbt hK)
    (fun _ => hf.integrableOn)
  rw [PParabolic.FunctionSpaces.Internal.Evolution.iUnion_uniformTime_cell hbt hK, setIntegral_univ] at h
  exact h

/-- A continuous scalar function on the closed source interval is integrable on its interior. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed (f : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ)
    (hf : Continuous f) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact (integrable_const C).mono'
    (hf.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

end Wiener.Evolution
end

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Evolution

/-- The real-line integral of a function vanishing off the open time interval equals its time-subtype integral. -/
theorem integral_eq_integral_timeMeasure_of_eq_zero_off_Ioo {b T : ℝ}
    (g : ℝ → ℝ) (hg : ∀ x, x ∉ Ioo b T → g x = 0) :
    (∫ x, g x) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  calc
    _ = ∫ x in Ioo b T, g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = _ := (integral_subtype_comap measurableSet_Ioo g).symm

/-- An almost-everywhere predicate on the time subtype holds for almost every real time in the open interval. -/
theorem ae_mem_Ioo_imp_of_ae_timeMeasure {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

end PParabolic.FunctionSpaces.Internal.Evolution

namespace PParabolic.FunctionSpaces.Evolution

/-- A predicate holding almost everywhere for real volume holds almost everywhere for the time-subtype measure. -/
theorem ae_timeMeasure_of_ae_volume {a c : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : Time a c ∂timeMeasure a c, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo a c), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

end PParabolic.FunctionSpaces.Evolution

end
