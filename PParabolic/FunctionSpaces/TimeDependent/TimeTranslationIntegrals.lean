/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Exact original-time transport and the overlap estimate for moving time slices. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Evolution
variable {b T ρ : ℝ}

/-- Literal inclusion of a shortened source interval. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 (sub_le_self T hρ)⟩

/-- Literal positive time shift from the shortened source interval. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val + ρ, lt_of_lt_of_le t.property.1 (le_add_of_nonneg_right hρ),
    by linarith only [t.property.2]⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict_val (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
    (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t).val = t.val := rfl
@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift_val (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
    (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t).val = t.val + ρ := rfl

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict (hρ : 0 ≤ ρ) :
    Continuous (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict (b := b) (T := T) hρ) :=
  continuous_subtype_val.subtype_mk _
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift (hρ : 0 ≤ ρ) :
    Continuous (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift (b := b) (T := T) hρ) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

private theorem map_timeMeasure_le_of_val_add {a c : ℝ}
    (F : PParabolic.FunctionSpaces.Evolution.Time b a → PParabolic.FunctionSpaces.Evolution.Time b T) (hF : Measurable F)
    (hval : ∀ t, (F t).val = t.val + c) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b a).map F ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hF hs, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.preimage hF),
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ hs]
  calc
    volume (Subtype.val '' (F ⁻¹' s)) ≤
        volume ((fun x : ℝ => x + c) ⁻¹' (Subtype.val '' s)) := by
      apply measure_mono
      rintro x ⟨t, ht, rfl⟩
      exact ⟨F t, ht, hval t⟩
    _ = volume (Subtype.val '' s) := measure_preimage_add_right volume c _

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeRestrict_le (hρ : 0 ≤ ρ) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)).map (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
  Wiener.Evolution.map_timeMeasure_le_of_val_add _ (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict hρ).measurable
    (fun _ => (add_zero _).symm)
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeShift_le (hρ : 0 ≤ ρ) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)).map (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
  Wiener.Evolution.map_timeMeasure_le_of_val_add _ (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift hρ).measurable (fun _ => rfl)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeRestrict {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hρ : 0 ≤ ρ) :
    Integrable (fun t => f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) :=
  (hf.mono_measure (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeRestrict_le hρ)).comp_measurable
    (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict hρ).measurable

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_eulerTimeShift {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hρ : 0 ≤ ρ) :
    Integrable (fun t => f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) :=
  (hf.mono_measure (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeShift_le hρ)).comp_measurable
    (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift hρ).measurable

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_eulerTimeRestrict_le {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (h0 : ∀ t, 0 ≤ f t) (hρ : 0 ≤ ρ) :
    (∫ t, f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤
      ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [← integral_map (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict hρ).measurable.aemeasurable
    (hf.mono_measure (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeRestrict_le hρ)).aestronglyMeasurable]
  exact integral_mono_measure (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeRestrict_le hρ) (Eventually.of_forall h0) hf

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_eulerTimeShift_le {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (h0 : ∀ t, 0 ≤ f t) (hρ : 0 ≤ ρ) :
    (∫ t, f (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤
      ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [← integral_map (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift hρ).measurable.aemeasurable
    (hf.mono_measure (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeShift_le hρ)).aestronglyMeasurable]
  exact integral_mono_measure (PParabolic.FunctionSpaces.Internal.Evolution.map_eulerTimeShift_le hρ) (Eventually.of_forall h0) hf

private theorem measurableSet_overlap (τ : PParabolic.FunctionSpaces.Evolution.Time b T) :
    MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) | t.val < τ.val ∧ τ.val ≤ t.val + ρ} :=
  (measurableSet_lt measurable_subtype_coe measurable_const).inter
    (measurableSet_le measurable_const (measurable_subtype_coe.add measurable_const))

/-- A derivative time lies in moving windows for a set of starting times of length at most rho. -/
private theorem time_overlap_measure_le (hρ : 0 ≤ ρ) (τ : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)).real
      {t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) | t.val < τ.val ∧ τ.val ≤ t.val + ρ} ≤ ρ := by
  rw [Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (measurableSet_overlap τ)]
  have hs : Subtype.val '' {t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) | t.val < τ.val ∧ τ.val ≤ t.val + ρ} ⊆
      Ico (τ.val - ρ) τ.val := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨by linarith only [ht.2], ht.1⟩
  calc
    (volume (Subtype.val '' {t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) | t.val < τ.val ∧ τ.val ≤ t.val + ρ})).toReal ≤
        (volume (Ico (τ.val - ρ) τ.val)).toReal :=
      ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono hs)
    _ = ρ := by rw [Real.volume_Ico, sub_sub_cancel, ENNReal.toReal_ofReal hρ]

/-- The moving-slice integral is integrable, without any pointwise bound on the derivative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_moving_timeSlice {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hρ : 0 ≤ ρ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) => ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) := by
  let S : Set (PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {z | z.1.val < z.2.val ∧ z.2.val ≤ z.1.val + ρ}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
      (measurable_subtype_coe.comp measurable_snd)).inter
      (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
        ((measurable_subtype_coe.comp measurable_fst).add measurable_const))
  have hi := (hf.comp_snd (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ))).indicator hS
  have heq (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
      (∫ τ, S.indicator (fun z => f z.2) (t, τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, ← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
    rfl
  simpa only [Function.comp_def, heq] using hi.integral_prod_left

/-- Fubini and the literal overlap length give the exact factor rho. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_moving_timeSlice_le {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (h0 : ∀ t, 0 ≤ f t) (hρ : 0 ≤ ρ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ ρ * ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let S : Set (PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {z | z.1.val < z.2.val ∧ z.2.val ≤ z.1.val + ρ}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
      (measurable_subtype_coe.comp measurable_snd)).inter
      (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
        ((measurable_subtype_coe.comp measurable_fst).add measurable_const))
  have hi := (hf.comp_snd (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ))).indicator hS
  have heq (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
      (∫ τ, S.indicator (fun z => f z.2) (t, τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, ← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
    rfl
  rw [show (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) => ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t))) =
      (fun t => ∫ τ, S.indicator (fun z => f z.2) (t, τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) from (funext heq).symm,
    integral_integral_swap (f := fun t τ => S.indicator (fun z => f z.2) (t, τ)) hi, ← integral_const_mul]
  apply integral_mono hi.integral_prod_right (hf.const_mul ρ)
  intro τ
  change (∫ t, ({t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) | t.val < τ.val ∧ τ.val ≤ t.val + ρ}).indicator
    (fun _ => f τ) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ _
  rw [integral_indicator_const _ (Wiener.Evolution.measurableSet_overlap τ), smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Wiener.Evolution.time_overlap_measure_le hρ τ) (h0 τ)

end Wiener.Evolution
end
