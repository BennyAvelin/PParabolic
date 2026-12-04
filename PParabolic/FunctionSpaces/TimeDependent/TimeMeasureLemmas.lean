/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import PParabolic.Equation.Weak.Basic.Adapters

/-! Integral and order lemmas for the actual-time subtype measure. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

/-- Integrating over the actual-time subtype gives the oriented integral on
the full source interval. -/
theorem integral_timeMeasure_eq_intervalIntegral {b T : ℝ} (hbt : b < T) (f : ℝ → ℝ) :
    (∫ t : Time b T, f t.val ∂timeMeasure b T) = ∫ x in b..T, f x := by
  calc
    _ = ∫ x in Ioo b T, f x := integral_subtype_comap measurableSet_Ioo f
    _ = ∫ x in b..T, f x := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbt.le]

/-- Continuous functions ordered almost everywhere for the actual-time measure
are ordered at every point of the open time interval. -/
theorem le_of_continuous_of_ae_le_timeMeasure
    {b T : ℝ} (f g : Time b T → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ t ∂timeMeasure b T, f t ≤ g t) :
    ∀ t, f t ≤ g t := by
  have hmax : (fun t => max (f t) (g t)) =ᵐ[
      timeMeasure b T] g := by
    filter_upwards [h] with t ht
    exact max_eq_right ht
  let F : ℝ → ℝ := Function.extend (Subtype.val : Time b T → ℝ) (fun t => max (f t) (g t)) 0
  let G : ℝ → ℝ := Function.extend (Subtype.val : Time b T → ℝ) g 0
  have hFval (t : Time b T) : F t.val = max (f t) (g t) :=
    Subtype.coe_injective.extend_apply (fun t => max (f t) (g t)) 0 t
  have hGval (t : Time b T) : G t.val = g t :=
    Subtype.coe_injective.extend_apply g 0 t
  have hReal : F =ᵐ[volume.restrict (Ioo b T)] G := by
    have hSubtype : ∀ᵐ t ∂timeMeasure b T, F t.val = G t.val := by
      filter_upwards [hmax] with t ht
      rw [hFval, hGval]
      exact ht
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hSubtype
  have hFcont : ContinuousOn F (Ioo b T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : (Ioo b T).domRestrict F = fun t : Time b T => max (f t) (g t) := by
      ext t
      exact hFval t
    rw [hEq]
    exact continuous_max.comp (hf.prodMk hg)
  have hGcont : ContinuousOn G (Ioo b T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : (Ioo b T).domRestrict G = g := by
      ext t
      exact hGval t
    rw [hEq]
    exact hg
  have hEq := Measure.eqOn_open_of_ae_eq hReal isOpen_Ioo hFcont hGcont
  intro t
  have ht := hEq t.property
  rw [hFval t, hGval t] at ht
  exact (max_eq_right_iff).mp ht

end PParabolic.FunctionSpaces.Evolution

end
