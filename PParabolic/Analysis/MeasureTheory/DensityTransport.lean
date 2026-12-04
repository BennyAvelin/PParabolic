/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Density transport under measurable equivalences. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PParabolic.Analysis

/-- Mapping a density-weighted measure through a measurable equivalence pulls
the density back by the inverse map. -/
theorem map_withDensity_measurableEquiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (ν : Measure α) (f : α → ℝ≥0∞) :
    Measure.map e (ν.withDensity f) =
      (Measure.map e ν).withDensity (fun y => f (e.symm y)) := by
  classical
  refine Measure.ext fun A hA => ?_
  rw [e.map_apply, withDensity_apply _ (e.measurable hA), withDensity_apply _ hA]
  change (∫⁻ x, f x ∂ν.restrict (e ⁻¹' A)) =
    ∫⁻ y, f (e.symm y) ∂(Measure.map e ν).restrict A
  rw [e.restrict_map ν A]
  rw [lintegral_map_equiv (fun y => f (e.symm y)) e]
  simp

end PParabolic.Analysis
