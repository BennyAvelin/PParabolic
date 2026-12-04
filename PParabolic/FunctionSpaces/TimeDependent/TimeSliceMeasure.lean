/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Measure of an interval cut out of the source time domain. -/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.Topology.Instances.Real.Lemmas
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


@[expose] public section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Evolution

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Evolution.timeMeasure b T (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t) = ENNReal.ofReal (t.val - s.val) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  apply le_antisymm
  · calc
      _ ≤ volume (Ioc s.val t.val) := measure_mono (by
        rintro y ⟨τ, hτ, rfl⟩
        exact hτ)
      _ = _ := Real.volume_Ioc
  · calc
      _ = volume (Ioo s.val t.val) := Real.volume_Ioo.symm
      _ ≤ _ := measure_mono (by
        intro y hy
        refine ⟨⟨y, lt_of_le_of_lt s.property.1 hy.1,
          lt_of_lt_of_le hy.2 t.property.2⟩, ?_, rfl⟩
        exact ⟨hy.1, hy.2.le⟩)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hst : s.val ≤ t.val) : (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t).real univ = t.val - s.val := by
  rw [Measure.real, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, Measure.restrict_apply_univ,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

/-- The full time slice from the initial time to the terminal time is the ambient time measure. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure_initialTime_terminalTime
    {b T : ℝ} (hbt : b < T) :
    PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
  have hslice : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
      (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = Set.univ := by
    ext t
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,
      PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,
      PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,
      mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨t.property.1, t.property.2.le⟩
  rw [hslice, Measure.restrict_univ]

end Wiener.Evolution
end
