/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Physical
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Literal source-cylinder slices and monotone nonnegative integral bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution
variable {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}

def _root_.PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (D : Set (PParabolic.Space n)) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    Measure (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :=
  (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
  Measure.prod_mono le_rfl Measure.restrict_le_self

theorem _root_.PParabolic.Regularity.LocalEnergy.Caccioppoli.integral_cylinderSlice_eq_iterated (hb : Bornology.IsBounded D)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    (∫ y, f y ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t) =
      ∫ τ, ∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    infer_instance
  exact integral_prod_symm _ (hf.mono_measure (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le s t))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integral_cylinderSlice_le (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) (h0 : ∀ y, 0 ≤ f y) :
    (∫ y, f y ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t) ≤ ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
  integral_mono_measure (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le s t) (Filter.Eventually.of_forall h0) hf

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_full (hbt : b < T) :
    PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
    apply Set.eq_univ_of_forall
    intro τ
    exact ⟨τ.property.1, τ.property.2.le⟩
  unfold PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
  rw [hs, Measure.restrict_univ]
  rfl

end Wiener.LocalEnergy.Caccioppoli
