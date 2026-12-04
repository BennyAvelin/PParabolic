/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The actual open time interval and its closed endpoint path domain. -/
module

public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


/-! Time integrals stay on the source interval; no extension beyond it is selected. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Evolution

/-- Interior times of the source interval `(b,T)`. -/
abbrev _root_.PParabolic.FunctionSpaces.Evolution.Time (b T : ℝ) := Set.Ioo b T

/-- The domain of the source continuous H-valued representative. -/
abbrev _root_.PParabolic.FunctionSpaces.Evolution.ClosedTime (b T : ℝ) := Set.Icc b T

/-- Lebesgue measure pulled back to the actual open interval. -/
def _root_.PParabolic.FunctionSpaces.Evolution.timeMeasure (b T : ℝ) : Measure (PParabolic.FunctionSpaces.Evolution.Time b T) :=
  volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)

/-- The pullback is the genuine Lebesgue measure of the corresponding set of times. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply (b T : ℝ) (s : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hs : MeasurableSet s) :
    PParabolic.FunctionSpaces.Evolution.timeMeasure b T s = volume ((Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) '' s) := by
  exact Measure.comap_apply _ Subtype.coe_injective
    (fun _ h => (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image' h)
    volume hs

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ (b T : ℝ) : PParabolic.FunctionSpaces.Evolution.timeMeasure b T Set.univ = volume (Ioo b T) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T Set.univ MeasurableSet.univ]
  simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]

instance _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_finite (b T : ℝ) : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) where
  measure_univ_lt_top := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ]
    exact (Metric.isBounded_Ioo b T).measure_lt_top

/-- The source space-time measure, with spatial coordinate first. -/
def _root_.PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    Measure (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :=
  (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

/-- Literal inclusion of an interior time in the closed interval. -/
def _root_.PParabolic.FunctionSpaces.Evolution.Time.toClosed {b T : ℝ} (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨t.val, t.property.1.le, t.property.2.le⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val {b T : ℝ} (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val = t.val := rfl

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed (b T : ℝ) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
  continuous_subtype_val.subtype_mk _

/-- The initial endpoint, formed from the source nonempty-interval premise. -/
def _root_.PParabolic.FunctionSpaces.Evolution.initialTime {b T : ℝ} (hbt : b < T) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨b, le_rfl, hbt.le⟩

/-- The terminal endpoint, formed from the same source premise. -/
def _root_.PParabolic.FunctionSpaces.Evolution.terminalTime {b T : ℝ} (hbt : b < T) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨T, hbt.le, le_rfl⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val {b T : ℝ} (hbt : b < T) :
    (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val = b := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val {b T : ℝ} (hbt : b < T) :
    (PParabolic.FunctionSpaces.Evolution.terminalTime hbt).val = T := rfl

/-- Actual continuous H-valued paths, including both endpoint values. -/
abbrev _root_.PParabolic.FunctionSpaces.Evolution.HPath {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :=
  ContinuousMap (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (PParabolic.FunctionSpaces.ValueLp D)

/-- The restriction of an H path to the actual interior time carrier. -/
def _root_.PParabolic.FunctionSpaces.Evolution.HPath.interior {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.ValueLp D := u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)

theorem _root_.PParabolic.FunctionSpaces.Evolution.HPath.continuous_interior {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) : Continuous (PParabolic.FunctionSpaces.Evolution.HPath.interior u) :=
  u.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)

/-- The part of `(s,t]` belonging to the source time domain. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeSlice {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
  {τ | s.val < τ.val ∧ τ.val ≤ t.val}

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    MeasurableSet (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t) :=
  measurableSet_Ioc.preimage measurable_subtype_coe

/-- The time measure on a subinterval, without choosing values outside `(b,T)`. -/
def _root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Measure (PParabolic.FunctionSpaces.Evolution.Time b T) :=
  (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)

end Wiener.Evolution
end

noncomputable section
namespace PParabolic.FunctionSpaces.Evolution

/-- A single time endpoint is null for the actual open-interval time measure;
see (manuscript, `lem:e5-superposition`). -/
theorem timeMeasure_preimage_singleton {b T a : ℝ} :
    PParabolic.FunctionSpaces.Evolution.timeMeasure b T {t | t.val = a} = 0 := by
  have hmeas : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val = a} :=
    (isClosed_singleton.preimage continuous_subtype_val).measurableSet
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T _
    hmeas]
  apply le_antisymm
  · calc
      _ ≤ volume ({a} : Set ℝ) := measure_mono (by
        rintro _ ⟨t, ht, rfl⟩
        exact ht)
      _ = 0 := MeasureTheory.NullSingletonClass.measure_singleton a
  · exact bot_le

/-- Continuation time carrier, identified with the open ray `(b, ∞)`. -/
abbrev RayTime (b : ℝ) := {t : ℝ // b < t}

/-- Lebesgue measure pulled back to the continuation time carrier. -/
abbrev rayTimeMeasure (b : ℝ) : Measure (PParabolic.FunctionSpaces.Evolution.RayTime b) :=
  volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)

/-- Lebesgue measure restricted to the open ray `(b, ∞)`. -/
abbrev rayVolume (b : ℝ) : Measure ℝ := volume.restrict (Ioi b)

/-- Lebesgue measure restricted to the open interval `(b, T)`. -/
abbrev intervalVolume (b T : ℝ) : Measure ℝ := volume.restrict (Ioo b T)

end PParabolic.FunctionSpaces.Evolution
end
