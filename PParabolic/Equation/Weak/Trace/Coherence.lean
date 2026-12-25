/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.WeightedEnergy
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Raw representative identification and coherence on overlapping interior
windows, including their endpoints. Paths are compared through the common raw
value; arbitrary exceptional raw slices are never identified without evidence. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {D : Set (PParabolic.Space n)} {b T a c : ℝ}

def _root_.PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion (hba : b ≤ a) (hcT : c ≤ T) (t : PParabolic.FunctionSpaces.Evolution.Time a c) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val, hba.trans_lt t.property.1, t.property.2.trans_le hcT⟩

def _root_.PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion (hba : b ≤ a) (hcT : c ≤ T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨t.val, hba.trans t.property.1, t.property.2.trans hcT⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion (hba : b ≤ a) (hcT : c ≤ T) :
    Continuous (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT) :=
  continuous_subtype_val.subtype_mk _

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion (hba : b ≤ a) (hcT : c ≤ T) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a c).map (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT) =
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Ioo a c} := by
  have hS : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Ioo a c} :=
    measurableSet_Ioo.preimage measurable_subtype_coe
  ext s hs
  rw [Measure.map_apply (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable hs,
    Measure.restrict_apply hs,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.preimage (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable),
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.inter hS)]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT t, ⟨ht, t.property⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hta⟩, rfl⟩
    exact ⟨⟨t.val, hta⟩, ht, rfl⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (hba : b ≤ a) (hcT : c ≤ T) :
    MeasureTheory.QuasiMeasurePreserving (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable.aemeasurable,
    Measure.absolutelyContinuous_of_le (by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion]
      exact Measure.restrict_le_self)⟩

/-- Restriction retains the original endpoint values. -/
def _root_.PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hba : b ≤ a) (hcT : c ≤ T) : PParabolic.FunctionSpaces.Evolution.HPath D a c :=
  ⟨fun t => P (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hba hcT t),
    P.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

/-- Two continuous paths sharing one raw representative agree at every closed
slice. This includes exceptional raw times only through the constructed path. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw (hac : a < c) (P Q : PParabolic.FunctionSpaces.Evolution.HPath D a c)
    {R : PParabolic.Space n × ℝ → ℝ}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val))
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val)) : P = Q := by
  apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hac
  filter_upwards [hP, hQ] with t htP htQ
  exact Lp.ext (htP.trans htQ.symm)

/-- The local path selected on a longer interval agrees with any path selected
from the same raw data on a shorter interval, including the shorter endpoints. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw (hac : a < c) (hba : b ≤ a) (hcT : c ≤ T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath D a c) {R : PParabolic.Space n × ℝ → ℝ}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val))
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val)) :
    PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hba hcT = Q := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hac _ Q _ hQ
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hba hcT).ae hP

/-- Two independently selected windows agree on every common closed
subinterval, including its endpoints. -/
private theorem restrictPaths_eq_on_overlap {d e : ℝ} (hac : a < c)
    (hba : b ≤ a) (hcT : c ≤ T) (hda : d ≤ a) (hce : c ≤ e)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath D d e) {R : PParabolic.Space n × ℝ → ℝ}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val))
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d e,
      (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val)) :
    PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hba hcT = PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath Q hda hce := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw (R := R) hac
  · exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hba hcT).ae hP
  · exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hda hce).ae hQ

/-- A further bounded spatial cutoff applied to a produced H path remains an
actual continuous H path, and retains its literal raw value. -/
private def weightedPath (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (r : PParabolic.Space n → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) : PParabolic.FunctionSpaces.Evolution.HPath D a c :=
  ⟨fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul r hr hr0 hr1 (P t),
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul r hr hr0 hr1).continuous.comp P.continuous⟩

private theorem weightedPath_raw (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (r : PParabolic.Space n → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) {R : PParabolic.Space n × ℝ → ℝ}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((weightedPath P r hr hr0 hr1).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => r x * R (x,t.val) := by
  filter_upwards [hP] with t ht
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.coeFn_weightedMul r hr hr0 hr1 (P.interior t), ht] with x hx hRx
  change (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul r hr hr0 hr1 (P.interior t)) x = _
  rw [hx, hRx]

/-- Different outer spatial cutoffs give the same local trace after a common
cutoff on the region where their products agree. -/
private theorem weightedPaths_eq_of_cutoff_agreement (hac : a < c) (P Q : PParabolic.FunctionSpaces.Evolution.HPath D a c)
    (r : PParabolic.Space n → ℝ) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1)
    {V : PParabolic.Space n × ℝ → ℝ} {q₁ q₂ : PParabolic.Space n → ℝ}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q₁ x * V (x,t.val))
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q₂ x * V (x,t.val))
    (hq : ∀ x, r x * q₁ x = r x * q₂ x) :
    weightedPath P r hr hr0 hr1 = weightedPath Q r hr hr0 hr1 := by
  have hPw := weightedPath_raw (R := fun y => q₁ y.1 * V y) P r hr hr0 hr1 hP
  have hQw := weightedPath_raw (R := fun y => q₂ y.1 * V y) Q r hr hr0 hr1 hQ
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw (R := fun y => r y.1 * (q₁ y.1 * V y)) hac
    (weightedPath P r hr hr0 hr1) (weightedPath Q r hr hr0 hr1) hPw
  filter_upwards [hQw] with t ht
  filter_upwards [ht] with x hx
  rw [hx, ← mul_assoc, ← hq, mul_assoc]

end Wiener.LocalEnergy.Weak.Trace
end
