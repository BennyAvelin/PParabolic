/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Equation.Scaling.Integrals
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Literal dilation of the actual source time carriers, measures, and energy paths.
These maps do not assert equation preservation; that is proved separately. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution
variable {c T : ℝ}

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime (hc : 0 < c) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) : PParabolic.FunctionSpaces.Evolution.Time 0 (c * T) :=
  ⟨c * t.val, mul_pos hc t.property.1, mul_lt_mul_of_pos_left t.property.2 hc⟩

private theorem continuous_dilateTime (hc : 0 < c) : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime (T := T) hc) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

private theorem map_dilateTime (hc : 0 < c) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T).map (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc) =
      ENNReal.ofReal c⁻¹ • PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c * T) := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_injective
  rw [Measure.map_map measurable_subtype_coe (continuous_dilateTime hc).measurable,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable]
  change (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T).map ((c * ·) ∘ Subtype.val) = _
  rw [← Measure.map_map (measurable_const_mul c) measurable_subtype_coe]
  simp only [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
  have hpre : (fun x : ℝ => c * x) ⁻¹' Ioo 0 (c * T) = Ioo 0 T := by
    ext x
    simp only [mem_preimage, mem_Ioo, mul_pos_iff_of_pos_left hc,
      mul_lt_mul_iff_of_pos_left hc]
  have hm := PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict 0 hc (Ioo 0 (c*T))
  change Measure.map (fun x : ℝ => 0 + c * x)
    (volume.restrict ((fun x : ℝ => 0 + c * x) ⁻¹' Ioo 0 (c*T))) = _ at hm
  simpa only [zero_add, hpre] using hm


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_dilateTime {X : Type*} [NormedAddCommGroup X] (hc : 0 < c)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) → X} {q : ℝ≥0∞} (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T))) :
    MemLp (fun t => f (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hm : MemLp f q ((PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T).map (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc)) := by
    rw [Wiener.LocalEnergy.Singular.map_dilateTime hc]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (Wiener.LocalEnergy.Singular.continuous_dilateTime hc).measurable.aemeasurable

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.quasiMeasurePreserving_dilateTime (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime (T := T) hc) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T)) := by
  refine ⟨(Wiener.LocalEnergy.Singular.continuous_dilateTime hc).measurable.aemeasurable, ?_⟩
  rw [Wiener.LocalEnergy.Singular.map_dilateTime hc]
  exact Measure.smul_absolutelyContinuous


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.integral_dilateTime (hc : 0 < c) {f : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T))) :
    (∫ t, f (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      c⁻¹ * ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T) := by
  have hfm : AEStronglyMeasurable f ((PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T).map (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc)) := by
    rw [Wiener.LocalEnergy.Singular.map_dilateTime hc]
    exact hf.1.smul_measure _
  rw [← integral_map (Wiener.LocalEnergy.Singular.continuous_dilateTime hc).measurable.aemeasurable hfm,
    Wiener.LocalEnergy.Singular.map_dilateTime hc, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    smul_eq_mul]

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime (hc : 0 < c) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 (c*T) :=
  ⟨c*t.val, mul_nonneg hc.le t.property.1, mul_le_mul_of_nonneg_left t.property.2 hc.le⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.continuous_dilateClosedTime (hc : 0 < c) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime (T := T) hc) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.scaledEnergyPath {n : ℕ} {D : Set (PParabolic.Space n)} (hc : 0 < c)
    (A : ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 (c*T)) : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
  ⟨fun t => A • u (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime hc t),
    (u.continuous.comp (PParabolic.Regularity.Internal.LocalEnergy.Singular.continuous_dilateClosedTime hc)).const_smul A⟩

end Wiener.LocalEnergy.Singular
