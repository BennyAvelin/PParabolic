/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Translation invariance of the full essential lower limit on physical balls. -/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PParabolic.Analysis.LocalEnergy.Singular.Lower

local instance instIsAddHaarMeasureSpaceTimeVolume {n : ℕ} :
    (volume : Measure (Space n × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem essInf_map_measurableEquiv {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [ConditionallyCompleteLattice γ]
    (e : α ≃ᵐ β) (μ : Measure α) (f : β → γ) :
    essInf f (μ.map e) = essInf (f ∘ e) μ := by
  change liminf f (ae (μ.map e)) = liminf (f ∘ e) (ae μ)
  rw [← e.map_ae μ]
  exact Filter.liminf_comp f e (ae μ)

/-- (manuscript, `suff:persistence`) and (arXiv:2610.26466v1, `lem:capacity-time-slice`):
Translating a cylinder and its base point
preserves the full essential lower limit. -/
theorem essLiminf_translate_physicalBall {n : ℕ}
    (x0 : Space n) (R s S : ℝ) (_hR : 0 < R) (_hsS : s < S)
    (v : Space n × ℝ → ℝ)
    (z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) :
    essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R) s S)
      (fun y => v (x0 + y.1, y.2))
      ⟨(z.val.1 - x0, z.val.2), by
        change spatialLength ((z.val.1 - x0) - 0) < R ∧ z.val.2 ∈ Ioo s S
        constructor
        · have hx := z.property.1
          change spatialLength (z.val.1 - x0) < R at hx
          simpa using hx
        · exact z.property.2⟩ =
    essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  classical
  let Qx : Set (Space n × ℝ) :=
    spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S
  let Q0 : Set (Space n × ℝ) :=
    spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R) s S
  let c : Space n × ℝ := (x0, 0)
  let eHome : (Space n × ℝ) ≃ₜ (Space n × ℝ) := Homeomorph.addLeft c
  let e : (Space n × ℝ) ≃ᵐ (Space n × ℝ) := eHome.toMeasurableEquiv
  let z0 : Space n × ℝ := (z.val.1 - x0, z.val.2)
  have hz0 : z0 ∈ Q0 := by
    change spatialLength (z0.1 - 0) < R ∧ z0.2 ∈ Ioo s S
    have hx := z.property.1
    change spatialLength (z.val.1 - x0) < R at hx
    constructor
    · simpa [z0] using hx
    · exact z.property.2
  have hcenter : e z0 = z.val := by
    apply Prod.ext
    · change x0 + (z.val.1 - x0) = z.val.1
      abel
    · change 0 + z.val.2 = z.val.2
      exact zero_add _
  have hpreQ : e ⁻¹' Qx = Q0 := by
    ext y
    rcases y with ⟨x, t⟩
    change e (x, t) ∈ Qx ↔ (x, t) ∈ Q0
    simp [e, eHome, c, Qx, Q0, FunctionSpaces.quantitativePhysicalBall,
      spaceTimeCylinder]
  have hpreBall (r : ℝ) : e ⁻¹' Metric.ball z.val r = Metric.ball z0 r := by
    ext y
    rw [Set.mem_preimage, Metric.mem_ball, Metric.mem_ball]
    rw [← hcenter]
    exact Iff.of_eq (congrArg (fun d : ℝ => d < r)
      ((isometry_add_left c).dist_eq y z0))
  have hQxMeas : MeasurableSet Qx := by
    apply (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R).measurableSet.prod
    exact isOpen_Ioo.measurableSet
  have hQ0Meas : MeasurableSet Q0 := by
    apply (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) R).measurableSet.prod
    exact isOpen_Ioo.measurableSet
  have hmp : volume.map e = (volume : Measure (Space n × ℝ)) := by
    have h := (measurePreserving_add_left (volume : Measure (Space n × ℝ)) c).map_eq
    simpa only [e, eHome, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_addLeft] using h
  rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball,
    Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball]
  apply iSup_congr
  intro r
  apply iSup_congr
  intro hr
  have hpre : e ⁻¹' (Metric.ball z.val r ∩ Qx) = Metric.ball z0 r ∩ Q0 := by
    rw [Set.preimage_inter, hpreBall, hpreQ]
  have hmap :
      ((volume.restrict Q0).restrict (Metric.ball z0 r)).map e =
        (volume.restrict Qx).restrict (Metric.ball z.val r) := by
    rw [Measure.restrict_restrict (Metric.isOpen_ball.measurableSet),
      Measure.restrict_restrict (Metric.isOpen_ball.measurableSet)]
    calc
      (volume.restrict (Metric.ball z0 r ∩ Q0)).map e =
          (volume.restrict (e ⁻¹' (Metric.ball z.val r ∩ Qx))).map e := by rw [hpre]
      _ = (volume.map e).restrict (Metric.ball z.val r ∩ Qx) :=
        (e.restrict_map volume (Metric.ball z.val r ∩ Qx)).symm
      _ = volume.restrict (Metric.ball z.val r ∩ Qx) := by rw [hmp]
  have hinf := essInf_map_measurableEquiv e
    ((volume.restrict Q0).restrict (Metric.ball z0 r)) (fun y => (v y : EReal))
  rw [hmap] at hinf
  have hfun :
      (fun y : Space n × ℝ => (v (e y) : EReal)) =
        (fun y => (v (x0 + y.1, y.2) : EReal)) := by
    funext y
    rcases y with ⟨x, t⟩
    simp [e, eHome, c, Homeomorph.toMeasurableEquiv_coe,
      Homeomorph.coe_addLeft]
  change essInf (fun y => (v y : EReal))
      ((volume.restrict Qx).restrict (Metric.ball z.val r)) =
    essInf (fun y => (v (e y) : EReal))
      ((volume.restrict Q0).restrict (Metric.ball z0 r)) at hinf
  rw [hfun] at hinf
  exact hinf.symm

end PParabolic.Analysis.LocalEnergy.Singular.Lower

end
