/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Geometry
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Finite, nonzero literal physical cylinder measures for both Moser tracks. -/

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Moser

theorem _root_.PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume (PParabolic.euclideanBall (n := n) r) := by
  apply (PParabolic.Analysis.isOpen_euclideanBall r).measure_pos volume
  refine ⟨0, ?_⟩
  simpa only [PParabolic.euclideanBall, Set.mem_ofPred_eq, PParabolic.Analysis.spatialLength_eq_norm,
    PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hr

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top {n : ℕ} (r : ℝ) :
    volume (PParabolic.euclideanBall (n := n) r) < ⊤ :=
  (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top

theorem _root_.PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
  exact (Measure.prod_restrict D (Ioo a b)).trans
    (congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict (D ×ˢ Ioo a b))
      (Measure.volume_eq_prod (PParabolic.Space n) ℝ).symm)

private theorem isFiniteMeasure_ball_cylinder {n : ℕ} (r a b : ℝ) :
    IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r) a b) := by
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) r)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top r).ne
  change IsFiniteMeasure ((volume.restrict (PParabolic.euclideanBall (n := n) r)).prod
    (volume.restrict (Ioo a b)))
  infer_instance

theorem _root_.PParabolic.Regularity.LocalEnergy.Moser.ball_cylinderMeasure_univ_pos {n : ℕ} {r a b : ℝ}
    (hr : 0 < r) (hab : a < b) :
    0 < PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r) a b univ := by
  change 0 < ((volume.restrict (PParabolic.euclideanBall (n := n) r)).prod
    (volume.restrict (Ioo a b))) univ
  rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.mul_pos (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos hr).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

private theorem isOpen_degenerateCylinder {n : ℕ} (r : ℝ) :
    IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder (n := n) r) :=
  (PParabolic.Analysis.isOpen_euclideanBall (1 + r)).prod isOpen_Ioo

private theorem measurableSet_degenerateCylinder {n : ℕ} (r : ℝ) :
    MeasurableSet (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder (n := n) r) :=
  (isOpen_degenerateCylinder r).measurableSet

private theorem isOpen_singularCylinder {n : ℕ} (r : ℝ) :
    IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder (n := n) r) :=
  (PParabolic.Analysis.isOpen_euclideanBall r).prod isOpen_Ioo

private theorem measurableSet_singularCylinder {n : ℕ} (r : ℝ) :
    MeasurableSet (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder (n := n) r) :=
  (isOpen_singularCylinder r).measurableSet

private theorem degenerateMeasure_eq_volume_restrict {n : ℕ} (r : ℝ) :
    PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r = volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder r) :=
  PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict _ _ _

private theorem singularMeasure_eq_volume_restrict {n : ℕ} (r : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r = volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder r) :=
  PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict _ _ _

instance _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.isFiniteMeasure_degenerateMeasure (n : ℕ) (r : ℝ) :
    IsFiniteMeasure (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r) :=
  Wiener.LocalEnergy.Moser.isFiniteMeasure_ball_cylinder (1 + r) ((1 - r) / 2) 1

instance _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.isFiniteMeasure_singularMeasure (n : ℕ) (r : ℝ) :
    IsFiniteMeasure (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r) :=
  Wiener.LocalEnergy.Moser.isFiniteMeasure_ball_cylinder r (1 - r) 1

private theorem degenerateMeasure_univ_lt_top {n : ℕ} (r : ℝ) :
    PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r univ < ⊤ := measure_lt_top _ _

private theorem singularMeasure_univ_lt_top {n : ℕ} (r : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r univ < ⊤ := measure_lt_top _ _

private theorem degenerateMeasure_univ_pos {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    0 < PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r univ :=
  PParabolic.Regularity.LocalEnergy.Moser.ball_cylinderMeasure_univ_pos (by linarith only [hr]) (by linarith only [hr])

private theorem singularMeasure_univ_pos {n : ℕ} {r : ℝ} (hr : 1/2 ≤ r) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r univ :=
  PParabolic.Regularity.LocalEnergy.Moser.ball_cylinderMeasure_univ_pos (by linarith only [hr]) (by linarith only [hr])

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_ne_zero {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r ≠ 0 := by
  intro h
  have hp := Wiener.LocalEnergy.Moser.degenerateMeasure_univ_pos (n := n) hr
  rw [h] at hp
  exact (lt_irrefl 0) hp

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure_ne_zero {n : ℕ} {r : ℝ} (hr : 1/2 ≤ r) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r ≠ 0 := by
  intro h
  have hp := Wiener.LocalEnergy.Moser.singularMeasure_univ_pos (n := n) hr
  rw [h] at hp
  exact (lt_irrefl 0) hp

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r ≤ PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure R := by
  rw [Wiener.LocalEnergy.Moser.degenerateMeasure_eq_volume_restrict, Wiener.LocalEnergy.Moser.degenerateMeasure_eq_volume_restrict]
  exact Measure.restrict_mono_set volume (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder_mono h)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure R := by
  rw [Wiener.LocalEnergy.Moser.singularMeasure_eq_volume_restrict, Wiener.LocalEnergy.Moser.singularMeasure_eq_volume_restrict]
  exact Measure.restrict_mono_set volume (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder_mono h)

end Wiener.LocalEnergy.Moser
