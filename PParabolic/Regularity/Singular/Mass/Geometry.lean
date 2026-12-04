/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Regularity.Caccioppoli.Slices
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Annular zero-mass balls and physical cylinder volume for singular mass loss. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution Caccioppoli

theorem _root_.PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x+y) ≤ PParabolic.spatialLength x+PParabolic.spatialLength y := by
  simp only [PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n (x+y)‖ ≤ ‖PParabolic.HilbertVec.ofVecL n x‖+‖PParabolic.HilbertVec.ofVecL n y‖
  rw [map_add]
  exact norm_add_le _ _

/-- Each annular center has a radius `R/2` ball contained in `B_{6R}` and
disjoint from `B_R`, so supported initial data vanish on that ball. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_ball_geometry {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x0 : PParabolic.Space n} (hx0 : 3*R < PParabolic.spatialLength x0 ∧ PParabolic.spatialLength x0 < 9*R/2) :
    PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R/2) ⊆ PParabolic.euclideanBall (6*R) ∩ (PParabolic.euclideanBall R)ᶜ := by
  intro x hx
  have hx' : PParabolic.spatialLength (x-x0) < R/2 := hx
  have hu := PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le (x-x0) x0
  rw [sub_add_cancel] at hu
  have hl := PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le (x0-x) x
  rw [sub_add_cancel] at hl
  have hsym : PParabolic.spatialLength (x0-x) = PParabolic.spatialLength (x-x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm]
    have he : PParabolic.HilbertVec.ofVec (x0-x) = -PParabolic.HilbertVec.ofVec (x-x0) := by
      change PParabolic.HilbertVec.ofVecL n (x0-x) = -PParabolic.HilbertVec.ofVecL n (x-x0)
      rw [← map_neg,neg_sub]
    rw [he,norm_neg]
  rw [hsym] at hl
  constructor
  · change PParabolic.spatialLength x < 6*R
    linarith only [hu,hx',hx0.2,hR]
  · intro hxin
    change PParabolic.spatialLength x < R at hxin
    linarith only [hl,hx',hx0.1,hxin,hR]

/-- Supported initial data vanish on every smoothing ball in the annulus,
without an additional zero-mass trace or local estimate hypothesis. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_ball_initial_mass_zero {n : ℕ} {R : ℝ} (hR : 0 < R)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
    (hsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      x ∉ PParabolic.euclideanBall R → u0 x = 0)
    {x0 : PParabolic.Space n} (hx0 : 3*R < PParabolic.spatialLength x0 ∧ PParabolic.spatialLength x0 < 9*R/2) :
    (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R/2), u0 x) = 0 := by
  have hgeo := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_ball_geometry hR hx0
  have hs : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R/2) ⊆ PParabolic.euclideanBall (6*R) :=
    fun _ hx => (hgeo hx).1
  apply integral_eq_zero_of_ae
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hsupport,
    ae_restrict_mem (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (R/2)).measurableSet] with x hx hxin
  exact hx (hgeo hxin).2

/-- A coordinate cube gives the exact structural radius scaling of the
ambient ball volume. Its coefficient depends only on n. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_ball_volume_le (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))).real univ ≤
      (12:ℝ)^n * R^(n:ℝ) := by
  have hv := PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_le (n := n) (0 : PParabolic.Space n)
    (mul_pos (by norm_num : (0:ℝ)<6) hR)
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hv
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  simp only [Measure.real,PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_apply_univ]
  calc
    _ ≤ (2*(6*R))^n := hr
    _ = _ := by rw [show 2*(6*R) = 12*R by ring,mul_pow,Real.rpow_natCast]

/-- Assuming `hst`, the cylinder measure is bounded by the time interval length
times the spatial volume, with the stated radius and time dependence. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_cylinder_slice_volume_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (n := n) (6*R)) s t).real univ ≤
      (12:ℝ)^n * R^(n:ℝ) * (t.val-s.val) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    infer_instance
  have he : (PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (n := n) (6*R)) s t).real univ =
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))).real univ * (t.val-s.val) := by
    rw [PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure,Measure.real,← univ_prod_univ,Measure.prod_prod,
      ENNReal.toReal_mul]
    change (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))).real univ *
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t).real univ = _
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s t hst]
  rw [he]
  exact mul_le_mul_of_nonneg_right (PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_ball_volume_le n hR) (sub_nonneg.mpr hst)

end Wiener.LocalEnergy.Singular
