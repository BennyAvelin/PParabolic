/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Affine change of variables for raw scalar integrals and spatial averages. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener.LocalEnergy.Scaling

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → ℝ) :
    (∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) =
      (R ^ n)⁻¹ * ∫ x in D, f x := by
  have hm := integral_map_equiv (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D))
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR) f
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv] at hm
  rw [← hm, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x0 hR, integral_smul_measure,
    ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr (pow_pos hR n))), smul_eq_mul]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineTime (t0 : ℝ) {T : ℝ} (hT : 0 < T)
    (I : Set ℝ) (f : ℝ → ℝ) :
    (∫ t in PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I, f (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T t)) = T⁻¹ * ∫ t in I, f t := by
  have hm := integral_map_equiv (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv t0 hT) f
  simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv] at hm
  rw [← hm, PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict t0 hT, integral_smul_measure,
    ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr hT)), smul_eq_mul]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (D : Set (PParabolic.Space n)) (I : Set ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ z, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)
      ∂((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I)))) =
      (R ^ n * T)⁻¹ * ∫ z, f z ∂((volume.restrict D).prod (volume.restrict I)) := by
  have hm := integral_map_equiv
    (μ := (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hT) f
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hm
  rw [← hm, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 t0 hR hT, integral_smul_measure,
    ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr (mul_pos (pow_pos hR n) hT))), smul_eq_mul]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.spatial_average_affine {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (r : ℝ) (f : PParabolic.Space n → ℝ) :
    (volume (PParabolic.euclideanBall (n := n) r)).toReal⁻¹ * (∫ x in PParabolic.euclideanBall r, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) =
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r), f x := by
  have hv := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace x0 hR (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR] at hv
  have hv' := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr (pow_pos hR n)))] at hv'
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 hR (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r)) f
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR] at hi
  rw [hv', hi, mul_inv_rev, inv_inv]
  have hpow : R ^ n ≠ 0 := (pow_pos hR n).ne'
  field_simp

/-- Initial mass under the unit-ball normalization for singular smoothing. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_mass_affine {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (K : ℝ) (u0 : PParabolic.Space n → ℝ) :
    (∫ x in PParabolic.euclideanBall (n := n) 1, K⁻¹ * u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) =
      K⁻¹ * (R ^ n)⁻¹ * ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 x := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 hR (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * 1)) u0
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, mul_one] at hi
  rw [integral_const_mul, hi, mul_assoc]

/-- Scalar amplitudes commute with the physical spatial average. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.spatial_average_affine_mul {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (r A : ℝ) (f : PParabolic.Space n → ℝ) :
    (volume (PParabolic.euclideanBall (n := n) r)).toReal⁻¹ *
      (∫ x in PParabolic.euclideanBall r, A * f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) =
      A * ((volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r), f x) := by
  rw [integral_const_mul, ← mul_left_comm A, PParabolic.Equation.Internal.LocalEnergy.Scaling.spatial_average_affine x0 hR]

/-- Scalar spacetime integrals on translated physical cylinders. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime_cylinder {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (r a b : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ z, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) a b) =
      (R ^ n * T)⁻¹ * ∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r)) (t0 + T * a) (t0 + T * b) := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime x0 t0 hR hT
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r)) (Ioo (t0 + T * a) (t0 + T * b)) f
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hT] at hi
  exact hi

end Wiener.LocalEnergy.Scaling
