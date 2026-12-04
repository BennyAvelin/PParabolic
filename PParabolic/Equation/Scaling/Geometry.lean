/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Equation.Weak.Basic.Definitions
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Literal affine maps on the physical coordinate space and their Euclidean ball geometry. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Scaling

def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpace {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) (x : PParabolic.Space n) : PParabolic.Space n :=
  x0 + R • x

def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineTime (t0 T t : ℝ) : ℝ := t0 + T * t

def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime {n : ℕ} (x0 : PParabolic.Space n) (t0 R T : ℝ)
    (z : PParabolic.Space n × ℝ) : PParabolic.Space n × ℝ :=
  (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z.1, PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T z.2)

def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    PParabolic.Space n ≃ₜ PParabolic.Space n :=
  (Homeomorph.smul (Units.mk0 R hR.ne')).trans (Homeomorph.addLeft x0)

def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph (t0 : ℝ) {T : ℝ} (hT : 0 < T) : ℝ ≃ₜ ℝ :=
  (Homeomorph.smul (Units.mk0 T hT.ne')).trans (Homeomorph.addLeft t0)

def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) :=
  (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).prodCongr (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph t0 hT)

def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    PParabolic.Space n ≃ᵐ PParabolic.Space n := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).toMeasurableEquiv

def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv (t0 : ℝ) {T : ℝ} (hT : 0 < T) : ℝ ≃ᵐ ℝ :=
  (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph t0 hT).toMeasurableEquiv

def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : (PParabolic.Space n × ℝ) ≃ᵐ (PParabolic.Space n × ℝ) :=
  (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph x0 t0 hR hT).toMeasurableEquiv

@[simp] theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    ⇑(PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR) = PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R := rfl
@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeHomeomorph (t0 : ℝ) {T : ℝ} (hT : 0 < T) :
    ⇑(PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph t0 hT) = PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T := rfl
@[simp] theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeHomeomorph {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ⇑(PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph x0 t0 hR hT) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T := rfl
@[simp] theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    ⇑(PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR) = PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R := rfl
@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv (t0 : ℝ) {T : ℝ} (hT : 0 < T) :
    ⇑(PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv t0 hT) = PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T := rfl
@[simp] theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ⇑(PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hT) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T := rfl

@[simp] theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph_symm_apply {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (x : PParabolic.Space n) :
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).symm x = R⁻¹ • (x - x0) := by
  change R⁻¹ • (-x0 + x) = _
  rw [add_comm, ← sub_eq_add_neg]
@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply (t0 : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph t0 hT).symm t = (t - t0) / T := by
  change T⁻¹ * (-t0 + t) = _
  rw [div_eq_mul_inv, sub_eq_add_neg]
  ring
@[simp] theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (z : PParabolic.Space n × ℝ) :
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph x0 t0 hR hT).symm z =
      (R⁻¹ • (z.1 - x0), (z.2 - t0) / T) := by
  change ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).symm z.1,
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph t0 hT).symm z.2) = _
  rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph_symm_apply, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply]

theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) :
    Measurable (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) :=
  measurable_const.add (measurable_const_smul R)
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime (t0 T : ℝ) : Measurable (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) :=
  measurable_const.add (measurable_const_mul T)
theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpaceTime {n : ℕ} (x0 : PParabolic.Space n) (t0 R T : ℝ) :
    Measurable (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T) :=
  ((PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace x0 R).comp measurable_fst).prodMk
    ((PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime t0 T).comp measurable_snd)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (r : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r) = PParabolic.euclideanBall r := by
  ext x
  change PParabolic.spatialLength (x0 + R • x - x0) < R * r ↔ PParabolic.spatialLength x < r
  rw [add_sub_cancel_left, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  change ‖(PParabolic.HilbertVec.ofVecL n) (R • x)‖ < R * r ↔ _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_lt_mul_iff_right₀ hR

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo (t0 : ℝ) {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' Ioo (t0 + T * a) (t0 + T * b) = Ioo a b := by
  ext t
  change t0 + T * a < t0 + T * t ∧ t0 + T * t < t0 + T * b ↔ _
  simp only [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hT, mem_Ioo]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv (t0 : ℝ) {T : ℝ} (hT : 0 < T) (b c : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' Ioo b c = Ioo ((b - t0) / T) ((c - t0) / T) := by
  have hb : t0 + T * ((b - t0) / T) = b := by field_simp; ring
  have hc : t0 + T * ((c - t0) / T) = c := by field_simp; ring
  simpa only [hb, hc] using
    PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hT ((b - t0) / T) ((c - t0) / T)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpaceTime_preimage_cylinder {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (r a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T ⁻¹'
      PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r)) (t0 + T * a) (t0 + T * b) =
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall r) a b := by
  change (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r)) ×ˢ
    (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' Ioo (t0 + T * a) (t0 + T * b)) = _
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hT]
  rfl

end Wiener.LocalEnergy.Scaling
