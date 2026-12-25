/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Geometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Exact spatial and spacetime affine Jacobians, including arbitrary restricted sets. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Scaling

private theorem map_affineSpace_volume {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) volume = ENNReal.ofReal ((R ^ n)⁻¹) • volume := by
  change Measure.map ((x0 + ·) ∘ (R • ·)) volume = _
  rw [← Measure.map_map (measurable_const_add x0) (measurable_const_smul R),
    Measure.map_addHaar_smul volume hR.ne', Measure.map_smul _ (measurable_const_add x0).aemeasurable,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]
  simp only [Module.finrank_pi, Fintype.card_fin, abs_of_pos (inv_pos.mpr (pow_pos hR n))]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_volume (t0 : ℝ) {T : ℝ} (hT : 0 < T) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) volume = ENNReal.ofReal T⁻¹ • volume := by
  change Measure.map ((t0 + ·) ∘ (T * ·)) volume = _
  rw [← Measure.map_map (measurable_const_add t0) (measurable_const_mul T),
    Real.map_volume_mul_left hT.ne', Measure.map_smul _ (measurable_const_add t0).aemeasurable, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    abs_of_pos (inv_pos.mpr hT)]

theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (D : Set (PParabolic.Space n)) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) =
      ENNReal.ofReal ((R ^ n)⁻¹) • volume.restrict D := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR).restrict_map volume D
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv] at hm
  rw [← hm, Wiener.LocalEnergy.Scaling.map_affineSpace_volume x0 hR, Measure.restrict_smul]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict (t0 : ℝ) {T : ℝ} (hT : 0 < T) (I : Set ℝ) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I)) =
      ENNReal.ofReal T⁻¹ • volume.restrict I := by
  have hm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv t0 hT).restrict_map volume I
  simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv] at hm
  rw [← hm, PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_volume t0 hT, Measure.restrict_smul]

theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (D : Set (PParabolic.Space n)) (I : Set ℝ) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)
      ((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) =
      ENNReal.ofReal ((R ^ n * T)⁻¹) • ((volume.restrict D).prod (volume.restrict I)) := by
  change Measure.map (Prod.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T)) _ = _
  rw [← Measure.map_prod_map _ _ (PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace x0 R) (PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime t0 T),
    PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x0 hR, PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict t0 hT,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr (pow_pos hR n))), ← mul_inv]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (D : Set (PParabolic.Space n)) :
    volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) = ENNReal.ofReal ((R ^ n)⁻¹) * volume D := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR).map_apply (μ := volume) D
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv] at hm
  rw [← hm, Wiener.LocalEnergy.Scaling.map_affineSpace_volume x0 hR]
  rfl

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (D : Set (PParabolic.Space n)) (P : PParabolic.Space n → Prop) :
    (∀ᵐ x ∂volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D), P (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ↔
      ∀ᵐ x ∂volume.restrict D, P x := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR).measurableEmbedding.ae_map_iff
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) (p := P)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv] at hm
  rw [← hm, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x0 hR]
  exact Measure.ae_ennreal_smul_measure_iff (by positivity)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff (t0 : ℝ) {T : ℝ} (hT : 0 < T)
    (I : Set ℝ) (P : ℝ → Prop) :
    (∀ᵐ t ∂volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I), P (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T t)) ↔
      ∀ᵐ t ∂volume.restrict I, P t := by
  have hm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv t0 hT).measurableEmbedding.ae_map_iff
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I)) (p := P)
  simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv] at hm
  rw [← hm, PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict t0 hT]
  exact Measure.ae_ennreal_smul_measure_iff (by positivity)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (D : Set (PParabolic.Space n)) (I : Set ℝ)
    (P : PParabolic.Space n × ℝ → Prop) :
    (∀ᵐ z ∂((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))), P (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)) ↔
      ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict I)), P z := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hT).measurableEmbedding.ae_map_iff
    (μ := (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) (p := P)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hm
  rw [← hm, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 t0 hR hT]
  exact Measure.ae_ennreal_smul_measure_iff (by positivity)

/-- The exact product Jacobian on the source's physical balls and time intervals. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineSpaceTime_cylinder {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (r a b : ℝ) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) a b) =
      ENNReal.ofReal ((R ^ n * T)⁻¹) •
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r))
          (t0 + T * a) (t0 + T * b) := by
  have hm := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 t0 hR hT
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r)) (Ioo (t0 + T * a) (t0 + T * b))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hT] at hm
  exact hm

/-- Forward transport has the exact factor R^n T, without an assumed preservation law. -/
private theorem map_scaled_affineSpaceTime_cylinder {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (r a b : ℝ) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)
      (ENNReal.ofReal (R ^ n * T) • PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) a b) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R * r))
        (t0 + T * a) (t0 + T * b) := by
  rw [Measure.map_smul _ (PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpaceTime x0 t0 R T).aemeasurable,
    PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineSpaceTime_cylinder x0 t0 hR hT, smul_smul,
    ← ENNReal.ofReal_mul (le_of_lt (mul_pos (pow_pos hR n) hT)),
    mul_inv_cancel₀ (mul_pos (pow_pos hR n) hT).ne', ENNReal.ofReal_one, one_smul]

end Wiener.LocalEnergy.Scaling
