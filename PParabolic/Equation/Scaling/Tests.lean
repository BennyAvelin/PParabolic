/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Actual inverse affine test functions and their space-time derivatives. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Wiener.LocalEnergy.Scaling
variable {n : ℕ}

/-- Normalized cylinders are exactly the inverse images of the physical ones. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ}
    (hT : 0 < T) (D : Set (PParabolic.Space n)) (b c : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T ⁻¹' PParabolic.spaceTimeCylinder D b c =
      PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T) := by
  change (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ×ˢ (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' Ioo b c) = _
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv t0 hT]
  rfl

/-- The literal inverse coordinate formula cancels the forward affine map. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (z : PParabolic.Space n × ℝ) :
    (R⁻¹ • ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z).1-x0),
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z).2-t0)/T) = z := by
  rw [← PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply x0 t0 hR hT]
  exact (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph x0 t0 hR hT).symm_apply_apply z

/-- A normalized compact smooth test produces an actual physical compact smooth test. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (D : Set (PParabolic.Space n)) (b c : ℝ)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)
      ((b-t0)/T) ((c-t0)/T))) :
    PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ ∈ PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph x0 t0 hR hT
  have he : PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ = φ.val ∘ e.symm := by
    funext z
    rw [Function.comp_apply, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rfl
  refine ⟨φ.property.1.comp ?_, ?_, ?_⟩
  · fun_prop
  · rw [he]
    exact φ.property.2.1.comp_homeomorph e.symm
  · rw [he, tsupport_comp_eq_preimage]
    intro z hz
    have hm := φ.property.2.2 hz
    rw [← PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage x0 t0 hT D b c] at hm
    change e (e.symm z) ∈ PParabolic.spaceTimeCylinder D b c at hm
    simpa only [e.apply_symm_apply] using hm

private theorem fderiv_pushedTest (x0 : PParabolic.Space n) (t0 R T : ℝ)
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : PParabolic.Space n × ℝ) :
    fderiv ℝ (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ) z =
      (fderiv ℝ φ (R⁻¹ • (z.1-x0), (z.2-t0)/T)).comp
        ((R⁻¹ • ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
          (T⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)) := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const x0 |>.const_smul R⁻¹
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const t0 |>.const_smul T⁻¹
  have hi := h1.prodMk h2
  have hf := ((hφ.differentiable (by simp))
    (R⁻¹ • (z.1-x0), T⁻¹ * (z.2-t0))).hasFDerivAt.comp z hi
  unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
  simpa only [div_eq_mul_inv, mul_comm T⁻¹, Function.comp_def,
    Pi.smul_apply, smul_eq_mul] using hf.fderiv

/-- The inverse affine time derivative, computed from the joint Frechet derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest (x0 : PParabolic.Space n) (t0 R T : ℝ)
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ) z =
      T⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (R⁻¹ • (z.1-x0), (z.2-t0)/T) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, Wiener.LocalEnergy.Scaling.fderiv_pushedTest x0 t0 R T hφ]
  change (fderiv ℝ φ _) (R⁻¹ • (0 : PParabolic.Space n), T⁻¹ • (1 : ℝ)) = _
  rw [smul_zero, smul_eq_mul, mul_one]
  have he : ((0 : PParabolic.Space n), T⁻¹) = T⁻¹ • ((0 : PParabolic.Space n), (1 : ℝ)) := by
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rw [he, map_smul]
  rfl

/-- Every spatial coordinate acquires exactly the inverse physical radius. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest (x0 : PParabolic.Space n) (t0 R T : ℝ)
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ) z =
      R⁻¹ • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (R⁻¹ • (z.1-x0), (z.2-t0)/T) := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
  rw [Wiener.LocalEnergy.Scaling.fderiv_pushedTest x0 t0 R T hφ]
  apply PiLp.ext
  intro i
  change (fderiv ℝ φ _) ((R⁻¹ • ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
      (T⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) = _
  change (fderiv ℝ φ _) (R⁻¹ • PParabolic.FunctionSpaces.Internal.basisVec i, T⁻¹ • (0 : ℝ)) = _
  rw [smul_zero]
  have he : (R⁻¹ • PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ)) = R⁻¹ • (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ)) := by
    simp only [Prod.smul_mk, smul_zero]
  rw [he, map_smul]
  rfl

end Wiener.LocalEnergy.Scaling
