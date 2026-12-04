/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Affine transport of the actual spatial distributional-gradient identity. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Wiener.LocalEnergy.Scaling
variable {n : ℕ}

/-- A normalized spatial test in original physical coordinates. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedSpatialTest (x0 : PParabolic.Space n) (R : ℝ) (φ : PParabolic.Space n → ℝ)
    (x : PParabolic.Space n) : ℝ := φ (R⁻¹ • (x-x0))

private theorem inverse_affineSpace_apply (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (y : PParabolic.Space n) : R⁻¹ • (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y - x0) = y := by
  rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

private theorem fderiv_pushedSpatialTest (x0 : PParabolic.Space n) (R : ℝ)
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : PParabolic.Space n) (i : Fin n) :
    fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedSpatialTest x0 R φ) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
      R⁻¹ * fderiv ℝ φ (R⁻¹ • (x-x0)) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  have hi := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x0).const_smul R⁻¹
  have hf := ((hφ.differentiable (by simp)) (R⁻¹ • (x-x0))).hasFDerivAt.comp x hi
  rw [show fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedSpatialTest x0 R φ) x =
    (fderiv ℝ φ (R⁻¹ • (x-x0))).comp (R⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n))
    from hf.fderiv]
  change fderiv ℝ φ _ (R⁻¹ • PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [map_smul, smul_eq_mul]

/-- Affine composition derives the weak gradient from the original distributional identity.
No transformed weak-gradient or integrability premise is used. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.hasWeakGradientOn_scaled {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → Fin n → ℝ}
    (h : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) (x0 : PParabolic.Space n) {R K : ℝ}
    (hR : 0 < R) (hK : 0 < K) :
    PParabolic.FunctionSpaces.HasWeakGradientOn ((fun y => x0 + R • y) ⁻¹' D)
      (fun y => K⁻¹ * u (x0 + R • y))
      (fun y i => (R / K) * g (x0 + R • y) i) := by
  intro i φ hφ hc hs
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR
  let ψ := PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedSpatialTest x0 R φ
  have he : ψ = φ ∘ e.symm := by
    funext x
    rw [Function.comp_apply, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph_symm_apply]
    rfl
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    exact hφ.comp (by fun_prop)
  have hψc : HasCompactSupport ψ := by
    rw [he]
    exact hc.comp_homeomorph e.symm
  have hψs : tsupport ψ ⊆ D := by
    rw [he, tsupport_comp_eq_preimage]
    intro x hx
    have hm := hs hx
    change e (e.symm x) ∈ D at hm
    simpa only [e.apply_symm_apply] using hm
  have hw := h i ψ hψ hψc hψs
  have hv := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 hR D
    (fun x => u x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hg := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 hR D (fun x => g x i * ψ x)
  have hv' : (∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D,
      u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) * (R⁻¹ * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))) =
      (R^n)⁻¹ * ∫ x in D, u x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    convert hv using 1
    congr 1
    funext y
    dsimp only [ψ]
    rw [Wiener.LocalEnergy.Scaling.fderiv_pushedSpatialTest x0 R hφ, Wiener.LocalEnergy.Scaling.inverse_affineSpace_apply x0 hR]
  have hg' : (∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D, g (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) i * φ y) =
      (R^n)⁻¹ * ∫ x in D, g x i * ψ x := by
    convert hg using 1
    congr 1
    funext y
    dsimp only [ψ, PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedSpatialTest]
    rw [Wiener.LocalEnergy.Scaling.inverse_affineSpace_apply x0 hR]
  have hv'' : R⁻¹ * (∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D,
      u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      -(∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D, g (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) i * φ y) := by
    calc
      _ = ∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D,
          u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) * (R⁻¹ * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
        rw [← integral_const_mul]
        congr 1
        funext y
        ring
      _ = _ := by rw [hv', hw, mul_neg, ← hg']
  change (∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D,
    (K⁻¹ * u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y)) * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      -(∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D, ((R/K) * g (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) i) * φ y)
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  have hscaled := congrArg (fun z : ℝ => (R / K) * z) hv''
  have hcoef : (R / K) * R⁻¹ = K⁻¹ := by
    field_simp [hR.ne', hK.ne']
  rw [← mul_assoc, hcoef, mul_neg] at hscaled
  exact hscaled

end Wiener.LocalEnergy.Scaling
