/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- Classical integration by parts for a C¹ coefficient and a supported smooth test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_supported_smooth_ibp {n : ℕ} {D : Set (PParabolic.Space n)} (i : Fin n)
    (B φ : PParabolic.Space n → ℝ) (hB : ContDiff ℝ 1 B)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    (∫ x, B x * (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) i ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      ∫ x, (fderiv ℝ B x) (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x ∂PParabolic.FunctionSpaces.spatialMeasure D = 0 := by
  have hdB : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hB' : Continuous (fun x => (fderiv ℝ B x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hB.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφ' : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := (hB'.mul hφ.continuous).integrable_of_hasCompactSupport
    hc.mul_left (μ := volume)
  have h2 := (hB.continuous.mul hφ').integrable_of_hasCompactSupport
    ((hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left) (μ := volume)
  have h3 := (hB.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
    hc.mul_left (μ := volume)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => hdB x) (fun x _ => hdφ x)
  have hz1 : ∀ x, x ∉ D → B x * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h)),zero_apply,mul_zero]
  have hz2 : ∀ x, x ∉ D → (fderiv ℝ B x) (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]
  have he' : (∫ x in D, B x * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      -(∫ x in D, (fderiv ℝ B x) (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
    exact he
  change (∫ x in D, B x * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) +
    (∫ x in D, (fderiv ℝ B x) (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x) = 0
  rw [he']
  exact neg_add_cancel _
end Wiener.Resolutivity.Obstacle
end
