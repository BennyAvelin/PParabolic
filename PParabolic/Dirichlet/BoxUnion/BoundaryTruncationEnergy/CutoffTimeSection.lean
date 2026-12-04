/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffTranslation
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The spatial gradient of a time section is the spatial part of the full derivative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_spatial_gradient_time_section {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (t : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t)) x =
      PParabolic.HilbertVec.ofVecL n (fun i => fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => φ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
    fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hm : HasFDerivAt (fun y : PParabolic.Space n => (y,t))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hd := (hφ.differentiable (by simp) (x,t)).hasFDerivAt.comp x hm
  have he := congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) hd.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using he

/-- Uniform first-order bounds for two actual spatial sections and their gradients. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_time_section_difference_bounds {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x t h,
      ‖φ (x,t) - φ (x,t+h)‖ ≤ A * |h| ∧
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t)) x -
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t+h)) x‖ ≤ B * |h| := by
  obtain ⟨A,hA,_⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_time_translation_bounds φ hφ hcφ
  obtain ⟨B,hB,hBs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_spatial_gradient_time_translation_bound φ hφ hcφ
  refine ⟨A,B,A.coe_nonneg,hB,?_⟩
  intro x t h
  constructor
  · simpa only [norm_sub_rev] using hA x t h
  · rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_spatial_gradient_time_section φ hφ t x,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_spatial_gradient_time_section φ hφ (t+h) x, norm_sub_rev]
    exact hBs x t h

end Wiener.Resolutivity.Dirichlet
end
