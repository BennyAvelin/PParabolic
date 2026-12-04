/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
public import PParabolic.Analysis.Geometry.ComparisonTopology
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- The spatial gradient used by the bottom graph flux is exactly the weak
bottom barrier gradient at every space-time point. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_spatial_gradient_eq {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (a K L : ℝ) (x : PParabolic.Space n) (t : ℝ) :
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
      (fun y : PParabolic.Space n => K*PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1))) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) (x,t) := by
  let F := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L
  have hf : (fun y : PParabolic.Space n => K*PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1))) =
      (fun y => F (y,a)) := by
    funext y
    simp only [F,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier,sub_self,mul_zero,add_zero]
  have hF := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L
  have hp : HasFDerivAt (fun y : PParabolic.Space n => (y,a))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
  have hcomp := (hF.differentiable (by norm_num) (x,a)).hasFDerivAt.comp x hp
  rw [hf]
  apply PiLp.ext
  intro i
  change (fderiv ℝ (fun y => F (y,a)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) i
  have hd := hcomp.fderiv
  change fderiv ℝ (fun y => F (y,a)) x = _ at hd
  rw [hd]
  change (fderiv ℝ F (x,a)) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
  change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,a) i = _
  rw [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_spatialGradient p x₀ a K L (x,a),
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_spatialGradient p x₀ a K L (x,t)]
end Wiener.Resolutivity.Dirichlet
end
