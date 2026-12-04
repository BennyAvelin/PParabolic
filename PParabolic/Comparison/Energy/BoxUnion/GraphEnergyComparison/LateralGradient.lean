/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Evolution.PositivePartEnergyComparison
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.OrderConsumer
public import PParabolic.Equation.ExplicitSolutions.TimeKink
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullLift
public import PParabolic.Existence.Reaction.JointEnergyIdentity
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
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

/-- The lateral graph flux uses the same smooth spatial gradient as the
identified weak supersolution gradient, including additive shifts. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_barrier_spatial_gradient_eq {n : ℕ} (B : PParabolic.Space n → ℝ)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (c ε A : ℝ) (x : PParabolic.Space n) :
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (fun y : PParabolic.Space n => c+ε+A*B y) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  have h := ((hB.differentiable (by simp) x).hasFDerivAt.const_mul A).const_add (c+ε)
  have hd := h.fderiv
  change fderiv ℝ (fun y : PParabolic.Space n => c+ε+A*B y) x = _ at hd
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y : PParabolic.Space n => c+ε+A*B y) x (PParabolic.FunctionSpaces.Internal.basisVec i) = A * fderiv ℝ B x (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [hd]
  rfl
end Wiener.Resolutivity.Dirichlet
end
