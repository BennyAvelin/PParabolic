/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphDensity
public import PParabolic.Equation.Weak.Basic.Definitions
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

/-- The spatial gradient of a smooth tensor uses the same spatial factor. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.tensor_test_spatial_gradient {n : ℕ} (φ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (x : PParabolic.Space n) (t : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y : PParabolic.Space n × ℝ => φ y.1 * θ y.2) (x,t) =
      θ t • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ y.1 * θ y.2) (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
    θ t * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hf : HasFDerivAt (fun y : PParabolic.Space n × ℝ => y.1)
      (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) (x,t) := hasFDerivAt_fst
  have hg : HasFDerivAt (fun y : PParabolic.Space n × ℝ => y.2)
      (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) (x,t) := hasFDerivAt_snd
  have h1 := ((hφ.differentiable (by simp) x).hasFDerivAt.comp (x,t) hf)
  have h2 := ((hθ.differentiable (by simp) t).hasFDerivAt.comp (x,t) hg)
  have hd := (h1.mul h2).fderiv
  change fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ y.1 * θ y.2) (x,t) = _ at hd
  rw [hd]
  simp [ContinuousLinearMap.comp_apply]
end Wiener.Resolutivity.Dirichlet
end
