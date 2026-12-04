/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorGraphScale
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorSpatial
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

/-- The graph gradient and the classical tensor-test gradient coincide. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_tensor_graph_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hz : z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (t : ℝ) :
    (((θ t • z).val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
      PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y : PParabolic.Space n × ℝ => φ y.1 * θ y.2) (x,t) := by
  filter_upwards [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_smooth_graph_scaled_gradient p hD z φ hφ hc hz (θ t)] with x hx
  rw [hx, PParabolic.Comparison.Internal.Resolutivity.Dirichlet.tensor_test_spatial_gradient φ θ hφ hθ x t]
end Wiener.Resolutivity.Dirichlet
end
