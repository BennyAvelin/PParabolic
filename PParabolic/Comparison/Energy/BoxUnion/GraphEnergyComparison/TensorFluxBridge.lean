/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorGradientBridge
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.FluxDual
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

/-- One flux dual has both the source graph action and the classical tensor action. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_tensor_flux_dual_bridge {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ∃ q : StrongDual ℝ (PParabolic.MixedGraph p hD),
      (∀ v : PParabolic.MixedGraph p hD, q v =
        ∫ x, inner ℝ (F x) (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc →
        ∀ (θ : ℝ → ℝ) (_hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (t : ℝ),
        q (θ t • z) = ∫ x, inner ℝ (F x)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y : PParabolic.Space n × ℝ => φ y.1 * θ y.2) (x,t))
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  obtain ⟨q,hq⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_spatial_flux_to_dual p hD F
  refine ⟨q,hq,?_⟩
  intro z φ hφ hc hz θ hθ t
  rw [hq]
  apply integral_congr_ae
  filter_upwards [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_tensor_graph_gradient p hD z φ hφ hc hz θ hθ t] with x hx
  rw [hx]
end Wiener.Resolutivity.Dirichlet
end
