/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.C1FluxBridge
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.FubiniSupport
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorSpatial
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

/-- The actual nonlinear spatial flux has one graph dual whose time pairing
agrees with the weak space-time integral for each supported smooth tensor. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.source_c1_flux_graph_time_fubini {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    ∃ q : StrongDual ℝ (PParabolic.MixedGraph p hD),
      (∀ v : PParabolic.MixedGraph p hD, q v =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc →
        ∀ (θ : ℝ → ℝ) (_hθ : ContDiff ℝ (⊤ : ℕ∞) θ), tsupport θ ⊆ Ioo a b →
        Integrable (fun y : PParabolic.Space n × ℝ => inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y))
          ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          ∫ y : PParabolic.Space n × ℝ, inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y)
            ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
  obtain ⟨q,hq,hqt⟩ := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.source_c1_flux_dual_bridge p hD hDb f hf
  refine ⟨q,hq,?_⟩
  intro z φ hφ hc hz θ hθ hs hi
  let H : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ
    (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y)
  have hzero : ∀ t ∉ Ioo a b, ∀ x, H (x,t) = 0 := by
    intro t ht x
    have hθ0 : θ t = 0 := by
      by_contra hne
      apply ht (hs ?_)
      exact subset_tsupport θ (show t ∈ Function.support θ from hne)
    dsimp [H]
    rw [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.tensor_test_spatial_gradient φ θ hφ hθ x t, hθ0, zero_smul, inner_zero_right]
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, H (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
          apply integral_congr_ae
          filter_upwards with t
          exact hqt z φ hφ hc hz θ hθ t.val
    _ = _ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_time_fubini_of_support D a b H hi hzero
end Wiener.Resolutivity.Dirichlet
end
