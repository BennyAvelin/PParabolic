/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.C1FluxFubini
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.FluxIntegrable
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.FubiniSupport
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorSpatial
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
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
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.source_c1_flux_graph_time_fubini_compact {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    ∃ q : StrongDual ℝ (PParabolic.MixedGraph p hD),
      (∀ v : PParabolic.MixedGraph p hD, q v =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc →
        ∀ (θ : ℝ → ℝ) (_hθ : ContDiff ℝ (⊤ : ℕ∞) θ), HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          ∫ y : PParabolic.Space n × ℝ, inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y)
            ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
  obtain ⟨q,hq,hqt⟩ := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.source_c1_flux_graph_time_fubini p hD hDb f hf a b
  refine ⟨q,hq,?_⟩
  intro z φ hφ hc hz θ hθ hcθ hs
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => φ y.1 * θ y.2
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hφ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcψ : HasCompactSupport ψ :=
    (hc.prod hcθ).of_isClosed_subset (isClosed_tsupport _)
      (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ)
  have hi := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_c1_flux_compact_test_integrable p D f hf ψ hψ hcψ
  exact hqt z φ hφ hc hz θ hθ hs hi
end Wiener.Resolutivity.Dirichlet
end
