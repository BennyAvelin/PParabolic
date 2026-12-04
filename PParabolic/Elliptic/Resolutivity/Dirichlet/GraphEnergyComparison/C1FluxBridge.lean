/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorFluxBridge
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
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

/-- A C¹ spatial lift has its actual nonlinear flux as a graph dual, with
its action on every smooth tensor identified pointwise in time. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.source_c1_flux_dual_bridge {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ q : StrongDual ℝ (PParabolic.MixedGraph p hD),
      (∀ v : PParabolic.MixedGraph p hD, q v =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc →
        ∀ (θ : ℝ → ℝ) (_hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (t : ℝ),
        q (θ t • z) = ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y : PParabolic.Space n × ℝ => φ y.1 * θ y.2) (x,t))
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let F := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p hD
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb f hf)
  have hF : (F.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p hD
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb f hf)
  have hflux : (PParabolic.Equation.Internal.pFluxLp p F.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p F.val.snd, hF] with x hx hx'
    rw [hx,hx']
  obtain ⟨q,hq,hqt⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_tensor_flux_dual_bridge p hD (PParabolic.Equation.Internal.pFluxLp p F.val.snd)
  refine ⟨q,?_,?_⟩
  · intro v
    rw [hq v]
    apply integral_congr_ae
    filter_upwards [hflux] with x hx
    rw [hx]
  · intro z φ hφ hc hz θ hθ t
    rw [hqt z φ hφ hc hz θ hθ t]
    apply integral_congr_ae
    filter_upwards [hflux] with x hx
    rw [hx]
end Wiener.Resolutivity.Dirichlet
end
