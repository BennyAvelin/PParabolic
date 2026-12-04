/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.FluxCompactFubini
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers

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
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottom_barrier_flux_graph_time_fubini {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (x₀ : PParabolic.Space n) (K L : ℝ) :
    let f : PParabolic.Space n → ℝ := fun x => K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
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
  let f : PParabolic.Space n → ℝ := fun x => K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
  have hf : ContDiff ℝ 1 f := by
    have hb := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L
    have hi : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x,a)) := contDiff_id.prodMk contDiff_const
    have hh := hb.comp hi
    simpa only [f, Function.comp_def, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, sub_self, mul_zero, add_zero] using hh
  exact PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.source_c1_flux_graph_time_fubini_compact p hD hDb f hf a b
end Wiener.Resolutivity.Dirichlet
end
