/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BottomGraphTensor
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.SuperExtension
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
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphAllGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphAllGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphAllDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphAllDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_graph_all_tests (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b) (x₀ : PParabolic.Space n) (K L : ℝ)
    (hK : 0 ≤ K) (hL : (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L)
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (htime : ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ y, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun z : PParabolic.Space n × ℝ => φ z.1*θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume))
    (hflux : ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ),
      z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hcφ →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ y : PParabolic.Space n × ℝ, inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
            (fun x : PParabolic.Space n => K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1*θ z.2) y)
          ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) :
    ∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
      0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  have ht := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_graph_tensor_sign p hD a b x₀ K L hK hL e he q htime hflux
  intro v hv hpos
  exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_energy_super_extension p hD hn hDb a b hab e (fun _ => q) he (memLp_const q)
    ht v hv hpos
end
end Wiener.Resolutivity.Dirichlet
end
