/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphDensity
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Operator.Euler.Equation

import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.GraphEnergyComparison.TensorMemLp
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.FluxIntegrable
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TimeIntegrable
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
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
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.genericTensorGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.genericTensorGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.genericTensorDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.genericTensorDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- Once the original bottom time and spatial pairings have been identified,
its weak sign transfers to nonnegative smooth graph tensors. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_tensor_from_weak_sign (a b : ℝ) (F : PParabolic.Space n × ℝ → ℝ) (hF : Continuous F)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f)
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (htime : ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ y, F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun z : PParabolic.Space n × ℝ => φ z.1*θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume))
    (hflux : ∀ (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ),
      z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hcφ →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ y : PParabolic.Space n × ℝ, inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
            f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => φ z.1*θ z.2) y)
          ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume)
    (hweakSign : ∀ (φ : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo a b → (∀ t, 0 ≤ θ t) →
      0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p F
        (fun y => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)))
        (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) :
    ∀ z ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) →
      0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z)+q (θ t.val • z)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  intro z hz θ hθ hcθ hsθ hθ0
  obtain ⟨φ,hφ,hcφ,hsφ,hφ0,hzval,hzpair⟩ := hz
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => φ y.1*θ y.2
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hφ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcψ : HasCompactSupport ψ := (hcφ.prod hcθ).of_isClosed_subset (isClosed_tsupport _)
    (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ)
  have hiTime := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_continuous_lift_time_test_integrable D
    F hF ψ hψ hcψ
  have hiFlux := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_c1_flux_compact_test_integrable p D f hf ψ hψ hcψ
  have hm := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_tensor_memLp p a b z θ hθ hcθ
  have heI := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he hm
  have hqI := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (memLp_const q) hm
  have ht := htime z φ hφ hcφ hzval θ hθ hcθ hsθ
  have hg := hflux z φ hφ hcφ hzpair θ hθ hcθ hsθ
  have hweak := hweakSign φ hφ hcφ hsφ hφ0 θ hθ hcθ hsθ hθ0
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] at hweak
  simp only [neg_mul] at hweak
  change 0 ≤ ∫ y, ((-(fun y => F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y)) +
    (fun y => inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume at hweak
  have hsplit := integral_add hiTime.neg hiFlux
  change (∫ y, ((-(fun y => F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y)) +
    (fun y => inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) = _ at hsplit
  rw [hsplit] at hweak
  change 0 ≤ (∫ y, -(F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y)
    ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) + _ at hweak
  rw [integral_neg] at hweak
  have hsum := integral_add heI hqI
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z)+q (θ t.val • z)
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = _ at hsum
  calc
    0 ≤ -(∫ y, F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := hweak
    _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by rw [ht,hg]
    _ = _ := hsum.symm
end
end Wiener.Resolutivity.Dirichlet
end
