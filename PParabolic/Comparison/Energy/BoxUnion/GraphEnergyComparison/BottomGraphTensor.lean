/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BottomTensorSign
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphDensity
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BottomGradient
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
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphTensorGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphTensorGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphTensorDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottomGraphTensorDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- Once the original bottom time and spatial pairings have been identified,
its weak sign transfers to nonnegative smooth graph tensors. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_graph_tensor_sign (a b : ℝ) (x₀ : PParabolic.Space n) (K L : ℝ)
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
  let f : PParabolic.Space n → ℝ := fun x => K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
  have hf : ContDiff ℝ 1 f := by
    have hb := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L
    have hi : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x,a)) := contDiff_id.prodMk contDiff_const
    have hh := hb.comp hi
    simpa only [f, Function.comp_def, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, sub_self, mul_zero, add_zero] using hh
  have hiTime := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_continuous_lift_time_test_integrable D
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L).continuous ψ hψ hcψ
  have hiFlux := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_c1_flux_compact_test_integrable p D f hf ψ hψ hcψ
  have hm := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_tensor_memLp p a b z θ hθ hcθ
  have heI := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he hm
  have hqI := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (memLp_const q) hm
  have ht := htime z φ hφ hcφ hzval θ hθ hcθ hsθ
  have hg := hflux z φ hφ hcφ hzpair θ hθ hcθ hsθ
  have hweak := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_tensor_weak_sign p D a b x₀ K L hK hL φ hφ hcφ hsφ hφ0 θ hθ hcθ hsθ hθ0
  have hgrad : ∀ y : PParabolic.Space n × ℝ,
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) y :=
    fun y => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_spatial_gradient_eq p x₀ a K L y.1 y.2
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] at hweak
  have hiFlux' : Integrable (fun y => inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y)) ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := by
    convert hiFlux using 1
    funext y
    rw [hgrad y]
  simp only [neg_mul] at hweak
  change 0 ≤ ∫ y, ((-(fun y => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L y *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y)) + (fun y => inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume at hweak
  have hsplit := integral_add hiTime.neg hiFlux'
  change (∫ y, ((-(fun y => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L y *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y)) + (fun y => inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) = _ at hsplit
  rw [hsplit] at hweak
  change 0 ≤ (∫ y, -(PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L y *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) + _ at hweak
  rw [integral_neg] at hweak
  have hfluxeq : (∫ y : PParabolic.Space n × ℝ, inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) =
    ∫ y : PParabolic.Space n × ℝ, inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
    apply integral_congr_ae
    filter_upwards with y
    rw [hgrad y]
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    ∫ y : PParabolic.Space n × ℝ, inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume at hg
  rw [hfluxeq] at hg
  have hsum := integral_add heI hqI
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z)+q (θ t.val • z)
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = _ at hsum
  calc
    0 ≤ -(∫ y, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L y *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L) y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := hweak
    _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by rw [ht,hg]
    _ = _ := hsum.symm
end
end Wiener.Resolutivity.Dirichlet
end
