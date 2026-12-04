/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyCore
import PParabolic.Obstacle.Shifted.EulerUniformFluxProduct
import PParabolic.Obstacle.Shifted.EulerUniformFiniteVolume
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformProvidersGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformProvidersGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

/-- Shared source estimates with constants fixed before the data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformAdditionalProviders {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta cp : ℝ) (hA : 0 ≤ A) (hDelta : 0 ≤ Delta) (hcp : 0 < cp) :
    ∃ G J Z : ℝ, 0 ≤ G ∧ 0 ≤ J ∧ 0 ≤ Z ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      (∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d v N hN k ≤
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) + G *
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
              (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
        (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
        J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val)) ∧
      (2 < p.val → ∀ v : d.V,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          Z * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖) := by
  have hloadEx := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceLoadAbsorptionSplitCell hn p center radius cp hcp
  obtain ⟨G, hG, hload⟩ := hloadEx
  have hfluxEx := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceFluxEnergyBound p center radius A Delta hA hDelta
  obtain ⟨J, hJ, hflux⟩ := hfluxEx
  have hfiniteEx := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformFiniteVolumePoincare hn p center radius
  obtain ⟨Z, hZ, hfinite⟩ := hfiniteEx
  refine ⟨G, J, Z, hG, hJ, hZ, ?_⟩
  intro d hc hr hdel ha
  exact ⟨hload d hc hr, hflux d hc hr hdel ha, hfinite d hc hr⟩
end Wiener.Resolutivity.Obstacle
end
