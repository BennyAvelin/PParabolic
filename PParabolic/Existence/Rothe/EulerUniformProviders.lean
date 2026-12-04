/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformEnergyBounds
public import PParabolic.Existence.Rothe.EulerUniformFluxProduct
public import PParabolic.Existence.Rothe.EulerUniformFiniteVolume
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Growth, load absorption, and finite-volume inputs for one abstract Euler family. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformProvidersGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformProvidersGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

set_option maxHeartbeats 5000000 in
/-- Source and penalty loads, field growth, and finite-volume constants for the
actual Euler family of one evolution record. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAdditionalProviders {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ G J Z : ℝ, 0 ≤ G ∧ 0 ≤ J ∧ 0 ≤ Z ∧
      (∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d v N hN k ≤
          PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) + G *
            (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
              (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
                (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
              ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
        (∫ y, ‖PParabolic.RotheData.fullF d y
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
            ∂PParabolic.Existence.Rothe.productMeasure d) ≤
          J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val)) ∧
      (2 < p.val → ∀ v : d.V,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          Z * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖) := by
  obtain ⟨G, hG, hload⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceLoadAbsorptionSplitCell d.dimension_pos p d.center d.radius
      d.c d.c_pos
  obtain ⟨J, hJ, hflux⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceFluxEnergyBound d
  obtain ⟨Z, hZ, hfinite⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerUniformFiniteVolumePoincare d.dimension_pos p d.center d.radius
  refine ⟨G, J, Z, hG, hJ, hZ, ?_, ?_, ?_⟩
  · intro v N hN k
    exact hload d rfl rfl v N hN k
  · exact hflux
  · intro hp v
    exact hfinite d rfl rfl hp v

end Wiener.Existence.Rothe
end
