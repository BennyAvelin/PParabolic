/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.Extract
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Argument

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub5bridgeVGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub5bridgeVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
private instance rfub5bridgeXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub5_extract_limit_bridge {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hVuniq : ∀ W : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x) → W = Vmap)
    (hGuniq : ∀ W : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) → W = Gmap)
    (hVsections : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Vmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hGsections : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (seq : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (hsections : ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (seq m))
    (hpath : ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (seq m))
    (S B : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hsup : ∀ m t, ‖(seq m).path t‖ ≤ S)
    (hgrad : ∀ m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq m)‖ ≤ B)
    (limit : PParabolic.Space n × ℝ → ℝ)
    (hmem : MemLp limit p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hconv : Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      atTop (𝓝 0)) :
    ∃ w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w = hmem.toLp limit ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections w := by
  exact PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_extract_limit d Vmap Gmap hVuniq hGuniq hVsections hGsections
    seq hsections hpath S B hS hB hsup hgrad limit hmem hconv

end Wiener.Resolutivity.Argument
end
