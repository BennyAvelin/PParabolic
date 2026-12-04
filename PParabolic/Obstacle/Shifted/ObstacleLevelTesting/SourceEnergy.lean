/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DualTime
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.FluxMask
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Loads
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Flux
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9SourceEnergyModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem c9_real_substitute (a b e c r q : ℝ)
    (h : a - b = e) (hpen : b + c + r = q) :
    (a - e) + c + r = q := by linarith

/-- Specialization of the energy algebra to the source fields and a fixed joint gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_energy_of_localized_identities {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon t : ℝ)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u v w : d.X) (G du : d.XStar) (V : ℝ → d.H)
    (he : 0 < epsilon) (ht : t ≤ d.T)
    (hvalue : ∀ᵐ y ∂volume.restrict d.Q,
      P v y = max (d.psiExtension y - P u y - epsilon) 0)
    (hZ : ∀ᵐ y ∂volume.restrict (d.D ×ˢ Ioo 0 t), J v y =
      if P v y > 0 then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0)
    (hres : (∫ s, G.1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y in d.D ×ˢ Ioo 0 t, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)) (J v y)) =
      ∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y + d.q y) * P v y)
    (hpen : (∫ s, du.1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y in d.D ×ˢ Ioo 0 t, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J v y)) +
      (∫ y in d.D ×ˢ Ioo 0 t, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y (P u y - d.psiExtension y) * P v y) =
      ∫ y in d.D ×ˢ Ioo 0 t, d.q y * P v y)
    (henergy : (∫ s, (G-du).1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖V t‖ ^ 2) :
    (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
      (∫ y in d.D ×ˢ Ioo 0 t, if P v y > 0 then
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y) else 0) =
      (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
        max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ∧
    (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
      max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ≤ 0 := by
  have hflux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_fluxes_integrable d (J u) (J v) t ht
  have hA := hflux.1
  have hB := hflux.2
  have hloads := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_loads_integrable d (P v) t ht
  have hq := hloads.1
  have hR := hloads.2.1
  have hh := hloads.2.2
  have htest := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_nonneg_and_saturated d epsilon he
    (fun y => P u y) (fun y => P v y) hvalue t ht
  have hv := htest.1
  have hs := htest.2
  have hsub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_dualTime_subtract d G du w
  have hpen' : ((∫ s, G.1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      ((1 / 2 : ℝ) * ‖V t‖ ^ 2)) +
      (∫ y in d.D ×ˢ Ioo 0 t, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J v y)) +
      (∫ y in d.D ×ˢ Ioo 0 t, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y (P u y - d.psiExtension y) * P v y) =
      ∫ y in d.D ×ˢ Ioo 0 t, d.q y * P v y := by
    have h := hsub.symm.trans henergy
    exact Wiener.Resolutivity.Obstacle.c9_real_substitute _ _ _ _ _ _ h hpen
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_masked_energy_abstract (PParabolic.Space n × ℝ) (PParabolic.HilbertVec n) _ _ _
    (volume.restrict (d.D ×ˢ Ioo 0 t))
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y))
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d) (fun y => J u y) (fun y => J v y)
    (fun y => d.q y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0)
    (fun y => P v y)
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P u y - d.psiExtension y))
    (∫ s, G.1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ((1 / 2 : ℝ) * ‖V t‖ ^ 2)
    hA hB hq hR hh hv hs (Filter.Eventually.of_forall (fun y => le_max_left _ _)) hZ hres hpen'

end Wiener.Resolutivity.Obstacle
end
