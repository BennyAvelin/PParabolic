/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.CylinderEquation
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Loads
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Flux
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import Mathlib.Tactic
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9SplitEqModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem saturatedProduct {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v beta h : α → ℝ) (hn : ∀ᵐ y ∂μ, 0 ≤ v y)
    (hs : ∀ᵐ y ∂μ, 0 < v y → -beta y = h y) :
    (fun y => beta y * v y) =ᵐ[μ] (fun y => -(h y * v y)) := by
  filter_upwards [hn,hs] with y hv hs'
  by_cases hp : 0 < v y
  · have hb : beta y = -h y := by linarith [hs' hp]
    rw [hb]
    ring
  · have hv0 : v y = 0 := le_antisymm (le_of_not_gt hp) hv
    rw [hv0]
    simp
private theorem splitEquation (a b c d e : ℝ) (hb : b = c + d) (h : a + b = e) :
    a + c + d = e := by
  rw [hb] at h
  linarith only [h]
/-- The source cylinder equation with its flux and penalty terms separated. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_split_cylinder_penalized_equation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (u : d.X) (du : d.XStar) (epsilon : ℝ)
    (hC7 : ∀ w : d.X,
      (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y) * P w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (v w : d.X) (t : ℝ) (ht : t ≤ d.T) (he : 0 < epsilon)
    (hvalue : ∀ᵐ y ∂volume.restrict d.Q,
      P v y = max (d.psiExtension y - P u y - epsilon) 0)
    (hcut : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0) :
    (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y in d.D ×ˢ Ioo 0 t,
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J v y)) +
      (∫ y in d.D ×ˢ Ioo 0 t,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) * P v y) =
      ∫ y in d.D ×ˢ Ioo 0 t, d.q y * P v y := by
  have hsat := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_nonneg_and_saturated d epsilon he
    (fun y => P u y) (fun y => P v y) hvalue t ht
  have hloads := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_loads_integrable d (P v) t ht
  have hflux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_fluxes_integrable d (J u) (J v) t ht
  have hbetaEq := Wiener.Resolutivity.Obstacle.saturatedProduct (volume.restrict (d.D ×ˢ Ioo 0 t))
    (fun y => P v y)
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P u y - d.psiExtension y))
    (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) hsat.1 hsat.2
  have hbeta : Integrable (fun y =>
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P u y - d.psiExtension y) * P v y)
      (volume.restrict (d.D ×ˢ Ioo 0 t)) := hloads.2.2.neg.congr hbetaEq.symm
  have hadd := integral_add hflux.2 hbeta
  have heq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_cylinder_penalized_equation d P hP J hJ u du epsilon hC7 v w t ht hcut
  exact Wiener.Resolutivity.Obstacle.splitEquation _ _ _ _ _ hadd heq
end Wiener.Resolutivity.Obstacle
end
