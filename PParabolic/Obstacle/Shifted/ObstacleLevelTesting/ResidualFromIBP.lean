/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ObstacleTimePairing
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DivergenceIntegrable
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Loads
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ResidualModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem sumIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ y, h y = f y + g y) :
    (∫ y, h y ∂μ) = (∫ y, f y ∂μ) + ∫ y, g y ∂μ := by
  calc
    _ = ∫ y, (f y + g y) ∂μ := integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := integral_add hf hg
/-- The residual identity follows from the source spatial integration-by-parts identity. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_residual_identity_of_spatial_ibp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uψ : d.X) (Hψ : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (v w : d.X) (t : ℝ) (ht : t ≤ d.T)
    (hcut : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0)
    (hspatial : (∫ y in d.D ×ˢ Ioo 0 t,
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)) (J v y)) =
      -(∫ y in d.D ×ˢ Ioo 0 t, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y * P v y)) :
    (∫ s, Gψ s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y in d.D ×ˢ Ioo 0 t,
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)) (J v y)) =
      ∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y + d.q y) * P v y := by
  let μ := volume.restrict (d.D ×ˢ Ioo 0 t)
  have htime := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_time_pairing d P hP uψ Hψ gψ Gψ hC3 v w t ht hcut
  have hloads := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_loads_integrable d (P v) t ht
  have hdiv := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_divergence_integrable d (P v) t ht
  have hsum : Integrable (fun y => (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y + d.q y) * P v y) μ := by
    have h := hloads.2.1.add hloads.1
    apply h.congr
    exact Filter.Eventually.of_forall (fun y => by simp only [Pi.add_apply, add_mul])
  have heq := @Wiener.Resolutivity.Obstacle.sumIntegral (PParabolic.Space n × ℝ) _ μ
    (fun y => (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y + d.q y) * P v y)
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y * P v y)
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y * P v y) hsum hdiv
    (fun y => by dsimp only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction]; ring)
  linarith only [htime,hspatial,heq]
end Wiener.Resolutivity.Obstacle
end
