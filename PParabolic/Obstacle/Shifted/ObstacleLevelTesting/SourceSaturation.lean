/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SourceValue
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Loads
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9SourceSatModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem transportAE {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (h : μ = ν) (P : α → Prop) (hP : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂μ, P x := by
  rw [h]
  exact hP

/-- Source value and saturation for the same obstacle and level test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_value_saturation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (uψ u v : d.X) (Hψ : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar) (epsilon : ℝ) (he : 0 < epsilon)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - epsilon) 0) :
    (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) := by
  have hvalueP := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_value d P hP uψ u v Hψ gψ Gψ epsilon hC3 hv
  have hvalue := @Wiener.Resolutivity.Obstacle.transportAE (PParabolic.Space n × ℝ) _ (volume.restrict d.Q)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d)
    (fun y => P v y = max (d.psiExtension y - P u y - epsilon) 0) hvalueP
  have hsat := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_nonneg_and_saturated d epsilon he
    (fun y => P u y) (fun y => P v y) hvalue d.T (le_refl _)
  exact ⟨hvalue, hsat.2⟩
end Wiener.Resolutivity.Obstacle
end
