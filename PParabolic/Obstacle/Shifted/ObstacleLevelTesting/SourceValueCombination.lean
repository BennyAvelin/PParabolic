/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ValueCombineModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem combineAE {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g a b c : α → ℝ) (epsilon : ℝ)
    (hf : ∀ᵐ y ∂μ, f y = max (g y - epsilon) 0)
    (hg : ∀ᵐ y ∂μ, g y = a y - b y)
    (ha : ∀ᵐ y ∂μ, a y = c y) :
    ∀ᵐ y ∂μ, f y = max (c y - b y - epsilon) 0 := by
  filter_upwards [hf, hg, ha] with y hy hy' hy''
  rw [hy, hy', hy'']

private theorem subCoe {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞)
    (a b c : Lp ℝ q μ) (h : a = b - c) :
    ∀ᵐ y ∂μ, a y = b y - c y := by
  rw [h]
  exact Lp.coeFn_sub b c

/-- Combine the fixed joint obstacle and level-test value identities. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_source_value {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uψ u v : d.X) (epsilon : ℝ)
    (hψ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P uψ y = d.psiExtension y)
    (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P v y = max (P (uψ-u) y - epsilon) 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P v y = max (d.psiExtension y - P u y - epsilon) 0 := by
  have hmap := P.map_sub uψ u
  have hsub := Wiener.Resolutivity.Obstacle.subCoe (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.q (P (uψ-u)) (P uψ) (P u) hmap
  exact @Wiener.Resolutivity.Obstacle.combineAE (PParabolic.Space n × ℝ) _ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (fun y => P v y) (fun y => P (uψ-u) y) (fun y => P uψ y)
    (fun y => P u y) d.psiExtension epsilon hv hsub hψ
end Wiener.Resolutivity.Obstacle
end
