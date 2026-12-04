/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9GradCombineModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem subCoe {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (q : ℝ≥0∞) (a b c : Lp E q μ) (h : a = b - c) :
    ∀ᵐ y ∂μ, a y = b y - c y := by
  rw [h]
  exact Lp.coeFn_sub b c
private theorem combineMask {α E : Type*} [MeasurableSpace α] [AddGroup E]
    (μ : Measure α) (f a : α → ℝ) (b c e : α → E) (k : ℝ)
    (hv : ∀ᵐ y ∂μ, f y = max (a y - k) 0)
    (hg : ∀ᵐ y ∂μ, b y = if k < a y then c y else 0)
    (hc : ∀ᵐ y ∂μ, c y = e y) :
    ∀ᵐ y ∂μ, b y = if 0 < f y then e y else 0 := by
  filter_upwards [hv,hg,hc] with y hv' hg' hc'
  by_cases h : k < a y
  · have hp : 0 < f y := by
      rw [hv']
      exact lt_of_lt_of_le (sub_pos.mpr h) (le_max_left _ _)
    rw [if_pos hp, hg', if_pos h, hc']
  · have hp : ¬ 0 < f y := by
      rw [hv', max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      exact lt_irrefl _
    rw [if_neg hp, hg', if_neg h]
private theorem subReplace {α E : Type*} [MeasurableSpace α] [Sub E]
    (μ : Measure α) (a b c d : α → E)
    (h1 : ∀ᵐ y ∂μ, a y = b y - c y) (h2 : ∀ᵐ y ∂μ, b y = d y) :
    ∀ᵐ y ∂μ, a y = d y - c y := by
  filter_upwards [h1,h2] with y hy hz
  rw [hy,hz]

/-- Move the joint level gradient to the actual obstacle and positive-part mask. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_source_gradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uψ u v : d.X) (epsilon : ℝ)
    (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P v y = max (P (uψ-u) y - epsilon) 0)
    (hg : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, J v y =
      if epsilon < P (uψ-u) y then J (uψ-u) y else 0)
    (hψ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, J uψ y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, J v y =
      if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0 := by
  have hmap := J.map_sub uψ u
  have hsub := Wiener.Resolutivity.Obstacle.subCoe (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.q (J (uψ-u)) (J uψ) (J u) hmap
  have hd := @Wiener.Resolutivity.Obstacle.subReplace (PParabolic.Space n × ℝ) (PParabolic.HilbertVec n) _ _ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (fun y => J (uψ-u) y) (fun y => J uψ y) (fun y => J u y)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d) hsub hψ
  exact @Wiener.Resolutivity.Obstacle.combineMask (PParabolic.Space n × ℝ) (PParabolic.HilbertVec n) _ _ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (fun y => P v y) (fun y => P (uψ-u) y) (fun y => J v y)
    (fun y => J (uψ-u) y) (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y)
    epsilon hv hg hd
end Wiener.Resolutivity.Obstacle
end
