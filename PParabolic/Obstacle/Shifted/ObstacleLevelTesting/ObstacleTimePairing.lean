/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.BoundedDualJointPairing
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LocalizedProduct
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.CylinderMeasure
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ObsTimeModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem cutMul {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    [DecidablePred (· ∈ S)] (a b f g : α → ℝ)
    (hab : a =ᵐ[μ] b) (hfg : ∀ᵐ y ∂μ, f y = if y ∈ S then g y else 0) :
    ∀ᵐ y ∂μ, a y * f y = if y ∈ S then b y * g y else 0 := by
  filter_upwards [hab,hfg] with y ha hf
  by_cases hy : y ∈ S
  · simp only [if_pos hy] at hf ⊢
    rw [ha,hf]
  · simp only [if_neg hy] at hf ⊢
    rw [hf]
    simp
private theorem cutIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (f g : α → ℝ)
    (h : ∀ᵐ y ∂μ, f y = if y ∈ S then g y else 0) :
    (∫ y, f y ∂μ) = ∫ y in S, g y ∂μ := by
  calc
    _ = ∫ y, S.indicator g y ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with y hy
      exact hy.trans (Set.indicator_apply S g y).symm
    _ = _ := integral_indicator hS
/-- The obstacle time derivative paired with the localized test is the source cylinder integral. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_time_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (uψ : d.X) (Hψ : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (v w : d.X) (t : ℝ) (ht : t ≤ d.T)
    (hcut : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0) :
    (∫ s, Gψ s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y in d.D ×ˢ Ioo 0 t, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y * P v y := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Ioo 0 t}
  let _ : DecidablePred (· ∈ S) := fun y => show Decidable (y.2 ∈ Ioo 0 t) from inferInstance
  have hS : MeasurableSet S := measurableSet_preimage measurable_snd measurableSet_Ioo
  have hrepr : (gψ : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d := hC3.2.2.2.2.2.1
  have hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T gψ Gψ := hC3.2.2.2.2.2.2.1
  have h1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_a6_joint_pairing d P hP gψ Gψ hpair w
  have hfield := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_joint_field d (fun z => P z)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) hP v w t hcut
  have hcutMul := @Wiener.Resolutivity.Obstacle.cutMul (PParabolic.Space n × ℝ) _ μ S (inferInstance : DecidablePred (· ∈ S))
    (fun y => gψ y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d) (fun y => P w y) (fun y => P v y)
    hrepr hfield
  have h2 := Wiener.Resolutivity.Obstacle.cutIntegral μ S hS (fun y => gψ y * P w y)
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y * P v y) hcutMul
  have hm := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_initial_cylinder_measure d t ht
  have h3 : (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y * P v y ∂(μ.restrict S)) =
      ∫ y in d.D ×ˢ Ioo 0 t, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y * P v y :=
    congrArg (fun m : Measure (PParabolic.Space n × ℝ) => ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y * P v y ∂m) hm
  exact h1.trans (h2.trans h3)
end Wiener.Resolutivity.Obstacle
end
