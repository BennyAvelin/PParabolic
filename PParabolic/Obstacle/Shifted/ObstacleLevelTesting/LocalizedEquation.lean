/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LocalizedSource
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LocalEqModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem cutIntegrand {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure α) (S : Set α) [DecidablePred (· ∈ S)]
    (A : α → E) (b q v : α → ℝ) (gv gw : α → E) (vw : α → ℝ)
    (hval : ∀ᵐ y ∂μ, vw y = if y ∈ S then v y else 0)
    (hgrad : ∀ᵐ y ∂μ, gw y = if y ∈ S then gv y else 0) :
    (∀ᵐ y ∂μ, inner ℝ (A y) (gw y) + b y * vw y =
      if y ∈ S then inner ℝ (A y) (gv y) + b y * v y else 0) ∧
    (∀ᵐ y ∂μ, q y * vw y = if y ∈ S then q y * v y else 0) := by
  constructor
  · filter_upwards [hval,hgrad] with y hv hg
    by_cases hy : y ∈ S
    · simp only [if_pos hy] at hv hg ⊢
      rw [hv,hg]
    · simp only [if_neg hy] at hv hg ⊢
      rw [hv,hg]
      simp
  · filter_upwards [hval] with y hv
    by_cases hy : y ∈ S
    · simp only [if_pos hy] at hv ⊢
      rw [hv]
    · simp only [if_neg hy] at hv ⊢
      rw [hv]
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
private theorem replaceIntegrals (a b c d e : ℝ) (hb : b = c) (hd : d = e)
    (h : a + b = d) : a + c = e := by
  rw [← hb, ← hd]
  exact h
/-- The weak equation restricted to the same initial-interval test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_penalized_equation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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
    (v w : d.X) (t : ℝ)
    (hcut : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0) :
    (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y in {y : PParabolic.Space n × ℝ | y.2 ∈ Ioo 0 t},
        (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y) * P v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    ∫ y in {y : PParabolic.Space n × ℝ | y.2 ∈ Ioo 0 t}, d.q y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Ioo 0 t}
  let _ : DecidablePred (· ∈ S) := fun y => show Decidable (y.2 ∈ Ioo 0 t) from inferInstance
  have hS : MeasurableSet S := measurableSet_preimage measurable_snd measurableSet_Ioo
  have hfields := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_source_fields d P hP J hJ v w t hcut
  have hcutFields := @Wiener.Resolutivity.Obstacle.cutIntegrand (PParabolic.Space n × ℝ) (PParabolic.HilbertVec n) _ _ _ μ S
    (inferInstance : DecidablePred (· ∈ S))
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y))
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P u y - d.psiExtension y)) (fun y => d.q y) (fun y => P v y)
    (fun y => J v y) (fun y => J w y) (fun y => P w y) hfields.1 hfields.2
  have hF := Wiener.Resolutivity.Obstacle.cutIntegral μ S hS
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J w y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P u y - d.psiExtension y) * P w y)
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J v y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P u y - d.psiExtension y) * P v y) hcutFields.1
  have hQ := Wiener.Resolutivity.Obstacle.cutIntegral μ S hS (fun y => d.q y * P w y)
    (fun y => d.q y * P v y) hcutFields.2
  exact Wiener.Resolutivity.Obstacle.replaceIntegrals _ _ _ _ _ hF hQ (hC7 w)
end Wiener.Resolutivity.Obstacle
end
