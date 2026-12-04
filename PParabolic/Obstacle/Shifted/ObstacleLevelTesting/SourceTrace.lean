/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.TimeTrace
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9SourceTraceModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem subCoe {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (q : ℝ≥0∞) (a b c : Lp E q μ) (h : a = b - c) :
    ∀ᵐ y ∂μ, a y = b y - c y := by
  rw [h]
  exact Lp.coeFn_sub b c
private theorem assembleSub {α E : Type*} [MeasurableSpace α] [Sub E]
    (μ : Measure α) (a b c d e : α → E)
    (h1 : ∀ᵐ x ∂μ, a x = b x) (h2 : ∀ᵐ x ∂μ, c x = d x)
    (h3 : ∀ᵐ x ∂μ, e x = b x - d x) :
    ∀ᵐ x ∂μ, a x - c x = e x := by
  filter_upwards [h1,h2,h3] with x hx hy hz
  rw [hx,hy,hz]
private theorem reverseTrans {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c : α → E)
    (h1 : ∀ᵐ x ∂μ, a x = b x) (h2 : ∀ᵐ x ∂μ, c x = b x) :
    ∀ᵐ x ∂μ, a x = c x := by
  filter_upwards [h1,h2] with x hx hy
  exact hx.trans hy.symm
/-- The level test has zero continuous trace for the fixed source obstacle and solution. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_trace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uψ u v : d.X) (Hψ U : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hU : ContinuousOn U (Icc 0 d.T)) (hU0 : U 0 = 0)
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - epsilon) 0) :
    ∃ V : ℝ → d.H, ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let I := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T
  let Z : ℝ → d.H := fun t => Hψ t - U t
  have hcont : ContinuousOn Z (Icc 0 d.T) := hC3.1.continuousOn.sub hU
  have hzero : Z 0 = 0 := by simp only [Z,hC3.2.1,hU0,sub_self]
  have hinc := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T uψ
  have hH : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, Hψ t = I uψ t :=
    @Wiener.Resolutivity.Obstacle.reverseTrans ℝ d.H _ (PParabolic.FunctionSpaces.timeMeasure d.T) Hψ
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (uψ.val t)) (fun t => I uψ t) hC3.2.2.1 hinc
  have hmap := I.map_sub uψ u
  have hsub := Wiener.Resolutivity.Obstacle.subCoe (PParabolic.FunctionSpaces.timeMeasure d.T) p.q (I (uψ-u)) (I uψ) (I u) hmap
  have hZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, Z t = I (uψ-u) t :=
    @Wiener.Resolutivity.Obstacle.assembleSub ℝ d.H _ _ (PParabolic.FunctionSpaces.timeMeasure d.T) Hψ (fun t => I uψ t)
      U (fun t => I u t) (fun t => I (uψ-u) t) hH hUae hsub
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_continuous_trace d (uψ-u) v epsilon he Z hcont hzero hZ hv
end Wiener.Resolutivity.Obstacle
end
