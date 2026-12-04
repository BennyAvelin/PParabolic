/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SourceTrace
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SourceGradient
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SourceSaturation
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LevelTest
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9BundleModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem transportAE {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (h : μ = ν) (P : α → Prop) (hP : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂μ, P x := by
  rw [h]
  exact hP
private theorem attachExists {A : Type*} (P : A → Prop) (Q : Prop) (hP : ∃ a, P a) (hQ : Q) :
    ∃ a, P a ∧ Q := by
  obtain ⟨a,ha⟩ := hP
  exact ⟨a,ha,hQ⟩
/-- For the fixed source test, collect the continuous trace, localization, value, saturation, and gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_bundle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (uψ u v : d.X) (Hψ U : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar) (epsilon : ℝ) (he : 0 < epsilon)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hU : ContinuousOn U (Icc 0 d.T)) (hU0 : U 0 = 0)
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - epsilon) 0)
    (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.snd x = if epsilon < ((uψ-u).val t).val.snd x then
        ((uψ-u).val t).val.fst.val.snd x else 0) :
    ∃ V : ℝ → d.H,
      (ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t)) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X,
        ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, J v y =
        if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0) := by
  have htrace := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_trace d uψ u v Hψ U gψ Gψ epsilon he.le hC3 hU hU0 hUae hv
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_value_saturation d P hP uψ u v Hψ gψ Gψ epsilon he hC3 hv
  have hgradP := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_gradient d P hP J hJ uψ u v Hψ gψ Gψ epsilon hC3 hv hg
  have hgrad := @Wiener.Resolutivity.Obstacle.transportAE (PParabolic.Space n × ℝ) _ (volume.restrict d.Q)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d)
    (fun y => J v y = if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0) hgradP
  have hlocal : ∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X,
      ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0 :=
    fun t _ _ => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_localized_test_exists d v t
  apply Wiener.Resolutivity.Obstacle.attachExists
    (fun V => ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t))
    ((∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X,
      ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q, J v y =
      if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0))
  · exact htrace
  · exact ⟨hlocal,hs.1,hs.2,hgrad⟩
end Wiener.Resolutivity.Obstacle
end
