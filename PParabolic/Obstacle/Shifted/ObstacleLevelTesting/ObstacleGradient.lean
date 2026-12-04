/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ObstacleSlice
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ObstacleValue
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ObstacleGradModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem sectionsRight {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (a b c : A → B → C)
    (hab : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = b t x)
    (hac : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = c t x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, b t x = c t x := by
  filter_upwards [hab,hac] with t ht hs
  filter_upwards [ht,hs] with x hx hy
  exact hx.symm.trans hy
private theorem sectionsTrans {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (a b c : A → B → C)
    (hab : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = b t x)
    (hbc : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, b t x = c t x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = c t x := by
  filter_upwards [hab,hbc] with t ht hs
  filter_upwards [ht,hs] with x hx hy
  exact hx.trans hy
/-- The joint gradient of the obstacle is its classical source gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_obstacle_gradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (uψ : d.X) (Hψ : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, J uψ y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hpsi := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_obstacle_value d P hP uψ Hψ gψ Gψ hC3
  have hpsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, P uψ (x,t) = d.psiExtension (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hpsi)
  have hvalue : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (uψ.val t).val.fst.val.fst x = d.psiExtension (x,t) :=
    @Wiener.Resolutivity.Obstacle.sectionsRight ℝ (PParabolic.Space n) ℝ _ _ ν μ
      (fun t x => P uψ (x,t))
      (fun t x => (uψ.val t).val.fst.val.fst x)
      (fun t x => d.psiExtension (x,t)) (hP uψ) hpsec
  have hgrad : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (uψ.val t).val.fst.val.snd x = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d (x,t) :=
    hvalue.mono (fun t ht => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_slice_gradient d t (uψ.val t) ht)
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      J uψ (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d (x,t) :=
    @Wiener.Resolutivity.Obstacle.sectionsTrans ℝ (PParabolic.Space n) (PParabolic.HilbertVec n) _ _ ν μ
      (fun t x => J uψ (x,t))
      (fun t x => (uψ.val t).val.fst.val.snd x)
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d (x,t)) (hJ uψ) hgrad
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | J uψ y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (J uψ)).measurable
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient_contDiff_one d).continuous.measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsections)
end Wiener.Resolutivity.Obstacle
end
