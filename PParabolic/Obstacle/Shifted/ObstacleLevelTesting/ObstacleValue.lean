/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ObstacleValueModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem transSections {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (a b c : A → B → C)
    (hab : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = b t x)
    (hbc : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, b t x = c t x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = c t x := by
  filter_upwards [hab, hbc] with t ht hs
  filter_upwards [ht, hs] with x ha hb
  exact ha.trans hb

private theorem symmSections {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (a b : A → B → C)
    (hab : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = b t x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, b t x = a t x := by
  filter_upwards [hab] with t ht
  filter_upwards [ht] with x hx
  exact hx.symm

/-- The source obstacle under the joint value embedding. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_obstacle_value {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (uψ : d.X) (Hψ : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P uψ y = d.psiExtension y := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hH := hC3.2.2.1
  have hψ := hC3.2.2.2.1
  have hgraph : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      Hψ t x = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (uψ.val t) x := by
    filter_upwards [hH] with t ht
    have ht' := Lp.ext_iff.mp ht
    exact ht'.trans (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (uψ.val t))
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, P uψ (x,t) = d.psiExtension (x,t) := by
    have h1 : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
        P uψ (x,t) = Hψ t x :=
      @Wiener.Resolutivity.Obstacle.transSections ℝ (PParabolic.Space n) ℝ _ _ ν μ
        (fun t x => P uψ (x,t))
        (fun t x => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (uψ.val t) x)
        (fun t x => Hψ t x) (hP uψ)
        (@Wiener.Resolutivity.Obstacle.symmSections ℝ (PParabolic.Space n) ℝ _ _ ν μ
          (fun t x => Hψ t x)
          (fun t x => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (uψ.val t) x) hgraph)
    exact @Wiener.Resolutivity.Obstacle.transSections ℝ (PParabolic.Space n) ℝ _ _ ν μ
      (fun t x => P uψ (x,t)) (fun t x => Hψ t x)
      (fun t x => d.psiExtension (x,t)) h1 hψ
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | P uψ y = d.psiExtension y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (P uψ)).measurable d.psiExtension_smooth.continuous.measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec)
end Wiener.Resolutivity.Obstacle
end
