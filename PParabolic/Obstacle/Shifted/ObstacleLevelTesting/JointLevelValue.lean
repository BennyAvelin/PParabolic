/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9JointValueModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem levelSections {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (a b c e f : A → B → ℝ) (k : ℝ)
    (ha : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = c t x)
    (hb : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, b t x = e t x)
    (hc : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, c t x = max (f t x - k) 0)
    (hf : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, f t x = e t x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = max (b t x - k) 0 := by
  filter_upwards [ha, hb, hc, hf] with t hat hbt hct hft
  filter_upwards [hat, hbt, hct, hft] with x hax hbx hcx hfx
  rw [hax, hcx, hfx, ← hbx]

/-- Product representative of the positive level test, for the fixed graph data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_level_value {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (z v : d.X) (epsilon : ℝ)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max ((z.val t).val.snd x - epsilon) 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P v y = max (P z y - epsilon) 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hval : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (z.val t).val.snd x =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (z.val t) x :=
    Filter.Eventually.of_forall (fun t =>
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (z.val t))
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      P v (x,t) = max (P z (x,t) - epsilon) 0 :=
    @Wiener.Resolutivity.Obstacle.levelSections ℝ (PParabolic.Space n) _ _ ν μ
      (fun t x => P v (x,t)) (fun t x => P z (x,t))
      (fun t x => (v.val t).val.fst.val.fst x)
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (z.val t) x)
      (fun t x => (z.val t).val.snd x) epsilon (hP v) (hP z) hv hval
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | P v y = max (P z y - epsilon) 0} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable (P v)).measurable
    exact ((Lp.stronglyMeasurable (P z)).measurable.sub measurable_const).max measurable_const
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsections)
end Wiener.Resolutivity.Obstacle
end
