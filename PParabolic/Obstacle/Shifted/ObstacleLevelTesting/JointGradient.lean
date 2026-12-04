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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9JointGradModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem gradSections {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [Zero E]
    (μ : Measure A) (ν : Measure B) (a b c e : A → B → E) (f g : A → B → ℝ) (k : ℝ)
    (ha : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = c t x)
    (hb : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, b t x = e t x)
    (hc : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, c t x = if k < f t x then e t x else 0)
    (hf : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, f t x = g t x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = if k < g t x then b t x else 0 := by
  filter_upwards [ha,hb,hc,hf] with t hat hbt hct hft
  filter_upwards [hat,hbt,hct,hft] with x hax hbx hcx hfx
  rw [hax, hcx, hfx, hbx]
/-- The joint gradient of a level truncation has its strict source mask. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_level_gradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (z v : d.X) (epsilon : ℝ)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.snd x = if epsilon < (z.val t).val.snd x then
        (z.val t).val.fst.val.snd x else 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, J v y = if epsilon < P z y then J z y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hval : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (z.val t).val.snd x = P z (x,t) := by
    have hz := hP z
    have hgraph : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (z.val t).val.snd x =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (z.val t) x :=
      Filter.Eventually.of_forall (fun t =>
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (z.val t))
    filter_upwards [hz,hgraph] with t ht hs
    filter_upwards [ht,hs] with x hx hy
    exact hy.trans hx.symm
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, J v (x,t) =
      if epsilon < P z (x,t) then J z (x,t) else 0 :=
    @Wiener.Resolutivity.Obstacle.gradSections ℝ (PParabolic.Space n) (PParabolic.HilbertVec n) _ _ _ ν μ
      (fun t x => J v (x,t)) (fun t x => J z (x,t))
      (fun t x => (v.val t).val.fst.val.snd x)
      (fun t x => (z.val t).val.fst.val.snd x)
      (fun t x => (z.val t).val.snd x) (fun t x => P z (x,t)) epsilon
      (hJ v) (hJ z) hv hval
  have hcond : MeasurableSet {y : PParabolic.Space n × ℝ | epsilon < P z y} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (P z)).measurable
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | J v y = if epsilon < P z y then J z y else 0} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable (J v)).measurable
    exact Measurable.piecewise hcond (Lp.stronglyMeasurable (J z)).measurable measurable_const
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec)
end Wiener.Resolutivity.Obstacle
end
