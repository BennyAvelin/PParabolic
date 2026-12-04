/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PathOrderXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PathOrderSpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PathOrderTimeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_pathorder_map (T : ℝ) :
    Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      PParabolic.FunctionSpaces.timeMeasure T := by
  change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
    (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
      volume.restrict (Set.Ioo 0 T)
  exact map_comap_subtype_coe measurableSet_Ioo volume

private theorem c18_pathorder_pull {T : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, P t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
  have h' : ∀ᵐ t ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), P t := by rw [c18_pathorder_map]; exact h
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp h'

private theorem c18_pathorder_push {T : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, P t := by
  have h' := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr h
  rw [c18_pathorder_map] at h'
  exact h'

/-- A nonpositive identified difference path orders the same two joint product maps. -/
private theorem c18_product_nonpositive_of_path_energy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (w : d.X) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hpath : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hzero : ∀ t, PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 = 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w y ≤ 0 := by
  have hp := c18_pathorder_pull (hP w)
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P w (x,t.val) ≤ 0 := by
    filter_upwards [hp, hpath] with t ht hpath
    have hord := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp
      (hzero (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    have hgraph := (w.val t.val).property
    have hvalues := Lp.ext_iff.mp hpath
    filter_upwards [ht, hord, hgraph, hvalues,
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure d.D)] with x hpx ho hg hv hz
    have hident : P w (x,t.val) = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := by
      exact hpx.trans (hg.trans hv)
    exact hident.le.trans (ho.trans_eq hz)
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) ≤ 0 := c18_pathorder_push hsections
  have hmeas : MeasurableSet {y : PParabolic.Space n × ℝ | P w y ≤ 0} :=
    measurableSet_le (Lp.stronglyMeasurable (P w)).measurable measurable_const
  have hprod : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w y ≤ 0 :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hs)
  exact hprod

/-- Apply the path order to the original difference and the fixed linear product map. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_product_order_of_path_energy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (w1 w2 : d.X) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hpath : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hzero : ∀ t, PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 = 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w1 y ≤ P w2 y := by
  have hprod := Wiener.Resolutivity.Obstacle.c18_product_nonpositive_of_path_energy d P hP (w1-w2) U hpath hzero
  have hlin := (Lp.ext_iff.mp (P.map_sub w1 w2)).trans (Lp.coeFn_sub (P w1) (P w2))
  filter_upwards [hprod, hlin] with y hy hl
  exact sub_nonpos.mp (hl.symm.le.trans hy)

end Wiener.Resolutivity.Obstacle
end
