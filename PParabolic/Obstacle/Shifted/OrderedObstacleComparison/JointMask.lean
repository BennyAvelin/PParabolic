/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Splicing two fixed solutions in the comparison argument, using the source-cylinder product measure. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SpliceMaximum
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Equation.Evolution.Equation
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18JointMaskXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18JointMaskVNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18JointMaskVNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18JointMaskSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18JointMaskTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_value_order_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (((u-v).1 t).val.snd x > 0) ↔ P u (x,t) > P v (x,t) := by
  have htimeValue : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (u-v).1 t = u.1 t - v.1 t := Lp.coeFn_sub u v
  filter_upwards [hP u, hP v, htimeValue] with t hPu hPv htimeT
  have hValEq := congrArg (fun z : d.V => z.val.snd) htimeT
  have hValAE := Lp.ext_iff.mp hValEq
  have hValSub := Lp.coeFn_sub (u.1 t).val.snd (v.1 t).val.snd
  have hGraphU : (u.1 t).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (u.1 t).val.snd := (u.1 t).property
  have hGraphV : (v.1 t).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (v.1 t).val.snd := (v.1 t).property
  filter_upwards [hPu, hPv, hValAE, hValSub, hGraphU, hGraphV]
    with x hPux hPvx hVal hValSubx hGraphUx hGraphVx
  have hvalue1 : P u (x,t) = (u.1 t).val.snd x := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply] using hPux.trans hGraphUx
  have hvalue2 : P v (x,t) = (v.1 t).val.snd x := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply] using hPvx.trans hGraphVx
  have hvalueDiff : ((u-v).1 t).val.snd x =
      (u.1 t).val.snd x - (v.1 t).val.snd x := hVal.trans hValSubx
  have hsub : P u (x,t) - P v (x,t) = ((u-v).1 t).val.snd x := by
    calc
      P u (x,t) - P v (x,t) = (u.1 t).val.snd x - P v (x,t) :=
        congrArg (fun z : ℝ => z - P v (x,t)) hvalue1
      _ = (u.1 t).val.snd x - (v.1 t).val.snd x :=
        congrArg (fun z : ℝ => (u.1 t).val.snd x - z) hvalue2
      _ = ((u-v).1 t).val.snd x := hvalueDiff.symm
  constructor
  · intro hh
    exact sub_pos.mp (hsub.symm ▸ hh)
  · intro hh
    exact hsub ▸ sub_pos.mpr hh

private theorem c18_gradient_mask_rewrite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a b : d.V) (S : Set (PParabolic.Space n)) (x : PParabolic.Space n)
    (h : a.val.fst.val.snd x = S.indicator (fun y => b.val.fst.val.snd y) x) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d a x =
      S.indicator (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d b y) x := by
  have h1 := congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => z x)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d a)
  have h2 := congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) =>
    S.indicator (fun y => z y) x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d b)
  exact h1.trans (h.trans h2.symm)

private theorem c18_gradient_sub_at_time {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (t : ℝ)
    (htimeT : (u-v).1 t = u.1 t - v.1 t) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (((u-v).1 t)) x =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) x := by
  have hgradMap : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((u-v).1 t) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) := by
    calc
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((u-v).1 t) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((u.1 t) - (v.1 t)) :=
        congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) htimeT
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) :=
        map_sub (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) (u.1 t) (v.1 t)
  have hgradDiff : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (((u-v).1 t)) x =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) x := by
    have hmap := Lp.ext_iff.mp hgradMap
    have hsub := Lp.coeFn_sub
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t))
    filter_upwards [hmap, hsub] with x hmapx hsubx
    exact hmapx.trans hsubx
  exact hgradDiff

private theorem c18_gradient_mask_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u v dplus : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hplus : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (dplus.1 t).val.fst.val.snd x =
        Set.indicator {z | ((u-v).1 t).val.snd z > 0}
          (fun z => ((u-v).1 t).val.fst.val.snd z) x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G dplus (x,t) =
        if ((u-v).1 t).val.snd x > 0 then G u (x,t) - G v (x,t) else 0 := by
  have htimeValue : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (u-v).1 t = u.1 t - v.1 t := Lp.coeFn_sub u v
  filter_upwards [hG dplus, hG u, hG v, hplus, htimeValue]
    with t hGplus hGu hGv hplusT htimeT
  have hgradDiff := c18_gradient_sub_at_time d u v t htimeT
  filter_upwards [hGplus, hGu, hGv, hplusT, hgradDiff]
    with x hGplusx hGux hGvx hplusx hgradDiffx
  by_cases hp : ((u-v).1 t).val.snd x > 0
  · calc
      G dplus (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (dplus.1 t) x := hGplusx
      _ = Set.indicator {z | ((u-v).1 t).val.snd z > 0}
          (fun z => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (((u-v).1 t)) z) x := by
        exact c18_gradient_mask_rewrite d (dplus.1 t) ((u-v).1 t)
          {y | ((u-v).1 t).val.snd y > 0} x hplusx
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (((u-v).1 t)) x := by
        have hmem : x ∈ {z : PParabolic.Space n | ((u-v).1 t).val.snd z > 0} := by
          simpa only [Set.mem_ofPred_eq] using hp
        exact Set.indicator_of_mem hmem _
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) x :=
        hgradDiffx
      _ = G u (x,t) - G v (x,t) := by
        calc
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) x =
              G u (x,t) - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) x :=
            congrArg (fun z : PParabolic.HilbertVec n => z - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 t) x)
              hGux.symm
          _ = G u (x,t) - G v (x,t) :=
            congrArg (fun z : PParabolic.HilbertVec n => G u (x,t) - z) hGvx.symm
      _ = if ((u-v).1 t).val.snd x > 0 then G u (x,t) - G v (x,t) else 0 :=
        (if_pos hp).symm
  · calc
      G dplus (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (dplus.1 t) x := hGplusx
      _ = Set.indicator {z | ((u-v).1 t).val.snd z > 0}
          (fun z => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (((u-v).1 t)) z) x := by
        exact c18_gradient_mask_rewrite d (dplus.1 t) ((u-v).1 t)
          {y | ((u-v).1 t).val.snd y > 0} x hplusx
      _ = 0 := by
        have hnot : x ∉ {z : PParabolic.Space n | ((u-v).1 t).val.snd z > 0} := by
          simpa only [Set.mem_ofPred_eq] using hp
        exact Set.indicator_of_notMem hnot _
      _ = if ((u-v).1 t).val.snd x > 0 then G u (x,t) - G v (x,t) else 0 :=
        (if_neg hp).symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_joint_positive_gradient_mask {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u v dplus : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hplus : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (dplus.1 t).val.fst.val.snd x =
        Set.indicator {z | ((u-v).1 t).val.snd z > 0}
          (fun z => ((u-v).1 t).val.fst.val.snd z) x) :
    (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => if P u y > P v y then G u y - G v y else 0) := by
  have horder := Wiener.Resolutivity.Obstacle.c18_value_order_sections d P hP u v
  have hgrad := Wiener.Resolutivity.Obstacle.c18_gradient_mask_sections d G hG u v dplus hplus
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G dplus (x,t) = if P u (x,t) > P v (x,t) then
        G u (x,t) - G v (x,t) else 0 := by
    filter_upwards [horder, hgrad] with t horderT hgradT
    filter_upwards [horderT, hgradT] with x horderx hgradx
    by_cases hp : ((u-v).1 t).val.snd x > 0
    · have hp' : P u (x,t) > P v (x,t) := horderx.mp hp
      simpa only [if_pos hp', if_pos hp] using hgradx
    · have hp' : ¬ P u (x,t) > P v (x,t) := fun h => hp (horderx.mpr h)
      simpa only [if_neg hp', if_neg hp] using hgradx
  have hRHS : Measurable (fun y : PParabolic.Space n × ℝ =>
      if P u y > P v y then G u y - G v y else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt
        (Lp.stronglyMeasurable (P v)).measurable
        (Lp.stronglyMeasurable (P u)).measurable
    · exact (Lp.stronglyMeasurable (G u)).measurable.sub
        (Lp.stronglyMeasurable (G v)).measurable
    · exact measurable_const
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      G dplus y = if P u y > P v y then G u y - G v y else 0} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (G dplus)).measurable hRHS
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)


end Wiener.Resolutivity.Obstacle
end
