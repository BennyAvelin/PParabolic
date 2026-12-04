/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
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

private theorem c20GradientCutSectionsOf {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Gm : d.X → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gm u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
        if r ∈ Set.Ioc s.val t.val then Gm u (x,r) else 0 := by
  have hcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d u s t
  have hgu := hG u
  have hgv := hG (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t)
  filter_upwards [hcut, hgu, hgv] with r hcut hgu hgv
  by_cases hr : r ∈ Set.Ioc s.val t.val
  · have hV : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = u.1 r := by
      simpa only [Set.indicator_of_mem hr] using hcut
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hV
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hgu, hgv, hmapAE] with x hgu hgv hmap
    simp only [if_pos hr]
    exact hgv.trans (hmap.trans hgu.symm)
  · have hV : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = 0 := by
      simpa only [Set.indicator, if_neg hr] using hcut
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hV
    have hmap0 : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) = 0 := by
      simp only [hV, map_zero] at hmap ⊢
    have hmapAE := Lp.ext_iff.mp hmap0
    have hzero := Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
    filter_upwards [hgu, hgv, hmapAE, hzero] with x hgu hgv hmap0 hzero
    simp only [if_neg hr]
    calc
      Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) x := hgv
      _ = 0 := hmap0.trans hzero



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20GradientCutAEOf {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Gm : d.X → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gm u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then
        Gm u y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have htime := Wiener.Resolutivity.Obstacle.c20GradientCutSectionsOf d Gm hG u s t
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc s.val t.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then Gm u y else 0} := by
    apply measurableSet_eq_fun
      (Lp.stronglyMeasurable (Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t))).measurable
    exact Measurable.piecewise hI
      (Lp.stronglyMeasurable (Gm u)).measurable measurable_const
  have hprod : ∀ᵐ y ∂(μ.prod ν),
      Gm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then Gm u y else 0 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)
  exact hprod



private theorem c20ValueCutSectionsOf {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (P : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
        if r ∈ Set.Ioc s.val t.val then P u (x,r) else 0 := by
  have hcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d u s t
  have hgu := hP u
  have hgv := hP (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t)
  filter_upwards [hcut, hgu, hgv] with r hcut hgu hgv
  by_cases hr : r ∈ Set.Ioc s.val t.val
  · have hV : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = u.1 r := by
      simpa only [Set.indicator_of_mem hr] using hcut
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) hV
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hgu, hgv, hmapAE] with x hgu hgv hmap
    simp only [if_pos hr]
    exact hgv.trans (hmap.trans hgu.symm)
  · have hV : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = 0 := by
      simpa only [Set.indicator, if_neg hr] using hcut
    have hmap0 : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) = 0 := by
      rw [hV]
      exact map_zero (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    have hmapAE := Lp.ext_iff.mp hmap0
    have hzero := Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
    filter_upwards [hgu, hgv, hmapAE, hzero] with x hgu hgv hmap0 hzero
    simp only [if_neg hr]
    calc
      P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) x := hgv
      _ = 0 := hmap0.trans hzero



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20ValueCutAEOf {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (P : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) :
      PParabolic.Space n × ℝ → ℝ) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then P u y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have htime := Wiener.Resolutivity.Obstacle.c20ValueCutSectionsOf d P hP u s t
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc s.val t.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then P u y else 0} := by
    apply measurableSet_eq_fun
      (Lp.stronglyMeasurable (P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t))).measurable
    exact Measurable.piecewise hI
      (Lp.stronglyMeasurable (P u)).measurable measurable_const
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)


end Wiener.Resolutivity.Obstacle
end
