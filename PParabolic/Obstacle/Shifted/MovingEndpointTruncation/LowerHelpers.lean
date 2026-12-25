/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

public import PParabolic.Obstacle.Shifted.TimeDependentBoundaryTruncation

import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositiveGradient
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Obstacle.Shifted.MovingTruncationScalarIncrements
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
attribute [local irreducible] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19LowerGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19LowerGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19LowerXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)


private theorem rn174b_flux_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (y : PParabolic.Space n × ℝ) (z : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z := by
  have hsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hr := d.delta_range
    rw [if_pos hp] at hr
    exact hr.1
  have hdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hr := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hr
    exact hr
  by_cases hz : z = 0
  · subst z
    simp
  · have hstrict := PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta hsing hdeg
      (d.aExtension y) z 0 hz
    have hstrict' : 0 < inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z := by
      simpa [PParabolic.Existence.Internal.shiftedFlux] using hstrict
    exact hstrict'.le

private def rn174bPositiveGradientMask {n : ℕ}
    (u : PParabolic.Space n × ℝ → ℝ) (g gp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : Measure (PParabolic.Space n × ℝ)) : Prop :=
  ∀ᵐ y ∂μ, gp y = if 0 < u y then g y else 0

private theorem rn174b_abstract_masked_flux_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.Space n × ℝ → ℝ)
    (g gp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hmask : rn174bPositiveGradientMask u g gp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g y)) (gp y) := by
  filter_upwards [hmask] with y hy
  by_cases hpos : 0 < u y
  · rw [hy, if_pos hpos]
    exact rn174b_flux_nonneg d y (g y)
  · rw [hy, if_neg hpos]
    simp

private def rn174bValueRepSpec {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x

private def rn174bGradientRepSpec {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x

attribute [local irreducible] rn174bValueRepSpec rn174bGradientRepSpec

private theorem rn174b_positive_gradient_mask {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : rn174bValueRepSpec d P)
    (hG : rn174bGradientRepSpec d G)
    (u : d.X) :
    rn174bPositiveGradientMask (fun y => P u y) (fun y => G u y)
      (fun y => G (PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos u) y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  unfold rn174bValueRepSpec at hP
  unfold rn174bGradientRepSpec at hG
  let hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let v := PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p hD d.T d.T_pos u
  have hP_u : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x := by
    exact hP u
  have hG_u : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x := by
    exact hG u
  have hG_v : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x := by
    exact hG v
  have hMapU : ∀ t x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x =
      (u.val t).val.fst.val.snd x := by
    intro t x
    exact congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => g x)
      (@PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply n p d (u.val t))
  have hMapV : ∀ t x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x =
      (v.val t).val.fst.val.snd x := by
    intro t x
    exact congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => g x)
      (@PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply n p d (v.val t))
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G v (x,t) = if 0 < P u (x,t) then G u (x,t) else 0 := by
    filter_upwards [hP_u, hG_u, hG_v,
      PParabolic.Obstacle.Internal.sourceA5_time_positive_gradient d.dimension_pos p hD d.T d.T_pos u,
      Filter.Eventually.of_forall fun t => (u.val t).property]
      with t hPt hGut hGvt hgt hproperty
    filter_upwards [hPt, hGut, hGvt, hgt, hproperty]
      with x hPt hGut hGvt hgt hprop
    have hPvalueClass : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x =
        (u.val t).val.fst.val.fst x := by
      have hclass := @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply n p d.D hD (u.val t)
      change PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) = (u.val t).val.fst.val.fst at hclass
      exact congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x) hclass
    have hPval : P u (x,t) = (u.val t).val.snd x := by
      calc
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x := hPt
        _ = (u.val t).val.fst.val.fst x := hPvalueClass
        _ = (u.val t).val.snd x := hprop
    have hGval : G u (x,t) = (u.val t).val.fst.val.snd x := by
      calc
        G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x := hGut
        _ = (u.val t).val.fst.val.snd x := hMapU t x
    have hGplus : G v (x,t) = (v.val t).val.fst.val.snd x := by
      calc
        G v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x := hGvt
        _ = (v.val t).val.fst.val.snd x := hMapV t x
    have hGrad : (v.val t).val.fst.val.snd x =
        Set.indicator {z | 0 < (u.val t).val.snd z}
          (fun z => (u.val t).val.fst.val.snd z) x := hgt
    by_cases hp : 0 < P u (x,t)
    · have hu : 0 < (u.val t).val.snd x := hPval ▸ hp
      have hgradval : (v.val t).val.fst.val.snd x =
          (u.val t).val.fst.val.snd x :=
        hGrad.trans (Set.indicator_of_mem
          (show x ∈ {z | 0 < (u.val t).val.snd z} from hu) _)
      have hGplusval : G v (x,t) = (u.val t).val.fst.val.snd x :=
        hGplus.trans hgradval
      have hright : (if 0 < P u (x,t) then G u (x,t) else 0) =
          G u (x,t) := if_pos hp
      calc
        G v (x,t) = (u.val t).val.fst.val.snd x := hGplusval
        _ = G u (x,t) := hGval.symm
        _ = if 0 < P u (x,t) then G u (x,t) else 0 := hright.symm
    · have hu : ¬ 0 < (u.val t).val.snd x := by
        intro hx
        exact hp (hPval.symm ▸ hx)
      have hgradzero : (v.val t).val.fst.val.snd x = 0 := by
        calc
          (v.val t).val.fst.val.snd x =
              Set.indicator {z | 0 < (u.val t).val.snd z}
                (fun z => (u.val t).val.fst.val.snd z) x := hGrad
          _ = 0 := Set.indicator_of_notMem (by simpa using hu) _
      have hGpluszero : G v (x,t) = 0 := hGplus.trans hgradzero
      have hright : (if 0 < P u (x,t) then G u (x,t) else 0) = 0 := if_neg hp
      exact hGpluszero.trans hright.symm
  let rhs : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun y => if 0 < P u y then G u y else 0
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | G v y = rhs y} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable (G v)).measurable
    have hpositive : MeasurableSet {y : PParabolic.Space n × ℝ | 0 < P u y} :=
      measurableSet_lt measurable_const (Lp.stronglyMeasurable (P u)).measurable
    exact Measurable.ite hpositive
      (Lp.stronglyMeasurable (G u)).measurable measurable_const
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hprod : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, G v y = rhs y := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T), G v y = rhs y
    exact (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hsections)
  change ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, G v y =
    if 0 < P u y then G u y else 0
  exact hprod

private noncomputable def rn174bTimeRestrict {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : d.X := by
  let hmem : MemLp ((Set.Ioc (0 : ℝ) t.val).indicator (fun s : ℝ => u.1 s))
      p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    (Lp.memLp u).indicator measurableSet_Ioc.nullMeasurableSet
  exact hmem.toLp ((Set.Ioc (0 : ℝ) t.val).indicator (fun s : ℝ => u.1 s))

attribute [local irreducible] rn174bTimeRestrict

private noncomputable def rn174bPositivePart {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D) (u : d.X) : d.X :=
  PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
    hD d.T d.T_pos u

private theorem rn174bTimeRestrict_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (fun s : ℝ => (rn174bTimeRestrict d u t).1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc (0 : ℝ) t.val).indicator (fun s : ℝ => u.1 s) := by
  let hmem : MemLp ((Set.Ioc (0 : ℝ) t.val).indicator (fun s : ℝ => u.1 s))
      p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    (Lp.memLp u).indicator measurableSet_Ioc.nullMeasurableSet
  unfold rn174bTimeRestrict
  exact hmem.coeFn_toLp

private theorem rn174b_sourceTime_ae_to_evolution
    {T : ℝ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {f g : ℝ → E} (hf : Measurable f) (hg : Measurable g)
    (h : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => g t.val) := by
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Ioo (0 : ℝ) T → f x = g x := by
    exact (ae_restrict_iff' measurableSet_Ioo).mp h
  have hnull : volume {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) T → f x = g x)} = 0 :=
    ae_iff.mp hreal
  have hbad : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | f t.val ≠ g t.val} := by
    exact (measurableSet_eq_fun (hf.comp measurable_subtype_coe)
      (hg.comp measurable_subtype_coe)).compl
  have hsubset :
      Subtype.val '' {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | f t.val ≠ g t.val} ⊆
        {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) T → f x = g x)} := by
    rintro x ⟨t, ht, rfl⟩
    change ¬ (t.val ∈ Set.Ioo (0 : ℝ) T → f t.val = g t.val)
    intro hEq
    exact ht (hEq t.property)
  apply ae_iff.mpr
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply 0 T _ hbad]
  exact measure_mono_null hsubset hnull

private theorem rn174b_source_path_to_evolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure T] fun r =>
          if hr : r ∈ Set.Ioo 0 T then
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => U.interior t := by
  let _ : MeasurableSpace (PParabolic.FunctionSpaces.ValueLp D) := borel _
  let _ : BorelSpace (PParabolic.FunctionSpaces.ValueLp D) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp D) :=
    PParabolic.FunctionSpaces.Internal.separableSpace_valueLp D
  let κ : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun r =>
    ⟨min T (max 0 r), le_min hT.le (le_max_left 0 r), min_le_left _ _⟩
  have hκcontinuous : Continuous κ :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
      (fun r => ⟨le_min hT.le (le_max_left 0 r), min_le_left _ _⟩)
  let g : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun r =>
    if hr : r ∈ Set.Ioo 0 T then U (κ r) else 0
  have hg : Measurable g := by
    exact Measurable.ite measurableSet_Ioo
      (U.continuous.comp hκcontinuous).measurable measurable_const
  have hκtime (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) : κ t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
    apply Subtype.ext
    change min T (max 0 t.val) = t.val
    rw [max_eq_right t.property.1.le, min_eq_right t.property.2.le]
  have hsource : (fun r : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] g := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T u, hPath] with r hinc hpath
    by_cases hr : r ∈ Set.Ioo 0 T
    · have hpath' : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r =
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) := by
        simpa only [dif_pos hr] using hpath
      have hκr : κ r = PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩ := by
        apply Subtype.ext
        change min T (max 0 r) = r
        rw [max_eq_right hr.1.le, min_eq_right hr.2.le]
      calc
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r) =
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r := hinc.symm
        _ = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) := hpath'
        _ = g r := by simp only [g, dif_pos hr, hκr]
    · have hpath' : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r = 0 := by
        simpa only [dif_neg hr] using hpath
      calc
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r) =
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r := hinc.symm
        _ = 0 := hpath'
        _ = g r := by simp only [g, dif_neg hr]
  have hfm : Measurable (fun r : ℝ =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r)) := by
    exact ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable u)).measurable
  have hevolution := rn174b_sourceTime_ae_to_evolution hfm hg hsource
  filter_upwards [hevolution] with t ht
  have hgtime : g t.val = U.interior t := by
    change (if ht : t.val ∈ Set.Ioo 0 T then U (κ t.val) else 0) = _
    rw [dif_pos t.property, hκtime t]
    rfl
  exact ht.trans hgtime

private theorem rn174b_source_weak_to_evolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakSource : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T →
      (∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ r : ℝ,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u r)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  intro v φ hφ hφc hφs
  have hpair : (fun r : ℝ =>
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u r)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun r => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T u] with r hr
    exact congrArg (fun z : PParabolic.FunctionSpaces.ValueLp D =>
      inner ℝ z (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r) hr
  have hsource := hweakSource v φ hφ hφc hφs
  have hsource' : (∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
      -(∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) := by
    have hpairInt :
        (∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u r)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
        (∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) :=
      integral_congr_ae hpair
    exact hsource.trans (congrArg Neg.neg hpairInt)
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T := by
        symm
        calc
          ∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T =
            ∫ r in Set.Ioo (0 : ℝ) T, G.1 r v * φ r := rfl
          _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
                symm
                exact integral_subtype_comap measurableSet_Ioo
                  (fun r : ℝ => G.1 r v * φ r)
    _ = -(∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) := hsource'
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          congr 1
          calc
            (∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
                ∫ r in Set.Ioo (0 : ℝ) T,
                  inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
                    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r := rfl
            _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
                inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
                  symm
                  exact integral_subtype_comap measurableSet_Ioo
                    (fun r : ℝ => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
                      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r)

private theorem rn174b_neg_eval_evolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) (v : PParabolic.MixedGraph p hD) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => (-G).1 t.val v) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => -(G.1 t.val v) := by
  have hsource : (fun t : ℝ => (-G).1 t v) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun t => -(G.1 t v) := by
    filter_upwards [Lp.coeFn_neg G] with t ht
    exact congrArg (fun f : StrongDual ℝ (PParabolic.MixedGraph p hD) => f v) ht
  have hfm : Measurable (fun t : ℝ => (-G).1 t v) := by
    have hsm := StronglyMeasurable.apply_continuousLinearMap
      (Lp.stronglyMeasurable (-G)) v
    exact hsm.measurable
  have hgm : Measurable (fun t : ℝ => -(G.1 t v)) := by
    have hsm := (continuous_neg.comp_stronglyMeasurable
      (StronglyMeasurable.apply_continuousLinearMap
        (Lp.stronglyMeasurable G) v))
    exact hsm.measurable
  have hEvolution := rn174b_sourceTime_ae_to_evolution hfm hgm hsource
  filter_upwards [hEvolution] with t ht
  exact congrArg (fun f : ℝ => f) ht

private theorem rn174b_neg_inclusion_source {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (fun t : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun t => -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t)) := by
  have hnegMap : PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T (-u) =
      -PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u :=
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T).toLinearMap.toAddMonoidHom.map_neg u
  have hmapAE : (fun t : ℝ =>
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T (-u) : ℝ → PParabolic.FunctionSpaces.ValueLp D) t) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure T] fun t =>
          -(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t) := by
    filter_upwards [Lp.coeFn_neg (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u)] with t ht
    change (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T (-u)).1 t =
      -(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u).1 t
    exact (congrArg (fun f : PParabolic.FunctionSpaces.Internal.sourceTimeH (D := D) p T => f.1 t) hnegMap).trans ht
  filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T (-u),
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T u, hmapAE] with t hleft hright hmap
  have hright' : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) t =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t) := hright
  calc
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t) =
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T (-u) : ℝ → PParabolic.FunctionSpaces.ValueLp D) t := hleft.symm
    _ = -(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t) := hmap
    _ = -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t)) := congrArg Neg.neg hright'

private theorem rn174b_neg_inclusion_evolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t =>
          -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) := by
  let _ : MeasurableSpace (PParabolic.FunctionSpaces.ValueLp D) := borel _
  let _ : BorelSpace (PParabolic.FunctionSpaces.ValueLp D) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp D) :=
    PParabolic.FunctionSpaces.Internal.separableSpace_valueLp D
  have hfm : Measurable (fun t : ℝ =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t)) := by
    exact ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable (-u))).measurable
  have hgm : Measurable (fun t : ℝ =>
      -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))) := by
    exact (continuous_neg.comp_stronglyMeasurable
      ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp_stronglyMeasurable
        (Lp.stronglyMeasurable u))).measurable
  exact rn174b_sourceTime_ae_to_evolution hfm hgm
    (rn174b_neg_inclusion_source p hD u)
private theorem rn174b_weak_identity_negated {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
          fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, (-G).1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  intro v φ hφ hφc hφs
  have hGneg := rn174b_neg_eval_evolution p hD G v
  have hUneg : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => (-U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    filter_upwards [rn174b_neg_inclusion_evolution p hD u, hU] with t ht hUt
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val) =
          -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) := ht
      _ = -(U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := congrArg Neg.neg hUt
      _ = (-U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := rfl
  have hleftAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      (-G).1 t.val v * φ t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        fun t => -(G.1 t.val v * φ t.val) := by
    filter_upwards [hGneg] with t ht
    calc
      (-G).1 t.val v * φ t.val = -(G.1 t.val v) * φ t.val :=
        congrArg (fun x : ℝ => x * φ t.val) ht
      _ = -(G.1 t.val v * φ t.val) := by ring
  have hrightAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t =>
            -(inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val) := by
    filter_upwards [hUneg, hU] with t ht hUt
    have hI : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val) =
        -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) := by
      calc
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val) =
            (-U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := ht
        _ = -(U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := rfl
        _ = -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) :=
          congrArg Neg.neg hUt.symm
    calc
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val =
        inner ℝ (-(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val :=
            congrArg (fun x : PParabolic.FunctionSpaces.ValueLp D =>
              inner ℝ x (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val) hI
      _ = -(inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val) := by simp
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (-G).1 t.val v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, -(G.1 t.val v * φ t.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := integral_congr_ae hleftAE
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := integral_neg _
  have hright : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          -(inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := integral_congr_ae hrightAE
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := integral_neg _
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, (-G).1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := hleft
    _ = -(-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := congrArg Neg.neg (hweak v φ hφ hφc hφs)
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := (congrArg Neg.neg hright).symm

private def rn174bZeroIntervalW1Infinity {T : ℝ} :
    PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T :=
  { toFun := fun _ => 0
    weakDeriv := fun _ => 0
    memLp_value := MemLp.zero
    memLp_weakDeriv := MemLp.zero
    weak_identity := by
      intro φ hφ hφc hφs
      simp }

private def rn174bAffineIntervalW1Infinity {T : ℝ} (hT : 0 < T)
    (M : ℝ) (hM : 0 ≤ M) : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T := by
  refine ⟨(fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => M * τ.val),
    (fun _ : PParabolic.FunctionSpaces.Evolution.Time 0 T => M), ?_, ?_, ?_⟩
  · apply MemLp.of_bound (p := ∞)
      (continuous_const.mul continuous_subtype_val).aestronglyMeasurable (M*T)
    filter_upwards [] with τ
    change ‖M * τ.val‖ ≤ M * T
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM,
      abs_of_nonneg τ.property.1.le]
    exact mul_le_mul_of_nonneg_left τ.property.2.le hM
  · exact memLp_const M
  · intro φ hφ _hφc hφs
    have h0 : φ 0 = 0 := by
      by_contra hne
      have hsupp : (0 : ℝ) ∈ Function.support φ := by
        change φ 0 ≠ 0
        exact hne
      have hzero := hφs (subset_closure hsupp)
      simp at hzero
    have hTzero : φ T = 0 := by
      by_contra hne
      have hsupp : T ∈ Function.support φ := by
        change φ T ≠ 0
        exact hne
      have hzero := hφs (subset_closure hsupp)
      simp at hzero
    have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hφcont : Continuous φ := hφ.continuous
    have hφderiv : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
    have hderivProduct : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt ((fun y : ℝ => M*y) * φ)
          (M*φ x + (M*x)*deriv φ x) x := by
      intro x hx
      have hlinear : HasDerivAt (fun y : ℝ => M*y) M x := by
        simpa [mul_comm] using (hasDerivAt_id x).const_mul M
      simpa [mul_assoc] using hlinear.mul (hφdiff x).hasDerivAt
    have hprod : (∫ x in (0 : ℝ)..T,
        M*φ x + (M*x)*deriv φ x) =
        (M*T)*φ T - (M*0)*φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderivProduct
        (((continuous_const.mul hφcont).add
          ((continuous_const.mul continuous_id).mul hφderiv)).intervalIntegrable 0 T)
    have hparts : (∫ x in (0 : ℝ)..T, M * φ x) +
        (∫ x in (0 : ℝ)..T, (M*x) * deriv φ x) = 0 := by
      have hadd : (∫ x in (0 : ℝ)..T, M*φ x + (M*x)*deriv φ x) =
          (∫ x in (0 : ℝ)..T, M*φ x) +
            (∫ x in (0 : ℝ)..T, (M*x)*deriv φ x) :=
        intervalIntegral.integral_add
          ((continuous_const.mul hφcont).intervalIntegrable 0 T)
          (((continuous_const.mul continuous_id).mul hφderiv).intervalIntegrable 0 T)
      rw [← hadd]
      simpa [h0, hTzero] using hprod
    have hbyParts : (∫ x in (0 : ℝ)..T, (M*x) * deriv φ x) =
        -(∫ x in (0 : ℝ)..T, M * φ x) := by linarith
    have htime : (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (M*τ.val) * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ x in (0 : ℝ)..T, (M*x) * deriv φ x := by
      calc
        _ = ∫ x in Set.Ioo (0 : ℝ) T, (M*x) * deriv φ x := by
          simpa [PParabolic.FunctionSpaces.Evolution.timeMeasure] using
            (integral_subtype_comap measurableSet_Ioo
              (fun x : ℝ => (M*x) * deriv φ x))
        _ = ∫ x in Set.Ioc (0 : ℝ) T, (M*x) * deriv φ x := by
          apply setIntegral_congr_set
          exact Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := 0) (b := T)
        _ = ∫ x in (0 : ℝ)..T, (M*x) * deriv φ x :=
          (intervalIntegral.integral_of_le hT.le).symm
    have htime' : (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        M * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ x in (0 : ℝ)..T, M * φ x := by
      calc
        _ = ∫ x in Set.Ioo (0 : ℝ) T, M * φ x := by
          simpa [PParabolic.FunctionSpaces.Evolution.timeMeasure] using
            (integral_subtype_comap measurableSet_Ioo (fun x : ℝ => M * φ x))
        _ = ∫ x in Set.Ioc (0 : ℝ) T, M * φ x := by
          apply setIntegral_congr_set
          exact Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := 0) (b := T)
        _ = ∫ x in (0 : ℝ)..T, M * φ x :=
          (intervalIntegral.integral_of_le hT.le).symm
    calc
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T, (M*τ.val) * deriv φ τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ x in (0 : ℝ)..T, (M*x) * deriv φ x := htime
      _ = -(∫ x in (0 : ℝ)..T, M * φ x) := hbyParts
      _ = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T, M * φ τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by rw [← htime']

private theorem rn174b_contact_positive_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X)
    (hcontact : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * (P u y - d.psiExtension y) = 0) :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * max (P u y) 0 = 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y * max (P u y) 0 ≤ 0) := by
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  have hcontact' : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * max (P u y) 0 = 0 := by
    filter_upwards [hself, hcontact] with y hyQ hycontact
    by_cases hpositive : 0 < P u y
    · have hstrict : d.psiExtension y < P u y :=
        lt_of_le_of_lt (d.psi_nonpos y hyQ) hpositive
      have hgap : 0 < P u y - d.psiExtension y := sub_pos.mpr hstrict
      have hmu : mu y = 0 := (mul_eq_zero.mp hycontact).resolve_right
        (ne_of_gt hgap)
      simp [max_eq_left hpositive.le, hmu]
    · simp [max_eq_right (le_of_not_gt hpositive)]
  have hq : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y * max (P u y) 0 ≤ 0 := by
    have hq0 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y ≤ 0 := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), d.q y ≤ 0
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact d.q_nonpos
    filter_upwards [hq0] with y hy
    exact mul_nonpos_of_nonpos_of_nonneg hy (le_max_right _ _)
  exact ⟨hcontact', hq⟩

private theorem rn174b_positive_value {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : rn174bValueRepSpec d P) (u : d.X) :
    P (rn174bPositivePart d (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => max (P u y) 0 := by
  unfold rn174bValueRepSpec at hP
  let hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let v := rn174bPositivePart d hD u
  have hPu : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x := hP u
  have hPv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v.val t) x := hP v
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = max (P u (x,t)) 0 := by
    filter_upwards [hPv, hPu,
      (show (v : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p hD (u.val t) from by
          simpa only [v, rn174bPositivePart] using
            PParabolic.Obstacle.Internal.sourceTimePositivePart_ae d.dimension_pos p hD d.T d.T_pos u)]
      with t hPt hPxt hplus
    filter_upwards [hPt, hPxt, (u.val t).property,
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec d.dimension_pos p hD (u.val t)).2.1]
      with x hPt hPxt hvalue hplusValue
    have hvalueClass : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x =
        (u.val t).val.fst.val.fst x := by
      exact congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
        (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply n p d.D hD (u.val t))
    have hPval : P u (x,t) = (u.val t).val.snd x := by
      calc
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x := hPxt
        _ = (u.val t).val.fst.val.fst x := hvalueClass
        _ = (u.val t).val.snd x := hvalue
    have hplusGraph : v.val t = PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p hD (u.val t) :=
      hplus
    have hplusClass : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v.val t) x =
        (v.val t).val.fst.val.fst x := by
      exact congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
        (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply n p d.D hD (v.val t))
    have hplusRaw : (v.val t).val.fst.val.fst x =
        max ((u.val t).val.snd x) 0 := by
      calc
        (v.val t).val.fst.val.fst x =
            (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p hD (u.val t)).val.fst.val.fst x := by
              exact congrArg (fun z : PParabolic.MixedGraph p hD => z.val.fst.val.fst x)
                hplusGraph
        _ = max ((u.val t).val.snd x) 0 := hplusValue
    calc
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v.val t) x := hPt
      _ = (v.val t).val.fst.val.fst x := hplusClass
      _ = max ((u.val t).val.snd x) 0 := hplusRaw
      _ = max (P u (x,t)) 0 :=
        congrArg (fun r : ℝ => max r 0) hPval.symm
  let rhs : PParabolic.Space n × ℝ → ℝ := fun y => max (P u y) 0
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | P v y = rhs y} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable (P v)).measurable
    exact Measurable.max (Lp.stronglyMeasurable (P u)).measurable
      measurable_const
  have hprod : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P v y = rhs y := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T), _
    exact (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hsections)
  change ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P v y = max (P u y) 0
  exact hprod

private theorem rn174b_spatial_positive_eq_negativeLevel {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u : PParabolic.MixedGraph p hD) :
    PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ (-u) =
      PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD u := by
  apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
  apply Lp.ext
  have hneg :=
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD
      ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ (-u)).1
  have hpos := (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD u).1
  have hnegClass : (-u).val.snd = -u.val.snd := by rfl
  have hnegValue : ((-u).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => -u.val.snd x := by
    rw [hnegClass]
    exact Lp.coeFn_neg u.val.snd
  change (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD
      ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ (-u)).val.snd =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD u).val.snd
  filter_upwards [hneg, hpos, hnegValue] with x hn' hp' hminus
  calc
    (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD
      ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ (-u)).val.snd x =
        max (-0 - (-u).val.snd x) 0 := hn'
    _ = max (u.val.snd x) 0 := by rw [hminus]; simp
    _ = (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD u).val.snd x := hp'.symm

private theorem rn174b_zeroMovingNegative_eq_positive {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (hT : 0 < T) (u z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (hz : (z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT
        (fun _ => 0) (fun _ => le_rfl) (-u)) :
    z = PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u := by
  apply Lp.ext
  have hcoeff : (z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u : ℝ → PParabolic.MixedGraph p hD) := by
    filter_upwards [hz, Lp.coeFn_neg u,
      PParabolic.Obstacle.Internal.sourceTimePositivePart_ae hn p hD T hT u] with t hzt hneg hpos
    calc
      z t = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT
          (fun _ => 0) (fun _ => le_rfl) (-u) t := hzt
      _ = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD
          ⟨(0 : ℝ), by norm_num⟩ ((-u).1 t) := by
            simp [PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart, PParabolic.Obstacle.Internal.sourceTimeMovingLevel]
      _ = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD
          ⟨(0 : ℝ), by norm_num⟩ (-(u.1 t)) :=
            congrArg (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD
              ⟨(0 : ℝ), by norm_num⟩) hneg
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u.1 t) :=
            rn174b_spatial_positive_eq_negativeLevel hn p hD (u.1 t)
      _ = PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u t := hpos.symm
  exact hcoeff

private def rn174bC11WeakSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (du : d.XStar) : Prop :=
  ∀ (v : PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ r : ℝ, du.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u r)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T)

private def rn174bC11PathSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : Prop :=
  (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T u : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    fun r => if hr : r ∈ Set.Ioo 0 d.T then
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0

private theorem rn174b_restricted_value_gradient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : rn174bValueRepSpec d P) (hG : rn174bGradientRepSpec d G)
    (v : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (P (rn174bTimeRestrict d v t) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) t.val then P v y else 0) ∧
    (G (rn174bTimeRestrict d v t) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) t.val then G v y else 0) := by
  unfold rn174bValueRepSpec at hP
  unfold rn174bGradientRepSpec at hG
  let hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have htime : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (rn174bTimeRestrict d v t).1 s =
        if s ∈ Set.Ioc (0 : ℝ) t.val then v.1 s else 0 := by
    filter_upwards [rn174bTimeRestrict_ae d v t] with s hs
    by_cases hst : s ∈ Set.Ioc (0 : ℝ) t.val
    · have hs' := hs.trans (Set.indicator_of_mem hst (fun r => v.1 r))
      simpa only [if_pos hst] using hs'
    · have hs' := hs.trans (Set.indicator_of_notMem hst (fun r => v.1 r))
      simpa only [if_neg hst] using hs'
  have hPzeroClass : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
      (0 : PParabolic.MixedGraph p hD) = 0 := map_zero _
  have hPzero : (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
      (0 : PParabolic.MixedGraph p hD) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] 0 := by
    rw [hPzeroClass]
    exact Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
  have hGzeroClass : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (0 : d.V) = 0 := map_zero _
  have hGzero : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (0 : d.V) :
      PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] 0 := by
    rw [hGzeroClass]
    exact Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
  have hPsections : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P (rn174bTimeRestrict d v t) (x,s) =
        (if s ∈ Set.Ioc (0 : ℝ) t.val then P v (x,s) else 0) := by
    filter_upwards [hP (rn174bTimeRestrict d v t), hP v, htime] with s hPr hPv ht
    filter_upwards [hPr, hPv, hPzero] with x hPr hPv hzeroP
    by_cases hst : s ∈ Set.Ioc (0 : ℝ) t.val
    · have hgraph : (rn174bTimeRestrict d v t).1 s = v.1 s := by
        simpa [hst] using ht
      calc
        P (rn174bTimeRestrict d v t) (x,s) =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD ((rn174bTimeRestrict d v t).1 s) x := hPr
        _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v.1 s) x := by
              exact congrArg (fun z : PParabolic.MixedGraph p hD =>
                PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD z x) hgraph
        _ = P v (x,s) := hPv.symm
        _ = if s ∈ Set.Ioc (0 : ℝ) t.val then P v (x,s) else 0 := by
              simp [hst]
    · have hzero : (rn174bTimeRestrict d v t).1 s = 0 := by
        simpa [hst] using ht
      calc
        P (rn174bTimeRestrict d v t) (x,s) =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD ((rn174bTimeRestrict d v t).1 s) x := hPr
        _ = 0 := by rw [hzero]; exact hzeroP
        _ = if s ∈ Set.Ioc (0 : ℝ) t.val then P v (x,s) else 0 := by
              simp [hst]
  have hGsections : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (rn174bTimeRestrict d v t) (x,s) =
        (if s ∈ Set.Ioc (0 : ℝ) t.val then G v (x,s) else 0) := by
    filter_upwards [hG (rn174bTimeRestrict d v t), hG v, htime] with s hGr hGv ht
    filter_upwards [hGr, hGv, hGzero] with x hGr hGv hzeroG
    by_cases hst : s ∈ Set.Ioc (0 : ℝ) t.val
    · have hgraph : (rn174bTimeRestrict d v t).1 s = v.1 s := by
        simpa [hst] using ht
      calc
        G (rn174bTimeRestrict d v t) (x,s) =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((rn174bTimeRestrict d v t).1 s) x := hGr
        _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.1 s) x := by
              exact congrArg (fun z : PParabolic.MixedGraph p hD =>
                PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d z x) hgraph
        _ = G v (x,s) := hGv.symm
        _ = if s ∈ Set.Ioc (0 : ℝ) t.val then G v (x,s) else 0 := by
              simp [hst]
    · have hzero : (rn174bTimeRestrict d v t).1 s = 0 := by
        simpa [hst] using ht
      calc
        G (rn174bTimeRestrict d v t) (x,s) =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((rn174bTimeRestrict d v t).1 s) x := hGr
        _ = 0 := by rw [hzero]; exact hzeroG
        _ = if s ∈ Set.Ioc (0 : ℝ) t.val then G v (x,s) else 0 := by
              simp [hst]
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hPset : MeasurableSet {y : PParabolic.Space n × ℝ |
      P (rn174bTimeRestrict d v t) y =
        if y.2 ∈ Set.Ioc (0 : ℝ) t.val then P v y else 0} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    exact Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      (Lp.stronglyMeasurable (P v)).measurable measurable_const
  have hGset : MeasurableSet {y : PParabolic.Space n × ℝ |
      G (rn174bTimeRestrict d v t) y =
        if y.2 ∈ Set.Ioc (0 : ℝ) t.val then G v y else 0} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    exact Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      (Lp.stronglyMeasurable (G v)).measurable measurable_const
  constructor
  · change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T), _
    exact (Measure.ae_prod_iff_ae_ae hPset).mpr
      ((Measure.ae_ae_comm hPset).mpr hPsections)
  · change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T), _
    exact (Measure.ae_prod_iff_ae_ae hGset).mpr
      ((Measure.ae_ae_comm hGset).mpr hGsections)

private theorem rn174b_restrictedPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (f : d.XStar)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∫ r : ℝ, f.1 r ((rn174bTimeRestrict d u t).1 r)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  let g : ℝ → ℝ := fun r => f.1 r (u.1 r)
  have hcut : (fun r : ℝ => f.1 r ((rn174bTimeRestrict d u t).1 r)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (Set.Ioc (0 : ℝ) t.val).indicator g := by
    filter_upwards [rn174bTimeRestrict_ae d u t] with r hr
    by_cases hmem : r ∈ Set.Ioc (0 : ℝ) t.val
    · have htest : (rn174bTimeRestrict d u t).1 r = u.1 r := by
        simpa only [Set.indicator_of_mem hmem] using hr
      have hright : (Set.Ioc (0 : ℝ) t.val).indicator g r =
          f.1 r (u.1 r) := by
        simp only [Set.indicator_of_mem hmem, g]
      exact (congrArg (fun w : d.V => f.1 r w) htest).trans hright.symm
    · have htest : (rn174bTimeRestrict d u t).1 r = 0 := by
        simpa only [Set.indicator, if_neg hmem] using hr
      have hleft : f.1 r ((rn174bTimeRestrict d u t).1 r) = 0 := by
        calc
          f.1 r ((rn174bTimeRestrict d u t).1 r) = f.1 r (0 : d.V) :=
            congrArg (fun w : d.V => f.1 r w) htest
          _ = 0 := map_zero (f.1 r)
      have hright : (Set.Ioc (0 : ℝ) t.val).indicator g r = 0 := by
        simp [Set.indicator, hmem]
      exact hleft.trans hright.symm
  calc
    (∫ r : ℝ, f.1 r ((rn174bTimeRestrict d u t).1 r)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ r : ℝ, (Set.Ioc (0 : ℝ) t.val).indicator g r
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_congr_ae hcut
    _ = ∫ r in Set.Ioo (0 : ℝ) d.T,
        (Set.Ioc (0 : ℝ) t.val).indicator g r := rfl
    _ = ∫ r in Set.Ioc (0 : ℝ) t.val, g r := by
      rw [setIntegral_indicator measurableSet_Ioc]
      apply setIntegral_congr_set
      filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))
        (a := (0 : ℝ)) (b := t.val)] with r hr
      change (r ∈ Set.Ioo (0 : ℝ) d.T ∧ r ∈ Set.Ioc 0 t.val) ↔
        r ∈ Set.Ioc 0 t.val
      have hio : r ∈ Set.Ioo (0 : ℝ) t.val ↔ r ∈ Set.Ioc 0 t.val :=
        hr
      constructor
      · exact And.right
      · intro h
        have hr' := hio.mpr h
        exact ⟨⟨hr'.1, hr'.2.trans_le t.property.2⟩, h⟩
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f.1 τ.val (u.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
      calc
        _ = ∫ r in (0 : ℝ)..t.val, g r :=
          (intervalIntegral.integral_of_le t.property.1).symm
        _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            f.1 τ.val (u.1 τ.val)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
          exact (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp
            (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t t.property.1 g).symm


private theorem rn174b_source_ae_ioc {T t : ℝ} (htT : t ≤ T)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioc (0 : ℝ) t → f x = g x := by
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Ioo (0 : ℝ) T → f x = g x :=
    (ae_restrict_iff' measurableSet_Ioo).mp hfg
  have hleft : Set.Ioo (0 : ℝ) t =ᵐ[volume] Set.Ioc (0 : ℝ) t :=
    Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := t)
  have hrestricted : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Ioc (0 : ℝ) t → f x = g x := by
    filter_upwards [hreal, hleft] with x hreal hx hmem
    have hmem' : x ∈ Set.Ioo (0 : ℝ) t := hx.mpr hmem
    have hTmem : x ∈ Set.Ioo (0 : ℝ) T :=
      ⟨hmem'.1, lt_of_lt_of_le hmem'.2 htT⟩
    exact hreal hTmem
  exact hrestricted

private theorem rn174b_dualPair_ae {T : ℝ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f g : ℝ → StrongDual ℝ V} {v w : ℝ → V}
    (hfg : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g)
    (hvw : v =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] w) :
    (fun t => f t (v t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun t => g t (w t) := by
  filter_upwards [hfg, hvw] with t hft hvt
  rw [hft, hvt]

private theorem rn174b_sliceIntegral_congr {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] g) :
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f τ.val
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
    ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, g τ.val
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
    t t.property.1]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
    t t.property.1]
  calc
    (∫ r in (0 : ℝ)..t.val, f r) =
        ∫ r in Set.Ioc (0 : ℝ) t.val, f r :=
          intervalIntegral.integral_of_le t.property.1
    _ = ∫ r in Set.Ioc (0 : ℝ) t.val, g r :=
          setIntegral_congr_ae measurableSet_Ioc
            (rn174b_source_ae_ioc t.property.2 hfg)
    _ = ∫ r in (0 : ℝ)..t.val, g r :=
          (intervalIntegral.integral_of_le t.property.1).symm

private def rn174bEndpointEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ℝ :=
  (1 / 2 : ℝ) * ‖Lp.posPart (U t)‖ ^ 2

private def rn174bEndpointTest {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (du : d.XStar)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ℝ :=
  ∫ r : ℝ, du.1 r
    ((rn174bTimeRestrict d
      (rn174bPositivePart d (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u) t).1 r)
    ∂PParabolic.FunctionSpaces.timeMeasure d.T

attribute [local irreducible] rn174bEndpointEnergy

private theorem rn174b_positiveEndpointEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (du : d.XStar)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hweak : rn174bC11WeakSource d u du)
    (hPath : rn174bC11PathSource d u U)
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    rn174bEndpointEnergy d U t = rn174bEndpointTest d u du t := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let hweakE := rn174b_source_weak_to_evolution p hD u du hweak
  let hpathE := rn174b_source_path_to_evolution p hD d.T_pos u U hPath
  let hweakNeg := rn174b_weak_identity_negated p hD u du U hweakE hpathE
  have hpathNeg : (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 τ.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun τ =>
      (-U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) := by
    filter_upwards [rn174b_neg_inclusion_evolution p hD u, hpathE] with τ hneg hU
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-u).1 τ.val) =
          -(PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 τ.val)) := hneg
      _ = -(U (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) := congrArg Neg.neg hU
      _ = (-U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) := rfl
  let C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ℝ) := 0
  have hC : (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      rn174bZeroIntervalW1Infinity.toFun τ) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun τ => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) := by
    filter_upwards [] with τ
    rfl
  have hCnonneg : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, 0 ≤ C τ := by
    intro τ
    simp [C]
  have hC191 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191_timeDependentBoundaryTruncation
    d.dimension_pos p hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T_pos (-u) (-du)
    hweakNeg (-U) hpathNeg rn174bZeroIntervalW1Infinity C hC hCnonneg
  rcases hC191 with ⟨z, hz, _hshared, _hgrad, hEnergy⟩
  have hzpos := rn174b_zeroMovingNegative_eq_positive d.dimension_pos p hD
    d.T_pos u z hz
  have hzposAE : (z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (rn174bPositivePart d hD u : ℝ → PParabolic.MixedGraph p hD) := by
    unfold rn174bPositivePart
    exact Lp.ext_iff.mp hzpos
  have hmove : (fun r : ℝ =>
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
        C hCnonneg (-u) r) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (rn174bPositivePart d hD u : ℝ → PParabolic.MixedGraph p hD) :=
    hz.symm.trans hzposAE
  have hdouble : (fun r : ℝ => -((-du).1 r)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] du.1 := by
    filter_upwards [Lp.coeFn_neg du] with r h
    calc
      -((-du).1 r) = -(-du.1 r) := congrArg Neg.neg h
      _ = du.1 r := neg_neg _
  have hintegrand : (fun r : ℝ => -((-du).1 r)
      (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
        C hCnonneg (-u) r)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => du.1 r ((rn174bPositivePart d hD u).1 r) := by
    filter_upwards [hdouble, hmove] with r hdu hm
    calc
      -((-du).1 r)
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
            C hCnonneg (-u) r) =
        du.1 r (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
            C hCnonneg (-u) r) := by
          exact congrArg (fun f : StrongDual ℝ (PParabolic.MixedGraph p hD) =>
            f (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
              C hCnonneg (-u) r)) hdu
      _ = du.1 r ((rn174bPositivePart d hD u).1 r) :=
        congrArg (du.1 r) hm
  have hslice := rn174b_sliceIntegral_congr d t hintegrand
  have henergy := hEnergy (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t t.property.1
  have hA : rn174bEndpointEnergy d U t =
      (1 / 2 : ℝ) * ‖Lp.posPart (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) -
        (-U) t)‖ ^ 2 := by
    simp [rn174bEndpointEnergy, C]
  have hB : (1 / 2 : ℝ) * ‖Lp.posPart
      (-(C (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) -
        (-U) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos))‖ ^ 2 = 0 := by
    have harg : -(C (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) •
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) -
        (-U) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
      simp [C, hU0]
    have hposzero : Lp.posPart (0 : PParabolic.FunctionSpaces.ValueLp d.D) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_posPart (0 : PParabolic.FunctionSpaces.ValueLp d.D),
        Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure d.D)] with x hp hz
      rw [hp, hz]
      simp
    rw [harg, hposzero]
    simp
  have hRhs :
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        (-(-du).1 τ.val - rn174bZeroIntervalW1Infinity.weakDeriv τ •
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)))
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
            C hCnonneg (-u) τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        -((-du).1 τ.val)
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
            C hCnonneg (-u) τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
    apply integral_congr_ae
    filter_upwards [] with τ
    simp [rn174bZeroIntervalW1Infinity]
  have henergy' : rn174bEndpointEnergy d U t =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        -((-du).1 τ.val)
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
            C hCnonneg (-u) τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
    calc
      rn174bEndpointEnergy d U t =
          (1 / 2 : ℝ) * ‖Lp.posPart (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - (-U) t)‖ ^ 2 := hA
      _ = (1 / 2 : ℝ) * ‖Lp.posPart (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - (-U) t)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖Lp.posPart (-(C (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) •
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) -
            (-U) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos))‖ ^ 2 := by rw [hB]; ring
      _ = _ := henergy
      _ = _ := hRhs
  have henergyExplicit : (1 / 2 : ℝ) * ‖Lp.posPart (U t)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        -((-du).1 τ.val)
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
            C hCnonneg (-u) τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
    calc
      (1 / 2 : ℝ) * ‖Lp.posPart (U t)‖ ^ 2 = rn174bEndpointEnergy d U t := by
        unfold rn174bEndpointEnergy
        rfl
      _ = _ := henergy'
  change rn174bEndpointEnergy d U t = rn174bEndpointTest d u du t
  unfold rn174bEndpointEnergy rn174bEndpointTest
  calc
    (1 / 2 : ℝ) * ‖Lp.posPart (U t)‖ ^ 2 =
        ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          -((-du).1 τ.val)
            (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
              C hCnonneg (-u) τ.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := henergyExplicit
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        du.1 τ.val ((rn174bPositivePart d hD u).1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := hslice
    _ = rn174bEndpointTest d u du t := by
          unfold rn174bEndpointTest
          exact (rn174b_restrictedPairing d
            (rn174bPositivePart d (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u) du t).symm

private theorem rn174b_inclusionPositivePart {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (z : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z) =
      Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) := by
  apply Lp.ext
  have hincl : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z = z.val.snd := rfl
  filter_upwards [(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z).1,
    Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)] with x hx hp
  change (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.snd x =
    (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) x
  calc
    _ = max (z.val.snd x) 0 := hx
    _ = max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) x) 0 := by rw [hincl]
    _ = (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) x := hp.symm


private theorem rn174b_movingPositivePart_zero_implies_lower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : rn174bValueRepSpec d P) (u : d.X)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T u : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo 0 d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) else 0)
    (M : ℝ)
    (hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      Lp.posPart (-((M * t.val) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t) = 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ -(M * y.2) := by
  unfold rn174bValueRepSpec at hP
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let one := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)
  change (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[
    PParabolic.FunctionSpaces.timeMeasure d.T] fun r => if hr : r ∈ Set.Ioo 0 d.T then
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) else 0 at hPath
  have hOneConst : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun _ => (1 : ℝ) := by
    change (Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure d.D) (1 : ℝ) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] fun _ => (1 : ℝ)
    exact Lp.coeFn_const (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure d.D) (1 : ℝ)
  have hcoe : ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u :
      Lp (PParabolic.FunctionSpaces.ValueLp d.D) p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] fun s =>
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 s) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).coeFn_compLpL u
  have hTimeInterior : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, s ∈ Set.Ioo 0 d.T := by
    change ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) d.T)), s ∈ Set.Ioo 0 d.T
    exact self_mem_ae_restrict measurableSet_Ioo
  have hsections : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P u (x,s) ≥ -(M * s) := by
    filter_upwards [hP u, hPath, hcoe, hTimeInterior] with s hPu hpath hinc hs
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T :=
      ⟨s, le_of_lt hs.1, le_of_lt hs.2⟩
    have hU' : PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u s = U tc := by
      simpa [hs, tc, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hpath
    have hU : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 s) = U tc := hinc.symm.trans hU'
    let arg : PParabolic.FunctionSpaces.ValueLp d.D := -((M * s) • one) - U tc
    have hposFn := Lp.coeFn_posPart arg
    have hsub := Lp.coeFn_sub (-((M * s) • one)) (U tc)
    have hneg := Lp.coeFn_neg ((M * s) • one)
    have hmul := Lp.coeFn_smul (M * s) one
    have hinput : (arg : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        fun x => -(M * s) - U tc x := by
      filter_upwards [hsub, hneg, hmul, hOneConst] with x hsub hneg hmul hone
      have hmul' : ((M * s) • one) x = M * s * one x := by
        calc
          ((M * s) • one) x = (M * s) • one x := hmul
          _ = M * s * one x := by rw [smul_eq_mul]
      calc
        arg x = (-((M * s) • one)) x - U tc x := hsub
        _ = -(((M * s) • one) x) - U tc x := by
              exact congrArg (fun r : ℝ => r - U tc x) hneg
        _ = -(M * s * one x) - U tc x := by rw [hmul']
        _ = -(M * s) - U tc x := by rw [hone]; ring
    have hposzero : Lp.posPart arg = 0 := hzero tc
    have hposzeroFn : (Lp.posPart arg : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] 0 := by
      rw [hposzero]
      exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure d.D)
    filter_upwards [hPu, hposFn, hposzeroFn, hinput,
      (u.1 s).property] with x hPu hpos hposzero hinput hproperty
    have heq := congrArg (fun v : PParabolic.FunctionSpaces.ValueLp d.D => v x) hU
    have hscalar : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 s) x =
        (u.1 s).val.snd x := rfl
    have hUx : U tc x = (u.1 s).val.snd x := heq.symm.trans hscalar
    have hbar : -(M * s) - (u.1 s).val.snd x ≤ 0 := by
      have hmax : max (arg x) 0 = 0 := by
        calc
          max (arg x) 0 = (Lp.posPart arg) x := hpos.symm
          _ = 0 := hposzero
      have hargle : arg x ≤ 0 := by
        calc
          arg x ≤ max (arg x) 0 := le_max_left _ _
          _ = 0 := hmax
      rw [hinput] at hargle
      rw [hUx] at hargle
      exact hargle
    have hPvalue : P u (x,s) = (u.1 s).val.snd x := by
      calc
        P u (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.1 s) x := hPu
        _ = (u.1 s).val.fst.val.fst x := by
          exact congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
            (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply n p d.D hD (u.1 s))
        _ = (u.1 s).val.snd x := hproperty
    rw [hPvalue]
    linarith
  let rhs : PParabolic.Space n × ℝ → ℝ := fun y => -(M * y.2)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | P u y ≥ rhs y} := by
    change MeasurableSet {y : PParabolic.Space n × ℝ | rhs y ≤ P u y}
    exact measurableSet_le (measurable_neg.comp (measurable_const.mul measurable_snd))
      (Lp.stronglyMeasurable (P u)).measurable
  have hprod : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ rhs y := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T), P u y ≥ rhs y
    exact (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hsections)
  simpa [rhs] using hprod

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19_lower_from_endpoint_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x)
    (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T u : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo 0 d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) else 0)
    (M : ℝ)
    (hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      Lp.posPart (-((M * t.val) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t) = 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ -(M * y.2) := by
  let hPspec : Wiener.Resolutivity.Obstacle.rn174bValueRepSpec d P := by
    unfold Wiener.Resolutivity.Obstacle.rn174bValueRepSpec
    exact hP
  exact Wiener.Resolutivity.Obstacle.rn174b_movingPositivePart_zero_implies_lower d P hPspec u U hPath M hzero

private theorem rn174b_movingNegativeGradientMask {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : rn174bValueRepSpec d P) (hG : rn174bGradientRepSpec d G)
    (u z : d.X)
    (M : ℝ) (hM : 0 ≤ M)
    (hz : (z.1 : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos
          (fun s : Set.Icc (0 : ℝ) d.T => M * s.val)
          (fun s => mul_nonneg hM s.property.1) u) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      G z y = if P u y < -(M * y.2) then -G u y else 0 := by
  unfold rn174bValueRepSpec at hP
  unfold rn174bGradientRepSpec at hG
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let C : Set.Icc (0 : ℝ) d.T → ℝ := fun s => M * s.val
  have hinside : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, s ∈ Set.Ioo 0 d.T := by
    change ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) d.T)), s ∈ Set.Ioo 0 d.T
    exact self_mem_ae_restrict measurableSet_Ioo
  have hgrad := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_gradient_ae d.dimension_pos p
    hD d.T d.T_pos C (fun s => mul_nonneg hM s.property.1) u z hz
  have hsections : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G z (x,s) = if P u (x,s) < -(M * s) then -G u (x,s) else 0 := by
    filter_upwards [hgrad, hP u, hG u, hG z, hinside]
      with s hgrad hPu hGu hGz hs
    have hlevel := PParabolic.Obstacle.Internal.sourceTimeMovingLevel_agreesOn d.T_pos C
      (fun r => mul_nonneg hM r.property.1) hs
    have hlevel' : (PParabolic.Obstacle.Internal.sourceTimeMovingLevel d.T_pos C
        (fun r => mul_nonneg hM r.property.1) s).val = M * s := by
      simpa only [C] using hlevel
    filter_upwards [hgrad, hPu, hGu, hGz, (u.1 s).property] with x hgrad hPu hGu hGz hprop
    have hPvalue : P u (x,s) = (u.1 s).val.snd x := by
      calc
        P u (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.1 s) x := hPu
        _ = (u.1 s).val.fst.val.fst x := by
          exact congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
            (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply n p d.D hD (u.1 s))
        _ = (u.1 s).val.snd x := hprop
    have hGzvalue : G z (x,s) = (z.1 s).val.fst.val.snd x := by
      calc
        G z (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (z.1 s) x := hGz
        _ = (z.1 s).val.fst.val.snd x := by
          exact congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => g x)
            (@PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply n p d (z.1 s))
    have hGuvalue : G u (x,s) = (u.1 s).val.fst.val.snd x := by
      calc
        G u (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 s) x := hGu
        _ = (u.1 s).val.fst.val.snd x := by
          exact congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => g x)
            (@PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply n p d (u.1 s))
    have hgradValue : (z.1 s).val.fst.val.snd x =
        if (u.1 s).val.snd x < -(M * s)
          then -(u.1 s).val.fst.val.snd x else 0 := by
      simpa only [hlevel'] using hgrad
    calc
      G z (x,s) = (z.1 s).val.fst.val.snd x := hGzvalue
      _ = if (u.1 s).val.snd x < -(M * s)
          then -(u.1 s).val.fst.val.snd x else 0 := hgradValue
      _ = if P u (x,s) < -(M * s) then -G u (x,s) else 0 := by
            simp only [hPvalue, hGuvalue]
  let rhs : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if P u y < -(M * y.2) then -G u y else 0
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | G z y = rhs y} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable (G z)).measurable
    exact Measurable.ite
      (measurableSet_lt (Lp.stronglyMeasurable (P u)).measurable
        (measurable_neg.comp (measurable_const.mul measurable_snd)))
      (measurable_neg.comp (Lp.stronglyMeasurable (G u)).measurable)
      measurable_const
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hprod : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, G z y = rhs y := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T), _
    exact (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hsections)
  simpa [rhs] using hprod

private theorem rn174b_movingNegativeValue_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : rn174bValueRepSpec d P) (u z : d.X)
    (M : ℝ) (hM : 0 ≤ M)
    (hz : (z.1 : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos
          (fun s : Set.Icc (0 : ℝ) d.T => M * s.val)
          (fun s => mul_nonneg hM s.property.1) u) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ P z y := by
  unfold rn174bValueRepSpec at hP
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let C : Set.Icc (0 : ℝ) d.T → ℝ := fun s => M * s.val
  have hsections : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, 0 ≤ P z (x,s) := by
    filter_upwards [hP z, hz] with s hPz hzs
    let level := PParabolic.Obstacle.Internal.sourceTimeMovingLevel d.T_pos C
      (fun r => mul_nonneg hM r.property.1) s
    let canonical := PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p hD level (u.1 s)
    have hspec := PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec d.dimension_pos p hD level (u.1 s)
    have hA6 := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD (z.1 s)
    have hgraph : z.1 s = canonical := by
      change (z : ℝ → PParabolic.MixedGraph p hD) s = _ at hzs
      exact hzs
    filter_upwards [hPz, hA6, hspec.1] with x hPzx hA6x hspecx
    have hPvalue : P z (x,s) = canonical.val.snd x := by
      calc
        P z (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (z.1 s) x := hPzx
        _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z.1 s) x := hA6x.symm
        _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD canonical x := by
          exact congrArg (fun w : PParabolic.MixedGraph p hD =>
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w x) hgraph
        _ = canonical.val.snd x := rfl
    calc
      0 ≤ max (-(level.val) - (u.1 s).val.snd x) 0 := le_max_right _ _
      _ = canonical.val.snd x := hspecx.symm
      _ = P z (x,s) := hPvalue.symm
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | 0 ≤ P z y} := by
    exact measurableSet_le measurable_const (Lp.stronglyMeasurable (P z)).measurable
  have hprod : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ P z y := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T), _
    exact (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hsections)
  exact hprod

private theorem rn174b_restrictedPositiveTest_sign {n : ℕ}
    {μ : Measure (PParabolic.Space n × ℝ)} (t : ℝ)
    (value positive test reaction : PParabolic.Space n × ℝ → ℝ)
    (hpositive : positive =ᵐ[μ] fun y => max (value y) 0)
    (hrestrict : test =ᵐ[μ] fun y =>
      if y.2 ∈ Set.Ioc (0 : ℝ) t then positive y else 0)
    (hcontact : ∀ᵐ y ∂μ, reaction y * max (value y) 0 = 0) :
    (∀ᵐ y ∂μ, 0 ≤ test y) ∧ (∀ᵐ y ∂μ, reaction y * test y = 0) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hpositive, hrestrict] with y hpositive hrestrict
    by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) t
    · have htest : test y = max (value y) 0 := by
        calc
          test y = (if y.2 ∈ Set.Ioc (0 : ℝ) t then positive y else 0) := hrestrict
          _ = positive y := if_pos ht
          _ = max (value y) 0 := hpositive
      rw [htest]
      exact le_max_right _ _
    · have htest : test y = 0 := by
        calc
          test y = (if y.2 ∈ Set.Ioc (0 : ℝ) t then positive y else 0) := hrestrict
          _ = 0 := if_neg ht
      simp [htest]
  · filter_upwards [hpositive, hrestrict, hcontact] with y hpositive hrestrict hcontact
    by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) t
    · have htest : test y = max (value y) 0 := by
        calc
          test y = (if y.2 ∈ Set.Ioc (0 : ℝ) t then positive y else 0) := hrestrict
          _ = positive y := if_pos ht
          _ = max (value y) 0 := hpositive
      calc
        reaction y * test y = reaction y * max (value y) 0 := by rw [htest]
        _ = 0 := hcontact
    · have htest : test y = 0 := by
        calc
          test y = (if y.2 ∈ Set.Ioc (0 : ℝ) t then positive y else 0) := hrestrict
          _ = 0 := if_neg ht
      simp [htest]

private theorem rn174b_restrictedFlux_sign {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {μ : Measure (PParabolic.Space n × ℝ)} (t : ℝ)
    (value : PParabolic.Space n × ℝ → ℝ)
    (gradient positiveGradient testGradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hpositive : positiveGradient =ᵐ[μ] fun y =>
      if 0 < value y then gradient y else 0)
    (hrestrict : testGradient =ᵐ[μ] fun y =>
      if y.2 ∈ Set.Ioc (0 : ℝ) t then positiveGradient y else 0) :
    ∀ᵐ y ∂μ,
      0 ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (gradient y))
        (testGradient y) := by
  filter_upwards [hpositive, hrestrict] with y hpositive hrestrict
  by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) t
  · have hgrad : testGradient y =
        if 0 < value y then gradient y else 0 := by
      calc
        testGradient y = (if y.2 ∈ Set.Ioc (0 : ℝ) t then positiveGradient y else 0) :=
          hrestrict
        _ = (if y.2 ∈ Set.Ioc (0 : ℝ) t then
              (if 0 < value y then gradient y else 0) else 0) := by
                exact congrArg (fun g => if y.2 ∈ Set.Ioc (0 : ℝ) t then g else 0)
                  hpositive
        _ = if 0 < value y then gradient y else 0 := if_pos ht
    by_cases hv : 0 < value y
    · rw [hgrad, if_pos hv]
      exact rn174b_flux_nonneg d y (gradient y)
    · rw [hgrad, if_neg hv]
      simp
  · have hgrad : testGradient y = 0 := by
      calc
        testGradient y = (if y.2 ∈ Set.Ioc (0 : ℝ) t then positiveGradient y else 0) :=
          hrestrict
        _ = 0 := if_neg ht
    simp [hgrad]

private theorem rn174b_restrictedNegativeFlux_sign {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {μ : Measure (PParabolic.Space n × ℝ)} (M : ℝ)
    (value : PParabolic.Space n × ℝ → ℝ)
    (gradient testGradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hmask : testGradient =ᵐ[μ] fun y =>
      if value y < -M * y.2 then -gradient y else 0) :
    ∀ᵐ y ∂μ,
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (gradient y))
        (testGradient y) ≤ 0 := by
  filter_upwards [hmask] with y hmask
  by_cases hbelow : value y < -M * y.2
  · rw [hmask, if_pos hbelow, inner_neg_right]
    exact neg_nonpos.mpr (rn174b_flux_nonneg d y (gradient y))
  · rw [hmask, if_neg hbelow]
    simp

private theorem rn174b_timeRestrictedNegativeFlux_sign {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {μ : Measure (PParabolic.Space n × ℝ)} (t M : ℝ)
    (value : PParabolic.Space n × ℝ → ℝ)
    (gradient testGradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hmask : testGradient =ᵐ[μ] fun y =>
      if y.2 ∈ Set.Ioc (0 : ℝ) t then
        if value y < -(M * y.2) then -gradient y else 0 else 0) :
    ∀ᵐ y ∂μ,
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (gradient y))
        (testGradient y) ≤ 0 := by
  filter_upwards [hmask] with y hy
  by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) t
  · by_cases hb : value y < -(M * y.2)
    · rw [hy, if_pos ht, if_pos hb, inner_neg_right]
      exact neg_nonpos.mpr (rn174b_flux_nonneg d y (gradient y))
    · rw [hy, if_pos ht, if_neg hb]
      simp
  · rw [hy, if_neg ht]
    simp

private theorem rn174b_q_lower_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, -‖d.q‖ ≤ d.q y := by
  have hqBound : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.q y‖ ≤ ‖d.q‖ := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
      ‖d.q y‖ ≤ ‖d.q‖
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_q_ae_bound d
  have hqNonpos : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y ≤ 0 := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), d.q y ≤ 0
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact d.q_nonpos
  filter_upwards [hqBound, hqNonpos] with y hy hn
  have habs : |d.q y| ≤ ‖d.q‖ := by simpa only [Real.norm_eq_abs] using hy
  rw [abs_of_nonpos hn] at habs
  linarith

private def rn174bMovingEndpointEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (M : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ℝ :=
  (1 / 2 : ℝ) * ‖Lp.posPart
    (-((M * t.val) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t)‖ ^ 2

attribute [local irreducible] rn174bMovingEndpointEnergy

private def rn174bMovingTruncationTest {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T) (M : ℝ) (hM : 0 ≤ M) (t : ℝ) :
    PParabolic.MixedGraph p hD :=
  PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p
    hD d.T d.T_pos
    (fun s : Set.Icc (0 : ℝ) d.T => M * s.val)
    (fun s => mul_nonneg hM s.property.1) u t

attribute [local irreducible] rn174bMovingTruncationTest

private def rn174bMovingEndpointEnergyClaim {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D) (u : d.X) (du : d.XStar)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (M : ℝ)
    (hM : 0 ≤ M) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : Prop :=
  rn174bMovingEndpointEnergy d U M t =
    ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      -du.1 τ.val
          (rn174bMovingTruncationTest d hD u M hM τ.val) -
        M * (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)))
          (rn174bMovingTruncationTest d hD u M hM τ.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t

attribute [local irreducible] rn174bMovingEndpointEnergyClaim

private theorem rn174b_movingEndpointEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D) (u : d.X) (du : d.XStar)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hweak : rn174bC11WeakSource d u du)
    (hPath : rn174bC11PathSource d u U)
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (M : ℝ) (hM : 0 ≤ M) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    rn174bMovingEndpointEnergyClaim d hD u du U M hM t := by
  unfold rn174bMovingEndpointEnergyClaim
  let ρ := rn174bAffineIntervalW1Infinity d.T_pos M hM
  let C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ℝ) :=
    ⟨fun s => M * s.val, continuous_const.mul continuous_subtype_val⟩
  have hCAE : (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => ρ.toFun τ) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun τ => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) := by
    filter_upwards [] with τ
    rfl
  have hCnonneg : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, 0 ≤ C s := by
    intro s
    exact mul_nonneg hM s.property.1
  let hweakE := rn174b_source_weak_to_evolution p hD u du hweak
  let hpathE := rn174b_source_path_to_evolution p hD d.T_pos u U hPath
  have hC191 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191_timeDependentBoundaryTruncation
    d.dimension_pos p hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T_pos u du
    hweakE U hpathE ρ C hCAE hCnonneg
  rcases hC191 with ⟨z, hz, hshared, hgrad, hEnergy⟩
  have hEnergyT := hEnergy (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t t.property.1
  have htop : (C t) = M * t.val := rfl
  have hBottom : (1 / 2 : ℝ) * ‖Lp.posPart
        (-(C (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) •
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) -
          U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos))‖ ^ 2 = 0 := by
      have harg : -(C (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) •
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) -
          U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
        simp [C, hU0]
      have hposzero : Lp.posPart (0 : PParabolic.FunctionSpaces.ValueLp d.D) = 0 := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_posPart (0 : PParabolic.FunctionSpaces.ValueLp d.D),
          Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure d.D)] with x hp hz
        rw [hp, hz]
        simp
      rw [harg, hposzero]
      norm_num
  have hEnergyExplicit : rn174bMovingEndpointEnergy d U M t =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        -du.1 τ.val
            (rn174bMovingTruncationTest d hD u M hM τ.val) -
          M * (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)))
            (rn174bMovingTruncationTest d hD u M hM τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
    calc
      rn174bMovingEndpointEnergy d U M t =
          (1 / 2 : ℝ) * ‖Lp.posPart
            (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t)‖ ^ 2 := by
              simp [rn174bMovingEndpointEnergy, htop]
      _ = (1 / 2 : ℝ) * ‖Lp.posPart
            (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖Lp.posPart
            (-(C (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) •
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) -
              U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos))‖ ^ 2 := by
                rw [hBottom]
                ring
      _ = _ := by
            simpa [rn174bMovingTruncationTest, ρ,
              rn174bAffineIntervalW1Infinity, C] using hEnergyT
  calc
    rn174bMovingEndpointEnergy d U M t =
        (1 / 2 : ℝ) * ‖Lp.posPart
          (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t)‖ ^ 2 := by
            simp [rn174bMovingEndpointEnergy, htop]
    _ = _ := by
          calc
            _ = rn174bMovingEndpointEnergy d U M t := by
              simp [rn174bMovingEndpointEnergy, htop]
            _ = _ := hEnergyExplicit

private theorem rn174b_restrictedAdjointPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : rn174bValueRepSpec d P) (z : d.X)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d))) (z.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t =
      ∫ y, P (rn174bTimeRestrict d z t) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let one := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)
  let A := PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
  let v := rn174bTimeRestrict d z t
  have hOneConst : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun _ => (1 : ℝ) := by
    change (Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure d.D) (1 : ℝ) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] fun _ => (1 : ℝ)
    exact Lp.coeFn_const (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure d.D) (1 : ℝ)
  have hInner (w : d.V) :
      inner ℝ one (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) =
        ∫ x, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hOneConst] with x hone
    simp [hone]
  have hA2 (s : ℝ) :
      A (v.1 s) = inner ℝ one (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.1 s)) := by
    exact (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)).2.2.2.2
      one (v.1 s)
  unfold rn174bValueRepSpec at hP
  have hPvIncl : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.1 s) : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
        ∫ x, P v (x,s) ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
    have hPsections : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (fun x : PParabolic.Space n => P v (x,s)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v.1 s) := hP v
    filter_upwards [hPsections] with s hPs
    have hgraph := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD (v.1 s)
    calc
      (∫ x, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.1 s) : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v.1 s) x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := integral_congr_ae hgraph
      _ = ∫ x, P v (x,s) ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
            apply integral_congr_ae
            exact hPs.symm
  have hPvIntegrable : Integrable (P v : PParabolic.Space n × ℝ → ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (Lp.memLp (P v)).integrable p.q_one_lt.le
  have hNested :
      (∫ s : ℝ, A (v.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    calc
      (∫ s : ℝ, A (v.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ s : ℝ, ∫ x, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.1 s) : PParabolic.Space n → ℝ) x
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
              apply integral_congr_ae
              filter_upwards [] with s
              calc
                A (v.1 s) = inner ℝ one
                    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.1 s)) := hA2 s
                _ = ∫ x, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.1 s) : PParabolic.Space n → ℝ) x
                    ∂PParabolic.FunctionSpaces.spatialMeasure d.D := hInner (v.1 s)
      _ = ∫ s : ℝ, ∫ x, P v (x,s) ∂PParabolic.FunctionSpaces.spatialMeasure d.D
            ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
              apply integral_congr_ae
              exact hPvIncl
      _ = ∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
        (integral_prod_symm _ hPvIntegrable).symm
  let f : d.XStar := Lp.const p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) A
  have hfConst : (f.1 : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun _ => A := by
    change (Lp.const p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) A :
      ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] fun _ => A
    exact Lp.coeFn_const p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) A
  have hfullPairAE : (fun s : ℝ => f.1 s (v.1 s)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun s => A (v.1 s) := by
    filter_upwards [hfConst] with s hs
    exact congrArg (fun g : StrongDual ℝ d.V => g (v.1 s)) hs
  have hfullPair := integral_congr_ae hfullPairAE
  have hslicePairAE : (fun s : ℝ => f.1 s (z.1 s)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun s => A (z.1 s) := by
    filter_upwards [hfConst] with s hs
    exact congrArg (fun g : StrongDual ℝ d.V => g (z.1 s)) hs
  have hslicePair := rn174b_sliceIntegral_congr d t hslicePairAE
  have hrestrictedPair := rn174b_restrictedPairing d z f t
  calc
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, A (z.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (z.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := hslicePair.symm
    _ = ∫ s : ℝ, f.1 s (v.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T := hrestrictedPair.symm
    _ = ∫ s : ℝ, A (v.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T := hfullPair
    _ = ∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hNested


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19_moving_endpoint_nonpositive {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : let PRepresentation : Prop := (∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x);
      PRepresentation)
    (hG : let GRepresentation : Prop := (∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gm w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x)
      ; GRepresentation)
    (u : d.X) (du : d.XStar) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hweak : let C11Distribution : Prop := (∀ (w : PParabolic.MixedGraph p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ r : ℝ, du.1 r w * φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ r : ℝ, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T u r)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T));
      C11Distribution)
    (hPath : let C11Path : Prop := ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T u : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo 0 d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) else 0);
      C11Path)
    (hC14 : let C14Output : Prop := (U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ d.psiExtension y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ v : d.X,
        (∫ r, du.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y))
            (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu y * (P u y - d.psiExtension y) = 0));
      C14Output) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖Lp.posPart
        (-((‖d.q‖ * t.val) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t)‖ ^ 2 ≤ 0 := by
  have hU0 := hC14.1
  have hEquation := hC14.2.2.2.1
  have hPspec : Wiener.Resolutivity.Obstacle.rn174bValueRepSpec d P := by
    unfold Wiener.Resolutivity.Obstacle.rn174bValueRepSpec
    exact hP
  have hGspec : Wiener.Resolutivity.Obstacle.rn174bGradientRepSpec d Gm := by
    unfold Wiener.Resolutivity.Obstacle.rn174bGradientRepSpec
    exact hG
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let M : ℝ := ‖d.q‖
  have hM : 0 ≤ M := norm_nonneg _
  have hqLower := Wiener.Resolutivity.Obstacle.rn174b_q_lower_bound d
  let C : Set.Icc (0 : ℝ) d.T → ℝ := fun s => M * s.val
  have hCnonneg : ∀ s, 0 ≤ C s := fun s => mul_nonneg hM s.property.1
  let profile : ℝ → PParabolic.MixedGraph p hD :=
    PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart d.dimension_pos p hD d.T d.T_pos
      C hCnonneg u
  have hmem := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp d.dimension_pos p hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T d.T_pos C
    (continuous_const.mul continuous_subtype_val) hCnonneg u
  let z : d.X := hmem.2.toLp profile
  have hz : (z.1 : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] profile :=
    hmem.2.coeFn_toLp
  have hPz := Wiener.Resolutivity.Obstacle.rn174b_movingNegativeValue_nonneg d P hPspec u z M hM hz
  have hGz := Wiener.Resolutivity.Obstacle.rn174b_movingNegativeGradientMask d P Gm hPspec hGspec u z M hM hz
  have hEnergyLe : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      Wiener.Resolutivity.Obstacle.rn174bMovingEndpointEnergy d U M t ≤ 0 := by
    intro t
    let v := Wiener.Resolutivity.Obstacle.rn174bTimeRestrict d z t
    have hrestrict := Wiener.Resolutivity.Obstacle.rn174b_restricted_value_gradient d P Gm hPspec hGspec z t
    have hvalueNonneg : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ P v y := by
      filter_upwards [hrestrict.1, hPz] with y hr hz
      by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) t.val
      · calc
          P v y = (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then P z y else 0) := hr
          _ = P z y := if_pos ht
          _ ≥ 0 := hz
      · calc
          0 ≤ 0 := le_rfl
          _ = P v y := by rw [hr, if_neg ht]
    have hgradMask : Gm v =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => if y.2 ∈ Set.Ioc (0 : ℝ) t.val then
          if P u y < -(M * y.2) then -Gm u y else 0 else 0 := by
      filter_upwards [hrestrict.2, hGz] with y hr hz
      by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) t.val
      · calc
          Gm v y = (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then Gm z y else 0) := hr
          _ = (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then
              (if P u y < -(M * y.2) then -Gm u y else 0) else 0) := by
                simpa only [if_pos ht] using hz
      · simpa only [if_neg ht] using hr
    have hfluxAE := Wiener.Resolutivity.Obstacle.rn174b_timeRestrictedNegativeFlux_sign d t.val M
      (fun y => P u y) (fun y => Gm u y) (fun y => Gm v y) hgradMask
    have hFluxLe :
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y))
          (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0 :=
      integral_nonpos_of_ae hfluxAE
    have hmuData := hC14.2.2.1
    have hmuNonneg : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu y := by
      filter_upwards [hmuData] with y hy
      exact hy.1
    have hcoefNonneg : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ (d.q y + mu y + M) := by
      filter_upwards [hqLower, hmuNonneg] with y hq hmu
      dsimp [M]
      linarith
    have hRhsPlusMNonneg :
        0 ≤ (∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          M * (∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
        isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
      let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      let _ : IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
      let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
        change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
        rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
        exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
      let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
      have hqMem : MemLp (fun y => d.q y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
      have hmuMem : MemLp (fun y => mu y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        (Lp.memLp mu).mono_exponent (show p.dual.q ≤ ∞ from le_top)
      have hcoefMem : MemLp (fun y => d.q y + mu y) p.dual.q
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        hqMem.add hmuMem
      have hPvMem : MemLp (P v) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Lp.memLp (P v)
      have hloadInt : Integrable (fun y => (d.q y + mu y) * P v y)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        hcoefMem.integrable_mul hPvMem
      have hPvInt : Integrable (P v) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        hPvMem.integrable p.q_one_lt.le
      have hMpvInt : Integrable (fun y => M * P v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        hPvInt.const_mul M
      have hloadPos : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
          0 ≤ ((d.q y + mu y + M) * P v y) := by
        filter_upwards [hcoefNonneg, hvalueNonneg] with y hc hv
        exact mul_nonneg hc hv
      have hsum :
          (∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
            M * (∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, ((d.q y + mu y + M) * P v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        have hconstant :
            (∫ y, M * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          M * (∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
            integral_const_mul M (fun y => P v y)
        calc
          _ = (∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
              ∫ y, M * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
                congrArg (fun x : ℝ =>
                  (∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) + x)
                  hconstant.symm
          _ = ∫ y, ((d.q y + mu y) * P v y + M * P v y)
                ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
            (integral_add hloadInt hMpvInt).symm
          _ = ∫ y, ((d.q y + mu y + M) * P v y)
                ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
            apply integral_congr_ae
            filter_upwards [] with y
            ring
      rw [hsum]
      exact integral_nonneg_of_ae hloadPos
    let A : PParabolic.MixedGraph p hD →L[ℝ] ℝ :=
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d))
    let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
    let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
    have hduTime : MemLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => du.1 τ.val)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_memLp_sourceTime_restrict (Lp.memLp du)
    have hprofileTime : MemLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => profile τ.val)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_memLp_sourceTime_restrict hmem.2
    have hduProfileInt : Integrable
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => du.1 τ.val (profile τ.val))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
      PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hduTime hprofileTime
    have hAConstMemSource : MemLp (fun _ : ℝ => A) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) := memLp_const A
    have hAConstTime : MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => A) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_memLp_sourceTime_restrict hAConstMemSource
    have hAProfileInt : Integrable
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => A (profile τ.val))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
      PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hAConstTime hprofileTime
    let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
    have hduSliceInt : Integrable
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => du.1 τ.val (profile τ.val)) ν :=
      hduProfileInt.mono_measure Measure.restrict_le_self
    have hASliceInt : Integrable
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => A (profile τ.val)) ν :=
      hAProfileInt.mono_measure Measure.restrict_le_self
    have hDuProfileEq :
        (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, du.1 τ.val (profile τ.val) ∂ν) =
          ∫ r : ℝ, du.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
      have hduProfileZ : (fun r : ℝ => du.1 r (profile r)) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] fun r => du.1 r (z.1 r) := by
        filter_upwards [hz] with r hr
        exact congrArg (fun w : PParabolic.MixedGraph p hD => du.1 r w) hr.symm
      calc
        _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, du.1 τ.val (z.1 τ.val) ∂ν :=
          Wiener.Resolutivity.Obstacle.rn174b_sliceIntegral_congr d t hduProfileZ
        _ = ∫ r : ℝ, du.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
          (Wiener.Resolutivity.Obstacle.rn174b_restrictedPairing d z du t).symm
    have hAProfileEq :
        (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, A (profile τ.val) ∂ν) =
          ∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      have hAProfileZ : (fun r : ℝ => A (profile r)) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] fun r => A (z.1 r) := by
        filter_upwards [hz] with r hr
        exact congrArg A hr.symm
      calc
        _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, A (z.1 τ.val) ∂ν :=
          Wiener.Resolutivity.Obstacle.rn174b_sliceIntegral_congr d t hAProfileZ
        _ = ∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
          Wiener.Resolutivity.Obstacle.rn174b_restrictedAdjointPairing d P hPspec z t
    have hEndpoint :=
      Wiener.Resolutivity.Obstacle.rn174b_movingEndpointEnergy d hD u du U hweak hPath hU0 M hM t
    have hEndpointExplicit :
        Wiener.Resolutivity.Obstacle.rn174bMovingEndpointEnergy d U M t =
          ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            -du.1 τ.val (profile τ.val) - M * A (profile τ.val) ∂ν := by
      unfold Wiener.Resolutivity.Obstacle.rn174bMovingEndpointEnergyClaim
        Wiener.Resolutivity.Obstacle.rn174bMovingTruncationTest at hEndpoint
      exact hEndpoint
    have hEndpointSplit :
        (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          -du.1 τ.val (profile τ.val) - M * A (profile τ.val) ∂ν) =
          -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              du.1 τ.val (profile τ.val) ∂ν) -
            M * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              A (profile τ.val) ∂ν) := by
      have hneg :
          (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            -du.1 τ.val (profile τ.val) ∂ν) =
            -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              du.1 τ.val (profile τ.val) ∂ν) :=
        integral_neg (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => du.1 τ.val (profile τ.val))
      have hmul :
          (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            M * A (profile τ.val) ∂ν) =
            M * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              A (profile τ.val) ∂ν) :=
        integral_const_mul M (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => A (profile τ.val))
      calc
        _ = (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              -du.1 τ.val (profile τ.val) ∂ν) -
            ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              M * A (profile τ.val) ∂ν :=
          integral_sub hduSliceInt.neg (hASliceInt.const_mul M)
        _ = _ := by
          calc
            _ = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                du.1 τ.val (profile τ.val) ∂ν) -
                (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                  M * A (profile τ.val) ∂ν) :=
              congrArg (fun x : ℝ => x -
                (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                  M * A (profile τ.val) ∂ν)) hneg
            _ = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                du.1 τ.val (profile τ.val) ∂ν) -
                M * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                  A (profile τ.val) ∂ν) :=
              congrArg (fun x : ℝ =>
                -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                  du.1 τ.val (profile τ.val) ∂ν) - x) hmul
    have hEndpointFormula :
        Wiener.Resolutivity.Obstacle.rn174bMovingEndpointEnergy d U M t =
          -(∫ r : ℝ, du.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
            M * (∫ y, P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      calc
        Wiener.Resolutivity.Obstacle.rn174bMovingEndpointEnergy d U M t =
            ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              -du.1 τ.val (profile τ.val) - M * A (profile τ.val) ∂ν :=
          hEndpointExplicit
        _ = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              du.1 τ.val (profile τ.val) ∂ν) -
            M * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              A (profile τ.val) ∂ν) := hEndpointSplit
        _ = _ := congrArg₂ (fun a b : ℝ => -a - M * b)
          hDuProfileEq hAProfileEq
    have hEquationV :
        (∫ r, du.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y))
            (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hEquation v
    have hFluxName :
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y))
          (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0 := hFluxLe
    have hEnergyLe : Wiener.Resolutivity.Obstacle.rn174bMovingEndpointEnergy d U M t ≤ 0 := by
      rw [hEndpointFormula]
      have hRhs := hRhsPlusMNonneg
      linarith [hEquationV, hFluxName]
    exact hEnergyLe
  simpa only [Wiener.Resolutivity.Obstacle.rn174bMovingEndpointEnergy, M] using hEnergyLe


end Wiener.Resolutivity.Obstacle
end
