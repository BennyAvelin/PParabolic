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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18FluxPairXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18FluxPairVNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18FluxPairVNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18FluxPairSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18FluxPairTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_cut_gradient_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u r : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (t : ℝ)
    (hcut : (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t).indicator (fun s => u.1 s)) :
    ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G r (x,s) = if s ∈ Set.Ioc 0 t then G u (x,s) else 0 := by
  filter_upwards [hcut, hG r, hG u] with s hcutS hGr hGu
  by_cases hs : s ∈ Set.Ioc 0 t
  · have hV : r.1 s = u.1 s := by
      simp only [Set.indicator_of_mem hs] at hcutS
      exact hcutS
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hV
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hGr, hGu, hmapAE] with x hGrx hGux hmapx
    simp only [if_pos hs]
    exact hGrx.trans (hmapx.trans hGux.symm)
  · have hV : r.1 s = 0 := by
      simp only [Set.indicator, if_neg hs] at hcutS
      exact hcutS
    have hmap0 : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (r.1 s) = 0 := by
      rw [hV]
      exact map_zero (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)
    have hmapAE := Lp.ext_iff.mp hmap0
    have hzero := Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
    filter_upwards [hGr, hmapAE, hzero] with x hGrx hmapx hzerox
    simp only [if_neg hs]
    calc
      G r (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (r.1 s) x := hGrx
      _ = 0 := hmapx.trans hzerox

private theorem c18_cut_gradient_product_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u r : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (t : ℝ)
    (hcut : (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t).indicator (fun s => u.1 s)) :
    (G r : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => if y.2 ∈ Set.Ioc 0 t then G u y else 0) := by
  have htime := c18_cut_gradient_sections d G hG u r t hcut
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc 0 t} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      G r y = if y.2 ∈ Set.Ioc 0 t then G u y else 0} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable (G r)).measurable
    exact Measurable.piecewise hI
      (Lp.stronglyMeasurable (G u)).measurable measurable_const
  have hprod := (Measure.ae_prod_iff_ae_ae hm).mpr
    ((Measure.ae_ae_comm hm).mpr htime)
  exact hprod

private theorem c18_mask_indicator_integral {α : Type*} [MeasurableSpace α]
    {n : ℕ} (μ : Measure α) (S : Set α) (a b : α → ℝ)
    (F H : α → PParabolic.HilbertVec n) :
    (∫ y in S, inner ℝ (F y) (if a y > b y then H y else 0) ∂μ) =
      ∫ y in S, (Set.indicator {y | a y > b y}
        (fun y => inner ℝ (F y) (H y))) y ∂μ := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : a y > b y
  · simp only [Set.indicator, Set.mem_ofPred_eq, if_pos h]
  · simp only [Set.indicator, Set.mem_ofPred_eq, if_neg h, inner_zero_right]

private theorem c18_restricted_cylinder_measure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc 0 t.val} =
      volume.restrict (d.D ×ˢ Set.Ioo 0 t.val) := by
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioc 0 t.val}
  have hS : MeasurableSet S := measurableSet_preimage measurable_snd measurableSet_Ioc
  have hnull : (volume : Measure (PParabolic.Space n × ℝ))
      (Set.univ ×ˢ ({t.val} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp only [measure_singleton, mul_zero]
  have hAE : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)), y.2 ≠ t.val := by
    have hs : {y : PParabolic.Space n × ℝ | ¬ y.2 ≠ t.val} = Set.univ ×ˢ ({t.val} : Set ℝ) := by
      ext y
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_singleton_iff]
    apply ae_iff.mpr
    rw [hs]
    exact hnull
  have hEq : (S ∩ d.Q : Set (PParabolic.Space n × ℝ)) =ᵐ[(volume : Measure (PParabolic.Space n × ℝ))]
      (d.D ×ˢ Set.Ioo 0 t.val : Set (PParabolic.Space n × ℝ)) := by
    filter_upwards [hAE] with y hy
    apply propext
    change ((0 < y.2 ∧ y.2 ≤ t.val) ∧
      (y.1 ∈ d.D ∧ 0 < y.2 ∧ y.2 < d.T)) ↔
      (y.1 ∈ d.D ∧ 0 < y.2 ∧ y.2 < t.val)
    constructor
    · rintro ⟨⟨h0, ht⟩, hx, _, _⟩
      exact ⟨hx, h0, lt_of_le_of_ne ht hy⟩
    · rintro ⟨hx, h0, ht⟩
      exact ⟨⟨h0, ht.le⟩, hx, h0, lt_of_lt_of_le ht t.property.2⟩
  calc
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict S = (volume.restrict d.Q).restrict S := by
      rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq]
    _ = volume.restrict (S ∩ d.Q) := Measure.restrict_restrict hS
    _ = volume.restrict (d.D ×ˢ Set.Ioo 0 t.val) := Measure.restrict_congr_set hEq

private theorem c18_flux_cut_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u v dplus r : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut : (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t.val).indicator (fun s => dplus.1 s))
    (hmask : (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if P u y > P v y then G u y - G v y else 0) :
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioc 0 t.val}
  let F : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ
    (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y))
      (if P u y > P v y then G u y - G v y else 0)
  (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) (G r y)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      S.indicator F := by
  dsimp only
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioc 0 t.val}
  let F : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ
    (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y))
      (if P u y > P v y then G u y - G v y else 0)
  have hr := c18_cut_gradient_product_ae d G hG dplus r t.val hcut
  filter_upwards [hr, hmask] with y hry hmy
  by_cases hy : y ∈ S
  · have hy' : y.2 ∈ Set.Ioc 0 t.val := hy
    have hr' : G r y = G dplus y := hry.trans (if_pos hy')
    have hi : S.indicator F y = F y := Set.indicator_of_mem hy _
    exact (congrArg (fun z : PParabolic.HilbertVec n => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) z) (hr'.trans hmy)).trans hi.symm
  · have hy' : y.2 ∉ Set.Ioc 0 t.val := hy
    have hr' : G r y = 0 := hry.trans (if_neg hy')
    have hi : S.indicator F y = 0 := Set.indicator_of_notMem hy _
    have hz : inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) (G r y) = 0 :=
      (congrArg (fun z : PParabolic.HilbertVec n => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) z) hr').trans (inner_zero_right _)
    exact hz.trans hi.symm


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_flux_splice_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (u v dplus r : d.X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut : (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t.val).indicator (fun s => dplus.1 s))
    (hmask : (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if P u y > P v y then G u y - G v y else 0) :
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) (G r y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    ∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P u y > P v y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) (G u y - G v y))) y ∂volume := by
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioc 0 t.val}
  let F : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ
    (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y))
      (if P u y > P v y then G u y - G v y else 0)
  have hS : MeasurableSet S := measurableSet_preimage measurable_snd measurableSet_Ioc
  have heq := Wiener.Resolutivity.Obstacle.c18_flux_cut_ae d P G hG u v dplus r t hcut hmask
  calc
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) (G r y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = ∫ y, S.indicator F y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
      integral_congr_ae heq
    _ = ∫ y in S, F y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_indicator hS
    _ = ∫ y in d.D ×ˢ Set.Ioo 0 t.val, F y ∂volume := by
      exact congrArg (fun m : Measure (PParabolic.Space n × ℝ) => ∫ y, F y ∂m)
        (Wiener.Resolutivity.Obstacle.c18_restricted_cylinder_measure d t)
    _ = ∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P u y > P v y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) (G u y - G v y))) y ∂volume :=
      Wiener.Resolutivity.Obstacle.c18_mask_indicator_integral volume (d.D ×ˢ Set.Ioo 0 t.val)
        (fun y => P u y) (fun y => P v y)
        (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G v y)) (fun y => G u y - G v y)


end Wiener.Resolutivity.Obstacle
end
