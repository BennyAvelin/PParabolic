/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.Sections
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10dNodeGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10dNodeGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10dNodeGraphCS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem c10MemLpTimeSubtype {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} {T : ℝ} (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f.1 t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hf : MemLp f.1 q
      (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    rw [hmap]
    exact Lp.memLp f
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp hf

private theorem c10RestrictedMemLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    MemLp ((Set.Ioc s.val t.val).indicator (fun τ : ℝ => u.1 τ))
      p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  (Lp.memLp u).indicator (measurableSet_Ioc)

private noncomputable def c10RestrictedTest {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : d.X :=
  (c10RestrictedMemLp d u s t).toLp
    ((Set.Ioc s.val t.val).indicator (fun τ : ℝ => u.1 τ))

private theorem c10RestrictedTest_coe {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (fun τ : ℝ => (c10RestrictedTest d u s t).1 τ) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc s.val t.val).indicator (fun τ : ℝ => u.1 τ) :=
  (c10RestrictedMemLp d u s t).coeFn_toLp

private noncomputable def c10GradientProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := ν) (E := PParabolic.HilbertVec n) p
  let e := Classical.choose hEquiv
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (j.compLpL p.q ν)

private noncomputable def c10ValueProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T)

private theorem c10ValueProduct_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      c10ValueProduct d u (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x := by
  exact (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T)).1 u

private theorem c10GradientProduct_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      c10GradientProduct d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := ν) (E := PParabolic.HilbertVec n) p
  let e := Classical.choose hEquiv
  have hie := (Classical.choose_spec hEquiv).2
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hj := j.coeFn_compLpL u
  have hsec := hie (j.compLpL p.q ν u)
  change ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
    c10GradientProduct d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x
  filter_upwards [hsec, hj] with t hsec hj
  filter_upwards [hsec, Lp.ext_iff.mp hj] with x hx hjx
  exact hx.symm.trans hjx


private theorem c10RestrictedPairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hst : s.val ≤ t.val) :
    (∫ r : ℝ, f.1 r ((c10RestrictedTest d u s t).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let g : ℝ → ℝ := fun r => f.1 r (u.1 r)
  have hcut : (fun r : ℝ => f.1 r ((c10RestrictedTest d u s t).1 r)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (Set.Ioc s.val t.val).indicator g := by
    filter_upwards [c10RestrictedTest_coe d u s t] with r hr
    by_cases hmem : r ∈ Set.Ioc s.val t.val
    · have hv : (c10RestrictedTest d u s t).1 r = u.1 r := by
        simpa only [Set.indicator_of_mem hmem] using hr
      have hright : (Set.Ioc s.val t.val).indicator g r = f.1 r (u.1 r) := by
        simp only [Set.indicator_of_mem hmem, g]
      exact (congrArg (fun w : d.V => f.1 r w) hv).trans hright.symm
    · have hv : (c10RestrictedTest d u s t).1 r = 0 := by
        simpa only [Set.indicator, if_neg hmem] using hr
      have hleft : f.1 r ((c10RestrictedTest d u s t).1 r) = 0 := by
        calc
          f.1 r ((c10RestrictedTest d u s t).1 r) = f.1 r (0 : d.V) :=
            congrArg (fun w : d.V => f.1 r w) hv
          _ = 0 := map_zero (f.1 r)
      have hright : (Set.Ioc s.val t.val).indicator g r = 0 := by
        simp [Set.indicator, hmem]
      exact hleft.trans hright.symm
  calc
    (∫ r : ℝ, f.1 r ((c10RestrictedTest d u s t).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ r : ℝ, (Set.Ioc s.val t.val).indicator g r ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
          integral_congr_ae hcut
    _ = ∫ r in Set.Ioo (0 : ℝ) d.T, (Set.Ioc s.val t.val).indicator g r := rfl
    _ = ∫ r in Set.Ioc s.val t.val, g r := by
          rw [setIntegral_indicator measurableSet_Ioc]
          apply setIntegral_congr_set
          filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))
            (a := s.val) (b := t.val)] with r hr
          apply propext
          change (r ∈ Set.Ioo (0 : ℝ) d.T ∧ r ∈ Set.Ioc s.val t.val) ↔
            r ∈ Set.Ioc s.val t.val
          have hio : r ∈ Set.Ioo s.val t.val ↔ r ∈ Set.Ioc s.val t.val :=
            Iff.of_eq hr
          constructor
          · exact And.right
          · intro h
            have hr' := hio.mpr h
            exact ⟨⟨lt_of_le_of_lt s.property.1 hr'.1,
              hr'.2.trans_le t.property.2⟩, h⟩
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
          calc
            _ = ∫ r in s.val..t.val, g r :=
              (intervalIntegral.integral_of_le hst).symm
            _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
              exact (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp s t hst g).symm


private theorem c10GradientProduct_cut_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      c10GradientProduct d (c10RestrictedTest d u s t) (x,r) =
        if r ∈ Set.Ioc s.val t.val then c10GradientProduct d u (x,r) else 0 := by
  have hcut := c10RestrictedTest_coe d u s t
  have hgu := c10GradientProduct_sections d u
  have hgv := c10GradientProduct_sections d (c10RestrictedTest d u s t)
  filter_upwards [hcut, hgu, hgv] with r hcut hgu hgv
  by_cases hr : r ∈ Set.Ioc s.val t.val
  · have hV : (c10RestrictedTest d u s t).1 r = u.1 r := by
      simpa only [Set.indicator_of_mem hr] using hcut
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hV
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hgu, hgv, hmapAE] with x hgu hgv hmap
    simp only [if_pos hr]
    exact hgv.trans (hmap.trans hgu.symm)
  · have hV : (c10RestrictedTest d u s t).1 r = 0 := by
      simpa only [Set.indicator, if_neg hr] using hcut
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hV
    have hmap0 : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((c10RestrictedTest d u s t).1 r) = 0 := by
      simp only [hV, map_zero] at hmap ⊢
    have hmapAE := Lp.ext_iff.mp hmap0
    have hzero := Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
    filter_upwards [hgu, hgv, hmapAE, hzero] with x hgu hgv hmap0 hzero
    simp only [if_neg hr]
    calc
      c10GradientProduct d (c10RestrictedTest d u s t) (x,r) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((c10RestrictedTest d u s t).1 r) x := hgv
      _ = 0 := hmap0.trans hzero

private theorem c10GradientProduct_cut_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (c10GradientProduct d (c10RestrictedTest d u s t) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then
        c10GradientProduct d u y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have htime := c10GradientProduct_cut_sections d u s t
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc s.val t.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      c10GradientProduct d (c10RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then c10GradientProduct d u y else 0} := by
    apply measurableSet_eq_fun
      (Lp.stronglyMeasurable (c10GradientProduct d (c10RestrictedTest d u s t))).measurable
    exact Measurable.piecewise hI
      (Lp.stronglyMeasurable (c10GradientProduct d u)).measurable measurable_const
  have hprod : ∀ᵐ y ∂(μ.prod ν),
      c10GradientProduct d (c10RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then c10GradientProduct d u y else 0 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)
  exact hprod

private theorem c10ValueProduct_cut_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      c10ValueProduct d (c10RestrictedTest d u s t) (x,r) =
        if r ∈ Set.Ioc s.val t.val then c10ValueProduct d u (x,r) else 0 := by
  have hcut := c10RestrictedTest_coe d u s t
  have hgu := c10ValueProduct_sections d u
  have hgv := c10ValueProduct_sections d (c10RestrictedTest d u s t)
  filter_upwards [hcut, hgu, hgv] with r hcut hgu hgv
  by_cases hr : r ∈ Set.Ioc s.val t.val
  · have hV : (c10RestrictedTest d u s t).1 r = u.1 r := by
      simpa only [Set.indicator_of_mem hr] using hcut
    have hmap := congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) hV
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hgu, hgv, hmapAE] with x hgu hgv hmap
    simp only [if_pos hr]
    exact hgv.trans (hmap.trans hgu.symm)
  · have hV : (c10RestrictedTest d u s t).1 r = 0 := by
      simpa only [Set.indicator, if_neg hr] using hcut
    have hmap0 : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        ((c10RestrictedTest d u s t).1 r) = 0 := by
      rw [hV]
      exact map_zero (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    have hmapAE := Lp.ext_iff.mp hmap0
    have hzero := Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
    filter_upwards [hgu, hgv, hmapAE, hzero] with x hgu hgv hmap0 hzero
    simp only [if_neg hr]
    calc
      c10ValueProduct d (c10RestrictedTest d u s t) (x,r) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            ((c10RestrictedTest d u s t).1 r) x := hgv
      _ = 0 := hmap0.trans hzero

private theorem c10ValueProduct_cut_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (c10ValueProduct d (c10RestrictedTest d u s t) :
      PParabolic.Space n × ℝ → ℝ) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then c10ValueProduct d u y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have htime := c10ValueProduct_cut_sections d u s t
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc s.val t.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      c10ValueProduct d (c10RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then c10ValueProduct d u y else 0} := by
    apply measurableSet_eq_fun
      (Lp.stronglyMeasurable (c10ValueProduct d (c10RestrictedTest d u s t))).measurable
    exact Measurable.piecewise hI
      (Lp.stronglyMeasurable (c10ValueProduct d u)).measurable measurable_const
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)

private theorem c10A3EnergyForPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hweak : ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
        ∫ τ, f.1 τ.val (u.1 τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : d.V →L[ℝ] PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let upath : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V := fun t => u.1 t.val
  let fpath : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V := fun t => f.1 t.val
  have hu := c10MemLpTimeSubtype (E := d.V) (q := p.q) (T := d.T) u
  have hf := c10MemLpTimeSubtype (E := StrongDual ℝ d.V) (q := p.dual.q)
    (T := d.T) f
  have hA3 := @PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent (PParabolic.MixedGraph p hD) (PParabolic.FunctionSpaces.ValueLp d.D)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
      (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD)
      inferInstance inferInstance inferInstance
      0 d.T p j (by linarith [d.T_pos]) upath fpath hu hf hweak
  rcases hA3 with ⟨U0, hU0, _⟩
  rcases hU0 with ⟨hU0rep, _, hU0energy⟩
  have heq : U0 = U :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq d.T_pos U0 U (hU0rep.symm.trans hU)
  intro s t hst
  have ht : ‖U0 t‖ = ‖U t‖ := congrArg (fun W => ‖W t‖) heq
  have hs : ‖U0 s‖ = ‖U s‖ := congrArg (fun W => ‖W s‖) heq
  calc
    (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
        (1 / 2 : ℝ) * ‖U0 t‖ ^ 2 - (1 / 2 : ℝ) * ‖U0 s‖ ^ 2 := by rw [← ht, ← hs]
    _ = ∫ τ, f.1 τ.val (u.1 τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hU0energy s t hst



private theorem c10d_terminal_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hweak : ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
    (∫ r : ℝ, f.1 r (u.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 := by
  let initial := PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos
  let terminal := PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos
  have hst : initial.val ≤ terminal.val := d.T_pos.le
  have henergy := @c10A3EnergyForPath n p d u f U hU hweak initial terminal hst
  have henergy0 : (1 / 2 : ℝ) * ‖U terminal‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure initial terminal := by
    have hinit : U initial = 0 := hU0
    have hsq : ‖U initial‖ ^ 2 = 0 := by simp [hinit]
    have hz : (1 / 2 : ℝ) * ‖U initial‖ ^ 2 = 0 := by rw [hsq, mul_zero]
    calc
      (1 / 2 : ℝ) * ‖U terminal‖ ^ 2 =
          (1 / 2 : ℝ) * ‖U terminal‖ ^ 2 - (1 / 2 : ℝ) * ‖U initial‖ ^ 2 := by
            rw [hz, sub_zero]
      _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure initial terminal := henergy
  have hpair := @c10RestrictedPairing n p d u f initial terminal hst
  have htime : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, r ∈ Set.Ioo (0 : ℝ) d.T := by
    change ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) d.T), r ∈ Set.Ioo (0 : ℝ) d.T
    exact self_mem_ae_restrict measurableSet_Ioo
  have heq : (∫ r : ℝ, f.1 r ((c10RestrictedTest d u initial terminal).1 r)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ r : ℝ, f.1 r (u.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards [c10RestrictedTest_coe d u initial terminal, htime] with r hr ht
    have hm : r ∈ Set.Ioc initial.val terminal.val := ⟨ht.1, ht.2.le⟩
    have hu : (c10RestrictedTest d u initial terminal).1 r = u.1 r := by
      simpa only [Set.indicator_of_mem hm] using hr
    exact congrArg (fun v : d.V => f.1 r v) hu
  calc
    (∫ r : ℝ, f.1 r (u.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ r : ℝ, f.1 r ((c10RestrictedTest d u initial terminal).1 r)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := heq.symm
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure initial terminal := hpair
    _ = (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 := henergy0.symm


private noncomputable def c10dGradientEnergy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) : ℝ :=
  ∫ y, ‖c10GradientProduct d u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private noncomputable def c10dEnergyPair {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u v : d.X) : ℝ :=
  ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (c10GradientProduct d u y))
      (c10GradientProduct d v y) +
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (c10ValueProduct d u y - d.psiExtension y) *
      c10ValueProduct d v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private noncomputable def c10dSourcePair {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.X) : ℝ :=
  ∫ y, d.q y * c10ValueProduct d v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private def c10dC7Equation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (f : d.XStar) : Prop :=
  ∀ v : d.X, (∫ t : ℝ, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    c10dEnergyPair d epsilon u v = c10dSourcePair d v

private theorem c10d_forced_choice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (epsilon : ℝ), 0 < epsilon → ∀ u : d.X,
        (c / 2) * c10dGradientEnergy d u ≤
          c10dEnergyPair d epsilon u u - c10dSourcePair d u + C := by
  have hsel := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_forced_coercivity n p d
  rcases hsel with ⟨c, C, hc, hC, hforced⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro epsilon he u
  have hV := @c10ValueProduct_sections n p d u
  have hG := @c10GradientProduct_sections n p d u
  have h := hforced epsilon he u (c10ValueProduct d u) (c10GradientProduct d u) hV hG
  exact h

private theorem c10d_terminal_estimate {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hweak : ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hEq : c10dC7Equation d epsilon u f) (c C : ℝ)
    (hforced : (c / 2) * c10dGradientEnergy d u ≤
      c10dEnergyPair d epsilon u u - c10dSourcePair d u + C) :
    (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
      (c / 2) * c10dGradientEnergy d u ≤ C := by
  have htime : (∫ r : ℝ, f.1 r (u.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 :=
    @c10d_terminal_pairing n p d u f U hU hU0 hweak
  have htest : (∫ r : ℝ, f.1 r (u.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      c10dEnergyPair d epsilon u u = c10dSourcePair d u := hEq u
  have hident : (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
      c10dEnergyPair d epsilon u u = c10dSourcePair d u :=
    (congrArg (fun x : ℝ => x + c10dEnergyPair d epsilon u u) htime.symm).trans htest
  linarith only [hforced, hident]


private theorem c10d_energy_pair_cut {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    c10dEnergyPair d epsilon u (c10RestrictedTest d u s t) =
      c10dEnergyPair d epsilon (c10RestrictedTest d u s t)
        (c10RestrictedTest d u s t) := by
  let μ := (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
  let G := c10GradientProduct d u
  let Gt := c10GradientProduct d (c10RestrictedTest d u s t)
  let V := c10ValueProduct d u
  let Vt := c10ValueProduct d (c10RestrictedTest d u s t)
  have hGcut : (Gt : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[μ]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then G y else 0 :=
    c10GradientProduct_cut_ae d u s t
  have hVcut : (Vt : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then V y else 0 :=
    c10ValueProduct_cut_ae d u s t
  change (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (Gt y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * Vt y ∂μ) =
    ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gt y)) (Gt y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vt y - d.psiExtension y) * Vt y ∂μ
  apply integral_congr_ae
  filter_upwards [hGcut, hVcut] with y hG hV
  by_cases hm : y.2 ∈ Set.Ioc s.val t.val
  · simp only [if_pos hm] at hG hV
    have h1 : inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (Gt y) =
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gt y)) (Gt y) :=
      congrArg (fun z : PParabolic.HilbertVec n =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) (Gt y)) hG.symm
    have h2 : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * Vt y =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vt y - d.psiExtension y) * Vt y :=
      congrArg (fun z : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (z - d.psiExtension y) * Vt y)
        hV.symm
    exact congrArg₂ (fun a b : ℝ => a + b) h1 h2
  · simp only [if_neg hm] at hG hV
    have h1 : inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (Gt y) = 0 := by
      calc
        _ = inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) 0 :=
          congrArg (fun z : PParabolic.HilbertVec n =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) z) hG
        _ = 0 := by simp only [inner_zero_right]
    have h2 : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * Vt y = 0 :=
      (congrArg (fun z : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * z) hV).trans
        (mul_zero _)
    have h3 : inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gt y)) (Gt y) = 0 := by
      calc
        _ = inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y 0) 0 :=
          congrArg (fun z : PParabolic.HilbertVec n => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z) hG
        _ = 0 := by simp only [inner_zero_right]
    have h4 : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vt y - d.psiExtension y) * Vt y = 0 :=
      (congrArg (fun z : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (z - d.psiExtension y) * z) hV).trans
        (mul_zero _)
    exact (congrArg₂ (fun a b : ℝ => a + b) h1 h2).trans
      (congrArg₂ (fun a b : ℝ => a + b) h3 h4).symm

private theorem c10d_slice_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hweak : ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∫ r : ℝ, f.1 r ((c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t).1 r)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) = (1 / 2 : ℝ) * ‖U t‖ ^ 2 := by
  let initial := PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos
  have hst : initial.val ≤ t.val := t.property.1
  have henergy := @c10A3EnergyForPath n p d u f U hU hweak initial t hst
  have hinit : U initial = 0 := hU0
  have hsq : ‖U initial‖ ^ 2 = 0 := by simp [hinit]
  have hz : (1 / 2 : ℝ) * ‖U initial‖ ^ 2 = 0 := by rw [hsq, mul_zero]
  have henergy0 : (1 / 2 : ℝ) * ‖U t‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure initial t := by
    calc
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 =
          (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U initial‖ ^ 2 := by
            rw [hz, sub_zero]
      _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure initial t := henergy
  have hpair := @c10RestrictedPairing n p d u f initial t hst
  exact hpair.trans henergy0.symm

private theorem c10d_slice_estimate {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hweak : ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hEq : c10dC7Equation d epsilon u f) (c C : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hforced : (c / 2) * c10dGradientEnergy d
        (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ≤
      c10dEnergyPair d epsilon
        (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t)
        (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) -
      c10dSourcePair d (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) + C) :
    (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
      (c / 2) * c10dGradientEnergy d
        (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ≤ C := by
  let v := c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
  have htime : (∫ r : ℝ, f.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 := @c10d_slice_pairing n p d u f U hU hU0 hweak t
  have htest : (∫ r : ℝ, f.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      c10dEnergyPair d epsilon u v = c10dSourcePair d v := hEq v
  have hident : (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
      c10dEnergyPair d epsilon u v = c10dSourcePair d v :=
    (congrArg (fun x : ℝ => x + c10dEnergyPair d epsilon u v) htime.symm).trans htest
  have hpair : c10dEnergyPair d epsilon u v = c10dEnergyPair d epsilon v v :=
    @c10d_energy_pair_cut n p d epsilon u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
  change (c / 2) * c10dGradientEnergy d v ≤
      c10dEnergyPair d epsilon v v - c10dSourcePair d v + C at hforced
  change (1 / 2 : ℝ) * ‖U t‖ ^ 2 + (c / 2) * c10dGradientEnergy d v ≤ C
  linarith only [hforced, hident, hpair]


private def c10dPathRep {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (u : d.X)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)) : Prop :=
  (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

private def c10dWeakDerivative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar) : Prop :=
  ∀ (v : d.V) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)

private def c10dEnergyBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C : ℝ) : Prop :=
  ∀ (epsilon : ℝ), 0 < epsilon → ∀ (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)),
    c10dPathRep d u U → U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
    c10dWeakDerivative d u f → c10dC7Equation d epsilon u f →
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
        (c / 2) * c10dGradientEnergy d
          (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ≤ C) ∧
    ((1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
      (c / 2) * c10dGradientEnergy d u ≤ C) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ Real.sqrt (2 * C)) ∧
    (c10dGradientEnergy d u ≤ 2 * C / c) ∧
    Integrable (fun y => ‖c10GradientProduct d u y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private theorem c10d_energy_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ c10dEnergyBounds d c C := by
  have hsel := @c10d_forced_choice n p d
  rcases hsel with ⟨c, C, hc, hC, hforced⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro epsilon he u f U hU hU0 hweak hEq
  have hslice : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
        (c / 2) * c10dGradientEnergy d
          (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ≤ C := by
    intro t
    exact @c10d_slice_estimate n p d epsilon u f U hU hU0 hweak hEq c C t
      (hforced epsilon he (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))
  have hterminal : (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
      (c / 2) * c10dGradientEnergy d u ≤ C :=
    @c10d_terminal_estimate n p d epsilon u f U hU hU0 hweak hEq c C
      (hforced epsilon he u)
  have hsup : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ Real.sqrt (2 * C) := by
    intro t
    have hj : 0 ≤ c10dGradientEnergy d
        (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) := by
      unfold c10dGradientEnergy
      exact integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hnonneg : 0 ≤ (c / 2) * c10dGradientEnergy d
        (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) :=
      mul_nonneg (by linarith) hj
    have hsq : ‖U t‖ ^ 2 ≤ 2 * C := by nlinarith only [hslice t, hnonneg]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 hsq
  have hgrad : c10dGradientEnergy d u ≤ 2 * C / c := by
    apply (le_div_iff₀ hc).2
    have hn : 0 ≤ (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 := by positivity
    nlinarith only [hterminal, hn]
  have hi := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability n p d epsilon he
    (c10ValueProduct d u) (c10GradientProduct d u)
  have hint : Integrable (fun y => ‖c10GradientProduct d u y‖ ^ p.val)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hi.2.2.2.2.1
  exact ⟨hslice, hterminal, hsup, hgrad, hint⟩

private noncomputable def c10gGradientTimeMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  exact g.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)

private theorem c10g_gradient_time_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖c10gGradientTimeMap d u‖ = ‖G‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hmap : ∀ᵐ t ∂ν, (c10gGradientTimeMap d u) t = g (u.1 t) := by
    change ∀ᵐ t ∂ν, (g.compLpL p.q ν u) t = g (u.1 t)
    exact g.coeFn_compLpL u
  have hsec : ∀ᵐ t ∂ν,
      ((c10gGradientTimeMap d u) t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        fun x => G (x,t) := by
    filter_upwards [hmap, hG] with t ht hGt
    rw [ht]
    filter_upwards [hGt] with x hx
    exact hx.symm
  exact PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p G (c10gGradientTimeMap d u) hsec

private theorem c10g_graph_time_gt_two {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
        (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))),
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
        ‖u‖ ≤ A * ‖G‖ := by
  have hsel := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_norm_le_gradient_of_gt_two
    d.dimension_pos p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) hp
  rcases hsel with ⟨A, hA, hpoint⟩
  refine ⟨A, hA, ?_⟩
  intro u G hG
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have htime : ∀ᵐ t ∂ν, ‖u.1 t‖ ≤ A * ‖(c10gGradientTimeMap d u) t‖ := by
    have hmap : ∀ᵐ t ∂ν, (c10gGradientTimeMap d u) t = g (u.1 t) := by
      change ∀ᵐ t ∂ν, (g.compLpL p.q ν u) t = g (u.1 t)
      exact g.coeFn_compLpL u
    filter_upwards [hmap] with t ht
    have hgm : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) = (u.1 t).val.fst.val.snd :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (u.1 t)
    have hpv : ‖u.1 t‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t)‖ :=
      (hpoint (u.1 t)).trans_eq
        (congrArg (fun x : ℝ => A * x) (congrArg norm hgm).symm)
    exact hpv.trans_eq (congrArg (fun x : ℝ => A * x) (congrArg norm ht).symm)
  have htNorm : ‖u‖ ≤ A * ‖c10gGradientTimeMap d u‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul htime
  have hgn : ‖c10gGradientTimeMap d u‖ = ‖G‖ :=
    @c10g_gradient_time_norm n p d u G hG
  exact htNorm.trans_eq (congrArg (fun x : ℝ => A * x) hgn)

private theorem c10g_norm_sum_lp {α E F H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure α} (p : PParabolic.Exponent) (u : Lp E p.q μ) (g : Lp F p.q μ)
    (h : Lp H p.q μ) (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ᵐ t ∂μ, ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖) :
    ‖u‖ ≤ A * ‖g‖ + ‖h‖ := by
  let gn : Lp ℝ p.q μ := (Lp.memLp g).norm.toLp (fun t => ‖g t‖)
  let hn : Lp ℝ p.q μ := (Lp.memLp h).norm.toLp (fun t => ‖h t‖)
  let w : Lp ℝ p.q μ := A • gn + hn
  have hw : ∀ᵐ t ∂μ, ‖u t‖ ≤ ‖w t‖ := by
    filter_upwards [hpoint, Lp.coeFn_add (A • gn) hn, Lp.coeFn_smul A gn,
      (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with t ht hwadd hwsm hg hh
    have hwval : w t = A * ‖g t‖ + ‖h t‖ := by
      change (A • gn + hn) t = _
      rw [hwadd, Pi.add_apply, hwsm, Pi.smul_apply, hg, hh]
      rfl
    have hnonneg : 0 ≤ A * ‖g t‖ + ‖h t‖ :=
      add_nonneg (mul_nonneg hA (norm_nonneg _)) (norm_nonneg _)
    calc
      ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖ := ht
      _ = ‖w t‖ := by rw [hwval, Real.norm_of_nonneg hnonneg]
  have hgn : ‖gn‖ = ‖g‖ := by
    change ‖(Lp.memLp g).norm.toLp (fun t => ‖g t‖)‖ = ‖g‖
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
  have hhn : ‖hn‖ = ‖h‖ := by
    change ‖(Lp.memLp h).norm.toLp (fun t => ‖h t‖)‖ = ‖h‖
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
  calc
    ‖u‖ ≤ ‖w‖ := Lp.norm_le_norm_of_ae_le hw
    _ ≤ ‖A • gn‖ + ‖hn‖ := norm_add_le _ _
    _ = A * ‖g‖ + ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hA, hgn, hhn]


private noncomputable def c10gHilbertTimeMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.FunctionSpaces.ValueLp d.D) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  exact j.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)

private theorem c10g_norm_bounded_by_constant {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (u : Lp E p.q μ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M) :
    ‖u‖ ≤ M * μ.real Set.univ ^ (1 / p.val) := by
  let c := (Lp.const p.q μ) M
  have hc := Lp.coeFn_const p.q μ M
  have hn : ‖u‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu, hc] with x hx hy
    change c x = M at hy
    rw [hy, Real.norm_eq_abs, abs_of_nonneg hM]
    exact hx
  have hcNorm := Lp.norm_const' p.q μ M p.q_ne_zero p.q_lt_top.ne
  simp only [PParabolic.Exponent.q_toReal, Real.norm_eq_abs, abs_of_nonneg hM] at hcNorm
  exact hn.trans hcNorm.le

private theorem c10g_hilbert_time_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)) (S : ℝ) (hS : 0 ≤ S)
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hsup : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ S) :
    ‖c10gHilbertTimeMap d u‖ ≤
      S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hm : Measurable (fun r : ℝ => ‖j (u.1 r)‖) :=
    (j.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)).norm.measurable
  have hs : MeasurableSet {r : ℝ | ‖j (u.1 r)‖ ≤ S} := measurableSet_le hm measurable_const
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = ν := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) d.T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) d.T → ℝ)) =
        volume.restrict (Set.Ioo 0 d.T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hbound : ∀ᵐ r ∂ν, ‖j (u.1 r)‖ ≤ S := by
    rw [← hmap, MeasureTheory.ae_map_iff measurable_subtype_coe.aemeasurable hs]
    filter_upwards [hU] with t ht
    change j (u.1 t.val) = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) at ht
    rw [ht]
    exact hsup (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hmapTime : ∀ᵐ r ∂ν, (c10gHilbertTimeMap d u) r = j (u.1 r) := by
    change ∀ᵐ r ∂ν, (j.compLpL p.q ν u) r = j (u.1 r)
    exact j.coeFn_compLpL u
  have htime : ∀ᵐ r ∂ν, ‖(c10gHilbertTimeMap d u) r‖ ≤ S := by
    filter_upwards [hmapTime, hbound] with r hr hb
    exact (congrArg norm hr).le.trans hb
  exact c10g_norm_bounded_by_constant p (c10gHilbertTimeMap d u) S hS htime


private theorem c10g_graph_norm_from_components {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖u‖ ≤ A * ‖G‖ + ‖c10gHilbertTimeMap d u‖ := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hg : ∀ᵐ t ∂ν, (c10gGradientTimeMap d u) t = g (u.1 t) := by
    change ∀ᵐ t ∂ν, (g.compLpL p.q ν u) t = g (u.1 t)
    exact g.coeFn_compLpL u
  have hh : ∀ᵐ t ∂ν, (c10gHilbertTimeMap d u) t = j (u.1 t) := by
    change ∀ᵐ t ∂ν, (j.compLpL p.q ν u) t = j (u.1 t)
    exact j.coeFn_compLpL u
  have ht : ∀ᵐ t ∂ν, ‖u.1 t‖ ≤ A * ‖(c10gGradientTimeMap d u) t‖ +
      ‖(c10gHilbertTimeMap d u) t‖ := by
    filter_upwards [hg, hh] with t hgt hht
    calc
      ‖u.1 t‖ ≤ A * ‖g (u.1 t)‖ + ‖j (u.1 t)‖ := hpoint (u.1 t)
      _ = A * ‖(c10gGradientTimeMap d u) t‖ + ‖(c10gHilbertTimeMap d u) t‖ :=
        congrArg₂ (fun x y : ℝ => A * x + y) (congrArg norm hgt).symm
          (congrArg norm hht).symm
  have hnorm : ‖u‖ ≤ A * ‖c10gGradientTimeMap d u‖ + ‖c10gHilbertTimeMap d u‖ :=
    @c10g_norm_sum_lp ℝ _ _ _ _ _ _ _ ν p u (c10gGradientTimeMap d u)
      (c10gHilbertTimeMap d u) A hA ht
  have hgn : ‖c10gGradientTimeMap d u‖ = ‖G‖ :=
    @c10g_gradient_time_norm n p d u G hG
  exact hnorm.trans_eq (congrArg (fun x : ℝ => A * x + ‖c10gHilbertTimeMap d u‖) hgn)

private theorem c10g_graph_time_of_sup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
        (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
        (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)) (S : ℝ),
        0 ≤ S →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
        ((fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) →
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ S) →
        ‖u‖ ≤ A * ‖G‖ + S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
  have hsel := @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound n p d
  rcases hsel with ⟨A, hA, hpoint⟩
  refine ⟨A, hA, ?_⟩
  intro u G U S hS hG hU hsup
  have hg : ‖u‖ ≤ A * ‖G‖ + ‖c10gHilbertTimeMap d u‖ :=
    @c10g_graph_norm_from_components n p d A hA.le hpoint u G hG
  have hh : ‖c10gHilbertTimeMap d u‖ ≤
      S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
    @c10g_hilbert_time_bound n p d u U S hS hU hsup
  exact hg.trans (add_le_add le_rfl hh)


private theorem c10d_norm_le_one_add_power (p : PParabolic.Exponent) (a : ℝ) (ha : 0 ≤ a) :
    a ≤ 1 + a ^ p.val := by
  by_cases h : a ≤ 1
  · have hpow : 0 ≤ a ^ p.val := Real.rpow_nonneg ha _
    linarith only [h, hpow]
  · have h1 : 1 ≤ a := (lt_of_not_ge h).le
    have hp : a ^ (1 : ℝ) ≤ a ^ p.val := Real.rpow_le_rpow_of_exponent_le h1 p.one_lt.le
    rw [Real.rpow_one] at hp
    linarith only [hp]


private theorem c10d_gradient_norm_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C : ℝ) (u : d.X) (hgrad : c10dGradientEnergy d u ≤ 2 * C / c) :
    ‖c10GradientProduct d u‖ ≤ 1 + 2 * C / c := by
  have hp : ‖c10GradientProduct d u‖ ^ p.val = c10dGradientEnergy d u := by
    change ‖c10GradientProduct d u‖ ^ p.val =
      ∫ y, ‖c10GradientProduct d u y‖ ^ p.val
        ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    exact PParabolic.Analysis.Internal.lp_norm_rpow_integral p (c10GradientProduct d u)
  have hb : ‖c10GradientProduct d u‖ ≤ 1 + ‖c10GradientProduct d u‖ ^ p.val :=
    c10d_norm_le_one_add_power p ‖c10GradientProduct d u‖
      (norm_nonneg (c10GradientProduct d u))
  have hb' : ‖c10GradientProduct d u‖ ≤ 1 + c10dGradientEnergy d u :=
    hb.trans_eq (congrArg (fun x : ℝ => 1 + x) hp)
  exact hb'.trans (add_le_add le_rfl hgrad)

private def c10dSmallGraphProperty {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C A : ℝ) : Prop :=
  ∀ (u : d.X) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)),
    c10dPathRep d u U →
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ Real.sqrt (2 * C)) →
    c10dGradientEnergy d u ≤ 2 * C / c →
    ‖u‖ ≤ A * (1 + 2 * C / c) + Real.sqrt (2 * C) *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val)

private theorem c10d_small_graph_choice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C : ℝ) : ∃ A : ℝ, 0 < A ∧ c10dSmallGraphProperty d c C A := by
  have hsel := @c10g_graph_time_of_sup n p d
  rcases hsel with ⟨A, hA, hgraph⟩
  refine ⟨A, hA, ?_⟩
  intro u U hU hsup hgrad
  have hG : ‖c10GradientProduct d u‖ ≤ 1 + 2 * C / c :=
    @c10d_gradient_norm_bound n p d c C u hgrad
  have hsec := @c10GradientProduct_sections n p d u
  have hgraphU : ‖u‖ ≤ A * ‖c10GradientProduct d u‖ + Real.sqrt (2 * C) *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
    hgraph u (c10GradientProduct d u) U (Real.sqrt (2 * C))
      (Real.sqrt_nonneg _) hsec hU hsup
  have hm : A * ‖c10GradientProduct d u‖ ≤ A * (1 + 2 * C / c) :=
    mul_le_mul_of_nonneg_left hG hA.le
  exact hgraphU.trans (add_le_add hm le_rfl)

private def c10dLargeGraphProperty {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C A : ℝ) : Prop :=
  ∀ u : d.X, c10dGradientEnergy d u ≤ 2 * C / c →
    ‖u‖ ≤ A * (1 + 2 * C / c)

private theorem c10d_large_graph_choice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C : ℝ) (hp : 2 < p.val) :
    ∃ A : ℝ, 0 ≤ A ∧ c10dLargeGraphProperty d c C A := by
  have hsel := @c10g_graph_time_gt_two n p d hp
  rcases hsel with ⟨A, hA, hgraph⟩
  refine ⟨A, hA, ?_⟩
  intro u hgrad
  have hG : ‖c10GradientProduct d u‖ ≤ 1 + 2 * C / c :=
    @c10d_gradient_norm_bound n p d c C u hgrad
  have hsec := @c10GradientProduct_sections n p d u
  have hgraphU : ‖u‖ ≤ A * ‖c10GradientProduct d u‖ :=
    hgraph u (c10GradientProduct d u) hsec
  exact hgraphU.trans (mul_le_mul_of_nonneg_left hG hA)


private theorem c10d_tested_identity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU : c10dPathRep d u U) (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hweak : c10dWeakDerivative d u f) (hEq : c10dC7Equation d epsilon u f)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
      c10dEnergyPair d epsilon u (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
      c10dSourcePair d (c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) := by
  let v := c10RestrictedTest d u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
  have ht : (∫ r : ℝ, f.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 := @c10d_slice_pairing n p d u f U hU hU0 hweak t
  have he : (∫ r : ℝ, f.1 r (v.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      c10dEnergyPair d epsilon u v = c10dSourcePair d v := hEq v
  exact (congrArg (fun x : ℝ => x + c10dEnergyPair d epsilon u v) ht.symm).trans he

private def c10dFiniteVolumeCase {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  2 < p.val → ∃ L : ℝ, 0 ≤ L ∧ ∀ v : d.V,
    ‖v.val.snd‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
      ‖v.val.fst.val.fst‖ ∧
    (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
      ‖v.val.fst.val.fst‖ ≤ L * ‖v.val.fst.val.snd‖

private theorem c10d_graph_choices {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C : ℝ) : ∃ A1 A2 : ℝ, 0 < A1 ∧ 0 ≤ A2 ∧
      c10dSmallGraphProperty d c C A1 ∧
      (2 < p.val → c10dLargeGraphProperty d c C A2) ∧ c10dFiniteVolumeCase d := by
  have hsmall := @c10d_small_graph_choice n p d c C
  rcases hsmall with ⟨A1, hA1, hsmall⟩
  have hlarge : ∃ A2 : ℝ, 0 ≤ A2 ∧
      (2 < p.val → c10dLargeGraphProperty d c C A2) := by
    by_cases hp : 2 < p.val
    · have hh := @c10d_large_graph_choice n p d c C hp
      rcases hh with ⟨A2, hA2, hbound⟩
      exact ⟨A2, hA2, fun _ => hbound⟩
    · exact ⟨0, le_rfl, fun h => (hp h).elim⟩
  rcases hlarge with ⟨A2, hA2, hlarge⟩
  refine ⟨A1, A2, hA1, hA2, hsmall, hlarge, ?_⟩
  intro hp
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_finite_volume_and_poincare
    d.dimension_pos p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) hp

private def c10dCompleteProperty {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C A1 A2 : ℝ) : Prop :=
  ∀ (epsilon : ℝ), 0 < epsilon → ∀ (u : d.X) (f : d.XStar)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)),
    c10dPathRep d u U → U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
    c10dWeakDerivative d u f → c10dC7Equation d epsilon u f →
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ∃ v : d.X,
      (fun r : ℝ => v.1 r) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (Set.Ioc 0 t.val).indicator (fun r : ℝ => u.1 r) ∧
      (c10GradientProduct d v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => if y.2 ∈ Set.Ioc 0 t.val then c10GradientProduct d u y else 0) ∧
      (c10ValueProduct d v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => if y.2 ∈ Set.Ioc 0 t.val then c10ValueProduct d u y else 0) ∧
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 + c10dEnergyPair d epsilon u v = c10dSourcePair d v ∧
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 + (c / 2) * c10dGradientEnergy d v ≤ C) ∧
    ((1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
      (c / 2) * c10dGradientEnergy d u ≤ C) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ Real.sqrt (2 * C)) ∧
    (c10dGradientEnergy d u ≤ 2 * C / c) ∧
    Integrable (fun y => ‖c10GradientProduct d u y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (p.val ≤ 2 → ‖u‖ ≤ A1 * (1 + 2 * C / c) + Real.sqrt (2 * C) *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val)) ∧
    (2 < p.val → ‖u‖ ≤ A2 * (1 + 2 * C / c))

private theorem c10d_complete_of_choices {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (c C A1 A2 : ℝ) (henergy : c10dEnergyBounds d c C)
    (hsmall : c10dSmallGraphProperty d c C A1)
    (hlarge : 2 < p.val → c10dLargeGraphProperty d c C A2) :
    c10dCompleteProperty d c C A1 A2 := by
  intro epsilon he u f U hU hU0 hweak hEq
  have hall := henergy epsilon he u f U hU hU0 hweak hEq
  rcases hall with ⟨hslice, hterminal, hsup, hgrad, hint⟩
  refine ⟨?_, hterminal, hsup, hgrad, hint, ?_, ?_⟩
  · intro t
    let initial := PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos
    let v := c10RestrictedTest d u initial t
    refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
    · have htest := @c10RestrictedTest_coe n p d u initial t
      simpa only [v, initial, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using htest
    · have htest := @c10GradientProduct_cut_ae n p d u initial t
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
        c10GradientProduct d (c10RestrictedTest d u initial t) y =
          if y.2 ∈ Set.Ioc 0 t.val then c10GradientProduct d u y else 0
      filter_upwards [htest] with y hy
      by_cases hm : y.2 ∈ Set.Ioc (0 : ℝ) t.val
      · have hm' : y.2 ∈ Set.Ioc initial.val t.val := by
          simpa only [initial, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using hm
        simpa only [if_pos hm', if_pos hm] using hy
      · have hm' : y.2 ∉ Set.Ioc initial.val t.val := by
          simpa only [initial, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using hm
        simpa only [if_neg hm', if_neg hm] using hy
    · have htest := @c10ValueProduct_cut_ae n p d u initial t
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
        c10ValueProduct d (c10RestrictedTest d u initial t) y =
          if y.2 ∈ Set.Ioc 0 t.val then c10ValueProduct d u y else 0
      filter_upwards [htest] with y hy
      by_cases hm : y.2 ∈ Set.Ioc (0 : ℝ) t.val
      · have hm' : y.2 ∈ Set.Ioc initial.val t.val := by
          simpa only [initial, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using hm
        simpa only [if_pos hm', if_pos hm] using hy
      · have hm' : y.2 ∉ Set.Ioc initial.val t.val := by
          simpa only [initial, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using hm
        simpa only [if_neg hm', if_neg hm] using hy
    · exact @c10d_tested_identity n p d epsilon u f U hU hU0 hweak hEq t
    · exact hslice t
  · intro _hp
    exact hsmall u U hU hsup hgrad
  · intro hp
    exact hlarge hp u hgrad


private theorem c10d_all_choice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ c C A1 A2 : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < A1 ∧ 0 ≤ A2 ∧
      c10dFiniteVolumeCase d ∧ c10dCompleteProperty d c C A1 A2 := by
  have hsel := @c10d_energy_bounds n p d
  rcases hsel with ⟨c, C, hc, hC, henergy⟩
  have hg := @c10d_graph_choices n p d c C
  rcases hg with ⟨A1, A2, hA1, hA2, hsmall, hlarge, hfinite⟩
  have hcomplete : c10dCompleteProperty d c C A1 A2 :=
    @c10d_complete_of_choices n p d c C A1 A2 henergy hsmall hlarge
  exact ⟨c, C, A1, A2, hc, hC, hA1, hA2, hfinite, hcomplete⟩



private theorem c10d_value_map_unique {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hW : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u.1 t) x) : W = c10ValueProduct d := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have htime : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, W u (x,t) = c10ValueProduct d u (x,t) := by
    filter_upwards [hW u, c10ValueProduct_sections d u] with t hWt hVt
    filter_upwards [hWt, hVt] with x hw hv
    exact hw.trans hv.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | W u y = c10ValueProduct d u y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (W u)).measurable
      (Lp.stronglyMeasurable (c10ValueProduct d u)).measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)

private theorem c10d_gradient_map_unique {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hW : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) : W = c10GradientProduct d := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have htime : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, W u (x,t) = c10GradientProduct d u (x,t) := by
    filter_upwards [hW u, c10GradientProduct_sections d u] with t hWt hGt
    filter_upwards [hWt, hGt] with x hw hg
    exact hw.trans hg.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | W u y = c10GradientProduct d u y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (W u)).measurable
      (Lp.stronglyMeasurable (c10GradientProduct d u)).measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)

private theorem c10d_beta_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s : ℝ) :
    |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := by
  have hh : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := le_max_right _ _
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_bounds (epsilon := epsilon)
    (h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) (s := s) he hh
  have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) s =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s := by
    simp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta]
  rw [heq] at hb
  exact abs_le.mpr ⟨hb.1, hb.2.trans hh⟩

/-- The source data determine value and gradient maps with bounds uniform in the
positive regularization parameter, including bounds in both graph norms. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        Vmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x) ∧
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        Gmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) ∧
      (∀ W : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
          Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t) x) → W = Vmap) ∧
      (∀ W : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
          Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) → W = Gmap) ∧
      (∀ (epsilon : ℝ), 0 < epsilon → ∀ (y : PParabolic.Space n × ℝ) (s : ℝ),
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      ∃ c C A1 A2 : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < A1 ∧ 0 ≤ A2 ∧
        (2 < p.val → ∃ L : ℝ, 0 ≤ L ∧ ∀ v : d.V,
          ‖v.val.snd‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖v.val.fst.val.fst‖ ∧
          (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖v.val.fst.val.fst‖ ≤ L * ‖v.val.fst.val.snd‖) ∧
        ∀ (epsilon : ℝ), 0 < epsilon →
          ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
            (f : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)),
          ((fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) →
          U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
          (∀ (v : d.V) (φ : ℝ → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
                  deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) →
          (∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
            (∫ t : ℝ, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
              (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
                PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
                ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
              ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
            ∃ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
              (fun r : ℝ => v.1 r) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
                (Set.Ioc 0 t.val).indicator (fun r : ℝ => u.1 r) ∧
              (Gmap v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
                (fun y => if y.2 ∈ Set.Ioc 0 t.val then Gmap u y else 0) ∧
              (Vmap v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
                (fun y => if y.2 ∈ Set.Ioc 0 t.val then Vmap u y else 0) ∧
              (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
                (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
                  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
                  ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
                (∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
              (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
                (c / 2) * (∫ y, ‖Gmap v y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ C) ∧
          ((1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
            (c / 2) * (∫ y, ‖Gmap u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ C) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ Real.sqrt (2 * C)) ∧
          ((∫ y, ‖Gmap u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 2 * C / c) ∧
          Integrable (fun y => ‖Gmap u y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          (p.val ≤ 2 → ‖u‖ ≤ A1 * (1 + 2 * C / c) + Real.sqrt (2 * C) *
            (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val)) ∧
          (2 < p.val → ‖u‖ ≤ A2 * (1 + 2 * C / c)) := by
  refine ⟨Wiener.Resolutivity.Obstacle.c10ValueProduct d, Wiener.Resolutivity.Obstacle.c10GradientProduct d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    exact @Wiener.Resolutivity.Obstacle.c10ValueProduct_sections n p d u
  · intro u
    exact @Wiener.Resolutivity.Obstacle.c10GradientProduct_sections n p d u
  · intro W hW
    exact @Wiener.Resolutivity.Obstacle.c10d_value_map_unique n p d W hW
  · intro W hW
    exact @Wiener.Resolutivity.Obstacle.c10d_gradient_map_unique n p d W hW
  · intro epsilon he y z
    exact @Wiener.Resolutivity.Obstacle.c10d_beta_bound n p d epsilon he y z
  · change ∃ c C A1 A2 : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < A1 ∧ 0 ≤ A2 ∧
      Wiener.Resolutivity.Obstacle.c10dFiniteVolumeCase d ∧ Wiener.Resolutivity.Obstacle.c10dCompleteProperty d c C A1 A2
    exact @Wiener.Resolutivity.Obstacle.c10d_all_choice n p d

end Wiener.Resolutivity.Obstacle
end
