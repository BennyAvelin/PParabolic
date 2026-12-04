/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Existence.Resolutivity.Argument.LocalDifferenceCoercivity
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
import PParabolic.Equation.Evolution.CellReaction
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

private theorem c20MemLpTimeSubtype {E : Type*} [NormedAddCommGroup E]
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20A3EnergyForPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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
  have hu := Wiener.Resolutivity.Obstacle.c20MemLpTimeSubtype (E := d.V) (q := p.q) (T := d.T) u
  have hf := Wiener.Resolutivity.Obstacle.c20MemLpTimeSubtype (E := StrongDual ℝ d.V) (q := p.dual.q)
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20NodeGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20NodeGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20NodeGraphCS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private noncomputable def cDataC20GradientProduct {n : ℕ} {p : PParabolic.Exponent}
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
      Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (j.compLpL p.q ν)

private noncomputable def cDataC20ValueProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T)

private theorem cDataC20ValueProduct_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      cDataC20ValueProduct d u (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x := by
  exact (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T)).1 u

private theorem cDataC20GradientProduct_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      cDataC20GradientProduct d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x := by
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
    cDataC20GradientProduct d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x
  filter_upwards [hsec, hj] with t hsec hj
  filter_upwards [hsec, Lp.ext_iff.mp hj] with x hx hjx
  exact hx.symm.trans hjx

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedMemLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    MemLp ((Set.Ioc s.val t.val).indicator (fun τ : ℝ => u.1 τ))
      p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  (Lp.memLp u).indicator (measurableSet_Ioc)

noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : d.X :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedMemLp d u s t).toLp
    ((Set.Ioc s.val t.val).indicator (fun τ : ℝ => u.1 τ))

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (fun τ : ℝ => (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 τ) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc s.val t.val).indicator (fun τ : ℝ => u.1 τ) :=
  by simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest] using (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedMemLp d u s t).coeFn_toLp


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedPairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hst : s.val ≤ t.val) :
    (∫ r : ℝ, f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 τ.val (u.1 τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let g : ℝ → ℝ := fun r => f.1 r (u.1 r)
  have hcut : (fun r : ℝ => f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (Set.Ioc s.val t.val).indicator g := by
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d u s t] with r hr
    by_cases hmem : r ∈ Set.Ioc s.val t.val
    · have hv : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = u.1 r := by
        simpa only [Set.indicator_of_mem hmem] using hr
      have hright : (Set.Ioc s.val t.val).indicator g r = f.1 r (u.1 r) := by
        simp only [Set.indicator_of_mem hmem, g]
      exact (congrArg (fun w : d.V => f.1 r w) hv).trans hright.symm
    · have hv : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r = 0 := by
        simpa only [Set.indicator, if_neg hmem] using hr
      have hleft : f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) = 0 := by
        calc
          f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) = f.1 r (0 : d.V) :=
            congrArg (fun w : d.V => f.1 r w) hv
          _ = 0 := map_zero (f.1 r)
      have hright : (Set.Ioc s.val t.val).indicator g r = 0 := by
        simp [Set.indicator, hmem]
      exact hleft.trans hright.symm
  calc
    (∫ r : ℝ, f.1 r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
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



private theorem cDataC20GradientProduct_cut_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      cDataC20GradientProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
        if r ∈ Set.Ioc s.val t.val then cDataC20GradientProduct d u (x,r) else 0 := by
  have hcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d u s t
  have hgu := cDataC20GradientProduct_sections d u
  have hgv := cDataC20GradientProduct_sections d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t)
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
      cDataC20GradientProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) x := hgv
      _ = 0 := hmap0.trans hzero


private theorem cDataC20GradientProduct_cut_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (cDataC20GradientProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then
        cDataC20GradientProduct d u y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have htime := cDataC20GradientProduct_cut_sections d u s t
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc s.val t.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      cDataC20GradientProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then cDataC20GradientProduct d u y else 0} := by
    apply measurableSet_eq_fun
      (Lp.stronglyMeasurable (cDataC20GradientProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t))).measurable
    exact Measurable.piecewise hI
      (Lp.stronglyMeasurable (cDataC20GradientProduct d u)).measurable measurable_const
  have hprod : ∀ᵐ y ∂(μ.prod ν),
      cDataC20GradientProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then cDataC20GradientProduct d u y else 0 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)
  exact hprod


private theorem cDataC20ValueProduct_cut_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      cDataC20ValueProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
        if r ∈ Set.Ioc s.val t.val then cDataC20ValueProduct d u (x,r) else 0 := by
  have hcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d u s t
  have hgu := cDataC20ValueProduct_sections d u
  have hgv := cDataC20ValueProduct_sections d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t)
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
      cDataC20ValueProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) (x,r) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t).1 r) x := hgv
      _ = 0 := hmap0.trans hzero


private theorem cDataC20ValueProduct_cut_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (cDataC20ValueProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) :
      PParabolic.Space n × ℝ → ℝ) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
      fun y => if y.2 ∈ Set.Ioc s.val t.val then cDataC20ValueProduct d u y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have htime := cDataC20ValueProduct_cut_sections d u s t
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc s.val t.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      cDataC20ValueProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t) y =
        if y.2 ∈ Set.Ioc s.val t.val then cDataC20ValueProduct d u y else 0} := by
    apply measurableSet_eq_fun
      (Lp.stronglyMeasurable (cDataC20ValueProduct d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d u s t))).measurable
    exact Measurable.piecewise hI
      (Lp.stronglyMeasurable (cDataC20ValueProduct d u)).measurable measurable_const
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)


end Wiener.Resolutivity.Obstacle
end
