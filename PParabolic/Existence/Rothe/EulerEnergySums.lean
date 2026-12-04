/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellEnergyInequality
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Sharp cell energy decompositions for the abstract Euler evolution. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.instEulerEnergySumsb0f154ef (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT21GraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT21GraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT21DataGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT21GraphAdd p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT21DataGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT21GraphSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- Almost every source-time section of the forcing functional is bounded by
the spatial integral of the absolute source times the graph value. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerForcingAbsBound_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) :
          ℝ → StrongDual ℝ d.V) t) v ≤
        ∫ x, |d.q (x,t)| *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Rothe.productMeasure d) := (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hqsec := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq
  have hv := Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerForcingSourcePairing d v, hqsec] with t hpair hqt
  rw [hpair]
  have hleft := hqt.integrable_mul hv
  have hright := hqt.norm.integrable_mul hv.norm
  apply integral_mono_ae hleft hright
  filter_upwards [] with x
  calc
    d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x ≤
      |d.q (x,t)| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| := by
          simpa only [abs_mul] using le_abs_self
            (d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x)

/-- The absolute forcing density paired with a fixed graph value is
integrable over source time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAbsForcingTimesIntegrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    Integrable (fun t => ∫ x, |d.q (x,t)| *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Rothe.productMeasure d) := (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hv : MemLp (fun y : PParabolic.Space n × ℝ =>
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
      p.q (PParabolic.Existence.Rothe.productMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst
          (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hprod := hq.norm.integrable_mul hv
  change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hprod
  simpa only [Pi.mul_apply, Real.norm_eq_abs] using hprod.integral_prod_right

/-- Integrate the almost-everywhere forcing estimate over one Euler cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerForcingAbsBound_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) :
          ℝ → StrongDual ℝ d.V) t) v ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
    ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, |d.q (x,t)| *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)
  have hF : Integrable F (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have hm : MemLp F p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
    exact hm.integrable p.dual.q_one_lt.le
  have hleft := (PParabolic.Existence.Internal.Existence.Rothe.eulerIntegrableEval v F _ hF).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  have hright := (PParabolic.Existence.Internal.Existence.Rothe.eulerAbsForcingTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  exact integral_mono_ae hleft hright
    (ae_restrict_of_ae (PParabolic.Existence.Internal.Existence.Rothe.eulerForcingAbsBound_ae d v))

/-- A sharp cell defect bound follows from the Euler energy identity and the
absolute forcing estimate. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyDefectSharp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (hlo : PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, |d.q (x,t)| *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have heq := PParabolic.Existence.Internal.Existence.Rothe.eulerCellEquationPairingSource d epsilon he N hN u k hstep
  have hq := PParabolic.Existence.Internal.Existence.Rothe.eulerForcingAbsBound_cell d (u k.succ) N hN k
  have heq' : PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T =
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) : ℝ → StrongDual ℝ d.V) t) (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy] using heq
  have hsum := (add_le_add le_rfl hlo).trans_eq heq'
  exact hsum.trans hq

/-- Split a product-space integral of a difference of three integrable terms
into its iterated integrals. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerIntegralSplit {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] (f g h : α × β → ℝ)
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (hh : Integrable h (μ.prod ν)) :
    (∫ t, ∫ x, (f (x,t) - g (x,t)) - h (x,t) ∂μ ∂ν) =
      (∫ t, ∫ x, f (x,t) ∂μ ∂ν) -
        (∫ t, ∫ x, g (x,t) ∂μ ∂ν) -
        (∫ t, ∫ x, h (x,t) ∂μ ∂ν) := by
  calc
    _ = ∫ y, (f y - g y) - h y ∂μ.prod ν :=
      (integral_prod_symm _ ((hf.sub hg).sub hh)).symm
    _ = (∫ y, f y ∂μ.prod ν) - (∫ y, g y ∂μ.prod ν) -
        (∫ y, h y ∂μ.prod ν) := by
      have h1 := integral_sub (hf.sub hg) hh
      have h2 := integral_sub hf hg
      simpa only [Pi.sub_apply, h2] using h1
    _ = _ := by
      rw [integral_prod_symm _ hf, integral_prod_symm _ hg,
        integral_prod_symm _ hh]

/-- Expand the abstract cell defect into its coercive, constant, and penalty
integrals. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect_split {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d v N hN k =
      (∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      (∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ _x, d.C * d.B ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, d.coefficient (x,t) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  have hgrad : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1)
      p.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)).comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T)
  have hG : Integrable (fun y : PParabolic.Space n × ℝ =>
      d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1‖ ^ p.val) (PParabolic.Existence.Rothe.productMeasure d) := by
    have h := hgrad.integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
    simpa only [PParabolic.Exponent.q_toReal] using h.const_mul d.c
  have hA : Integrable (fun _ : PParabolic.Space n × ℝ => d.C * d.B)
      (PParabolic.Existence.Rothe.productMeasure d) := integrable_const _
  have hc : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  have hv : MemLp (fun y : PParabolic.Space n × ℝ =>
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
      p.q (PParabolic.Existence.Rothe.productMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst
          (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hHabs := hc.norm.integrable_mul hv.norm
  have hH : Integrable (fun y : PParabolic.Space n × ℝ => d.coefficient y *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
      (PParabolic.Existence.Rothe.productMeasure d) := by
    have hH' : Integrable (fun y : PParabolic.Space n × ℝ => |d.coefficient y| *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
        (PParabolic.Existence.Rothe.productMeasure d) := by
      apply hHabs.congr
      filter_upwards [] with y
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_abs]
    apply hH'.congr
    filter_upwards [] with y
    rw [abs_of_nonneg (d.coefficient_nonneg y)]
  have hle : μ.prod ν ≤ PParabolic.Existence.Rothe.productMeasure d := by
    change (PParabolic.FunctionSpaces.spatialMeasure d.D).prod
        ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict _) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerIntegralSplit μ ν
    (fun y => d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1‖ ^ p.val)
    (fun _ => d.C * d.B)
    (fun y => d.coefficient y *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
    (hG.mono_measure hle) (hA.mono_measure hle) (hH.mono_measure hle)
  exact h

/-- The spatial integral of the gradient power is its graph-space norm power. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientSpatialIntegral {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp : ℝ) (v : d.V) :
    (∫ x, cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
      cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val := by
  rw [integral_const_mul]
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp (q := p.q)
    p.q_lt_top.ne (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)
  simpa only [PParabolic.Exponent.q_toReal] using congrArg (fun r : ℝ => cp * r) h

/-- The spatially integrated gradient power is constant on time, so it may be
pulled through one Euler cell integral. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCellIntegral {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp : ℝ) (v : d.V)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerGradientSpatialIntegral]

/-- Restricting source time measure to an Euler cell is the same as restricting
Lebesgue measure to that cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCell_restrict_volume {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) =
      volume.restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hn
  have hmul : (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T := PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
  have hnum : ((k.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast k.isLt
  have hup : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ≤ d.T := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hnum htau.le
  have hsub : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k ⊆ Set.Ioc (0 : ℝ) d.T := by
    intro t ht
    change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN at ht
    exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) htau.le) ht.1,
      ht.2.trans hup⟩
  have hm : MeasurableSet (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) := by
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCell
    exact measurableSet_Ioc
  rw [PParabolic.FunctionSpaces.timeMeasure, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_restrict hm, Set.inter_eq_self_of_subset_left hsub]

/-- The integral of a constant over a generic Euler cell is the time step
times that constant. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegral_const {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (c : ℝ) :
    (∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k, c ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * c := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hn
  have hsub : (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN -
      (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) = PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    push_cast
    ring
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCell_restrict_volume, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, PParabolic.Existence.Internal.Existence.Rothe.eulerCell,
    Real.volume_Ioc, hsub, ENNReal.toReal_ofReal htau.le, smul_eq_mul]

/-- Exact integration of the gradient power over one Euler cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCellIntegralExact {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp : ℝ) (v : d.V)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCellIntegral, PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegral_const]

/-- Split an iterated product integral of a sum into its two terms. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerIntegralAdd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] (f g : α × β → ℝ)
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν)) :
    (∫ t, ∫ x, f (x,t) + g (x,t) ∂μ ∂ν) =
      (∫ t, ∫ x, f (x,t) ∂μ ∂ν) +
        (∫ t, ∫ x, g (x,t) ∂μ ∂ν) := by
  calc
    _ = ∫ y, f y + g y ∂μ.prod ν :=
      (integral_prod_symm _ (hf.add hg)).symm
    _ = (∫ y, f y ∂μ.prod ν) + (∫ y, g y ∂μ.prod ν) := by
      simpa only [Pi.add_apply] using integral_add hf hg
    _ = _ := by rw [integral_prod_symm _ hf, integral_prod_symm _ hg]

set_option maxHeartbeats 1000000 in
/-- Split the generic physical load into its source and penalty contributions. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad_split {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d v N hN k =
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, |d.q (x,t)| *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, d.coefficient (x,t) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  let P : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  change (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) * |P x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, |d.q (x,t)| * |P x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, d.coefficient (x,t) * |P x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T)
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Rothe.productMeasure d) := (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hc : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  have hv : MemLp (fun y : PParabolic.Space n × ℝ =>
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
      p.q (PParabolic.Existence.Rothe.productMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst
          (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hQabs := hq.norm.integrable_mul hv.norm
  have hQ : Integrable (fun y : PParabolic.Space n × ℝ => |d.q y| *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
      (PParabolic.Existence.Rothe.productMeasure d) := by
    apply hQabs.congr
    filter_upwards [] with y
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_abs]
  have hHabs := hc.norm.integrable_mul hv.norm
  have hH : Integrable (fun y : PParabolic.Space n × ℝ => d.coefficient y *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
      (PParabolic.Existence.Rothe.productMeasure d) := by
    have hH' : Integrable (fun y : PParabolic.Space n × ℝ => |d.coefficient y| *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
        (PParabolic.Existence.Rothe.productMeasure d) := by
      apply hHabs.congr
      filter_upwards [] with y
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_abs]
    apply hH'.congr
    filter_upwards [] with y
    rw [abs_of_nonneg (d.coefficient_nonneg y)]
  have hle : μ.prod ν ≤ PParabolic.Existence.Rothe.productMeasure d := by
    change (PParabolic.FunctionSpaces.spatialMeasure d.D).prod
        ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict _) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerIntegralAdd μ ν
    (fun y => |d.q y| * |P y.1|)
    (fun y => d.coefficient y * |P y.1|)
    (by simpa [P] using hQ.mono_measure hle)
    (by simpa [P] using hH.mono_measure hle)
  calc
    _ = ∫ t, ∫ x,
        |d.q (x,t)| * |P x| + d.coefficient (x,t) * |P x|
        ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with t
      apply integral_congr_ae
      filter_upwards [] with x
      rw [add_mul]
    _ = _ := h

/-- Rearrange an energy estimate with a defect split across its two sides. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerRearrangeDefect (E G A H Q : ℝ)
    (h : E + (G - A - H) ≤ Q) : E + G ≤ A + (Q + H) := by
  linarith only [h]

/-- The one-cell estimate with the abstract coercivity and defect constants
displayed explicitly. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDisplayedCellEstimate {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (hlo : PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ _x, d.C * d.B ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyDefectSharp d epsilon he N hN u k hstep hlo
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect_split, PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCellIntegralExact] at h
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad_split]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerRearrangeDefect _ _ _ _ _ h

end Wiener.Existence.Rothe
end
