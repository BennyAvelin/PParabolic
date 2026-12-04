/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Geometry
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAveragePairing
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageDuality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique

/-! Finite-cell product and Bochner average identification for arbitrary endpoint partitions. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces.Internal.Evolution

/-- (manuscript, `bridge:averaging-pairing`): The raw product
mean on one cell, written using the literal time-section integral. -/
def intervalAverageCellMean {n : ℕ} {b T : ℝ} (s t : FunctionSpaces.Evolution.ClosedTime b T)
    (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (x : Space n) : HilbertVec n :=
  (t.val - s.val)⁻¹ • ∫ τ, f (x, τ) ∂FunctionSpaces.Evolution.timeSliceMeasure s t

/-- (manuscript, `bridge:averaging-pairing`): The raw product
mean for a finite arbitrary endpoint partition. -/
def intervalAverageProductProfile {n : ℕ} {b T : ℝ} (N : ℕ)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (z : Space n × FunctionSpaces.Evolution.Time b T) : HilbertVec n :=
  ∑ k : Fin N,
    {τ : FunctionSpaces.Evolution.Time b T |
      (c k.castSucc).val < τ.val ∧ τ.val ≤ (c k.succ).val}.indicator
      (fun _ => intervalAverageCellMean (c k.castSucc) (c k.succ)
        f z.1) z.2

/-- The chosen interval-average operator on the product-Bochner time space.
This specializes the generic interval operator family to the spatial Lp fiber. -/
noncomputable def intervalAverageProductBochnerFamily {n : ℕ}
    (D : Set (Space n)) {b T : ℝ} (hbt : b < T) (r : Exponent) :
    FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt →
      (Lp (Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D)) r.dual.q
        (FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
        Lp (Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D)) r.dual.q
          (FunctionSpaces.Evolution.timeMeasure b T)) := by
  let : Fact (1 ≤ r.dual.q) := ⟨r.dual.q_one_lt.le⟩
  exact intervalAverageOperatorFamily
    (X := Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D)) hbt r.dual.q
    r.dual.q_lt_top.ne

private theorem integral_normalized_cell {b T : ℝ}
    (s t : FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : FunctionSpaces.Evolution.Time b T → E) :
    (∫ τ, g τ ∂PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) =
      (t.val - s.val)⁻¹ • ∫ τ, g τ ∂FunctionSpaces.Evolution.timeSliceMeasure s t := by
  rw [PParabolic.Existence.Internal.Replacement.normalizedCellMeasure, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.mpr hst).le]

private theorem memLp_normalizedCell {b T : ℝ} (p : Exponent)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : FunctionSpaces.Evolution.Time b T → E}
    (hg : MemLp g p.q (FunctionSpaces.Evolution.timeMeasure b T))
    (s t : FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    MemLp g p.q
      (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) := by
  rw [PParabolic.Existence.Internal.Replacement.normalizedCellMeasure]
  exact (hg.mono_measure Measure.restrict_le_self).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hst)))

private theorem raw_cell_mean_mem_lp {n : ℕ} (r : Exponent)
    {D : Set (Space n)} [IsFiniteMeasure (FunctionSpaces.spatialMeasure D)]
    {b T : ℝ} (s t : FunctionSpaces.Evolution.ClosedTime b T)
    (hst : s.val < t.val) (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hf : MemLp f r.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    MemLp (intervalAverageCellMean s t f) r.dual.q (FunctionSpaces.spatialMeasure D) := by
  let μ := FunctionSpaces.spatialMeasure D
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let : IsFiniteMeasure (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    unfold FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  let S := FunctionSpaces.Internal.Evolution.timeSlice s t
  let hS : MeasurableSet S := FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t
  let Sprod : Set (Space n × FunctionSpaces.Evolution.Time b T) := Prod.snd ⁻¹' S
  have hSprod : MeasurableSet Sprod := hS.preimage measurable_snd
  let fcell : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n := Sprod.indicator f
  have hfint : Integrable f (FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    hf.integrable (show 1 ≤ r.dual.q from r.dual.q_one_lt.le)
  have hfcell : Integrable fcell (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    exact hfint.indicator hSprod
  have hraw_repr (x : Space n) : intervalAverageCellMean s t f x =
      (t.val - s.val)⁻¹ • ∫ τ, fcell (x, τ) ∂ν := by
    rw [intervalAverageCellMean, FunctionSpaces.Evolution.timeSliceMeasure,
      ← integral_indicator hS]
    rfl
  have hraw_int : Integrable (intervalAverageCellMean s t f) μ := by
    have h := hfcell.integral_prod_left
    have heq : intervalAverageCellMean s t f = fun x =>
        (t.val - s.val)⁻¹ • ∫ τ, fcell (x, τ) ∂ν := funext hraw_repr
    rw [heq]
    exact Integrable.smul ((t.val - s.val)⁻¹) h
  have hpow : Integrable (fun z => ‖f z‖ ^ r.dual.val)
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [r.dual.q_toReal] using hf.integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr r.dual.pos) ENNReal.ofReal_ne_top
  have hfcell_pow : Integrable (fun z => ‖fcell z‖ ^ r.dual.val)
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hsm : AEStronglyMeasurable (fun z => ‖fcell z‖ ^ r.dual.val)
        (FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
      (Real.continuous_rpow_const r.dual.pos.le).comp_aestronglyMeasurable
        hfcell.aestronglyMeasurable.norm
    apply hpow.mono' hsm
    filter_upwards [] with z
    by_cases hz : z ∈ Sprod
    · simp [fcell, hz, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · simpa [fcell, hz,
        Real.zero_rpow (show r.conjugate ≠ 0 from r.dual.pos.ne')] using
        Real.rpow_nonneg (norm_nonneg (f z)) r.dual.val
  have hRhsInt : Integrable (fun x : Space n =>
      (t.val - s.val)⁻¹ * ∫ τ, ‖fcell (x, τ)‖ ^ r.dual.val ∂ν) μ := by
    exact (hfcell_pow.integral_prod_left).const_mul _
  have hrawpow_sm : AEStronglyMeasurable (fun x : Space n =>
      ‖intervalAverageCellMean s t f x‖ ^ r.dual.val) μ :=
    (Real.continuous_rpow_const r.dual.pos.le).comp_aestronglyMeasurable hraw_int.aestronglyMeasurable.norm
  have hsections := PParabolic.Existence.Internal.Replacement.FluxAverage.ae_memLp_time_sections
    r.dual hf
  have hpoint : ∀ᵐ x ∂μ, ‖intervalAverageCellMean s t f x‖ ^ r.dual.val ≤
      (t.val - s.val)⁻¹ * ∫ τ, ‖fcell (x, τ)‖ ^ r.dual.val ∂ν := by
    filter_upwards [hsections] with x hx
    have hnorm := PParabolic.Existence.Internal.Replacement.norm_integral_rpow_le
      (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) r.dual
      (memLp_normalizedCell r.dual hx s t hst)
    have hmean : intervalAverageCellMean s t f x =
        ∫ τ, f (x, τ) ∂PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst := by
      exact (integral_normalized_cell s t hst (fun τ => f (x, τ))).symm
    calc
      ‖intervalAverageCellMean s t f x‖ ^ r.dual.val =
          ‖∫ τ, f (x, τ) ∂PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst‖ ^ r.dual.val := by
        rw [hmean]
      _ ≤ ∫ τ, ‖f (x, τ)‖ ^ r.dual.val ∂PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst := hnorm
      _ = (t.val - s.val)⁻¹ * ∫ τ, ‖fcell (x, τ)‖ ^ r.dual.val ∂ν := by
        calc
          _ = (t.val - s.val)⁻¹ * ∫ τ in S, ‖f (x, τ)‖ ^ r.dual.val ∂ν := by
            rw [integral_normalized_cell s t hst, smul_eq_mul,
              FunctionSpaces.Evolution.timeSliceMeasure]
          _ = (t.val - s.val)⁻¹ * ∫ τ, S.indicator
              (fun y => ‖f (x, y)‖ ^ r.dual.val) τ ∂ν := by
            congr 1
            rw [← integral_indicator hS]
          _ = _ := by
            congr 1
            apply integral_congr_ae
            filter_upwards [] with τ
            by_cases hτ : τ ∈ S
            · simp [fcell, Sprod, hτ]
            · simp [fcell, Sprod, hτ,
                Real.zero_rpow (show r.conjugate ≠ 0 from r.dual.pos.ne')]
  have hrawpow_int : Integrable (fun x : Space n =>
      ‖intervalAverageCellMean s t f x‖ ^ r.dual.val) μ := by
    apply hRhsInt.mono' hrawpow_sm
    filter_upwards [hpoint] with x hx
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hx
  have hrawpow_int' : Integrable (fun x : Space n =>
      ‖intervalAverageCellMean s t f x‖ ^ r.dual.q.toReal) μ := by
    convert hrawpow_int using 1
    rw [r.dual.q_toReal]
  exact (integrable_norm_rpow_iff hraw_int.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr r.dual.pos) ENNReal.ofReal_ne_top).mp hrawpow_int'

private theorem raw_cell_pairing {n : ℕ} (r : Exponent)
    {D : Set (Space n)} [IsFiniteMeasure (FunctionSpaces.spatialMeasure D)]
    {b T : ℝ} (s t : FunctionSpaces.Evolution.ClosedTime b T)
    (_hst : s.val < t.val) (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hf : MemLp f r.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hraw : MemLp (intervalAverageCellMean s t f) r.dual.q
      (FunctionSpaces.spatialMeasure D))
    (g : Lp (HilbertVec n) r.q (FunctionSpaces.spatialMeasure D))
    (e : Lp (HilbertVec n) r.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
      Lp (Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D)) r.dual.q
        (FunctionSpaces.Evolution.timeMeasure b T))
    (hesection : ∀ u, ∀ᵐ τ ∂FunctionSpaces.Evolution.timeMeasure b T,
      (e u τ : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D] fun x => u (x, τ)) :
    PParabolic.Analysis.Internal.fluxLpPairing r
        (hraw.toLp (intervalAverageCellMean s t f)) g =
      PParabolic.Analysis.Internal.fluxLpPairing r
        ((t.val - s.val)⁻¹ • ∫ τ in FunctionSpaces.Internal.Evolution.timeSlice s t,
          e (hf.toLp f) τ ∂FunctionSpaces.Evolution.timeMeasure b T) g := by
  let μ := FunctionSpaces.spatialMeasure D
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let S := FunctionSpaces.Internal.Evolution.timeSlice s t
  let prof := e (hf.toLp f)
  have hsections : ∀ᵐ x ∂μ,
      MemLp (fun τ => f (x, τ)) r.dual.q ν :=
    PParabolic.Existence.Internal.Replacement.FluxAverage.ae_memLp_time_sections r.dual hf
  have hprof_section : ∀ᵐ τ ∂ν,
      (prof τ : Space n → HilbertVec n) =ᵐ[μ] fun x => f (x, τ) := by
    have hcoeSections : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ,
        (hf.toLp f) (x, τ) = f (x, τ) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
          hf.coeFn_toLp)
    filter_upwards [hesection (hf.toLp f), hcoeSections] with τ he hc
    filter_upwards [he, hc] with x hx heq
    exact hx.trans heq
  have hcomp : MemLp (fun z : Space n × FunctionSpaces.Evolution.Time b T => g z.1)
      r.q (μ.prod ν) := (Lp.memLp g).comp_fst ν
  let φ : Space n × FunctionSpaces.Evolution.Time b T → ℝ :=
    fun z => inner ℝ (g z.1) (f z)
  have hφ : Integrable φ (μ.prod ν) := by
    have h := PParabolic.Analysis.Internal.integrable_dual_inner r hf hcomp
    exact h.congr (Eventually.of_forall fun z => (real_inner_comm (f z) (g z.1)).symm)
  have hmeasure : μ.prod (ν.restrict S) = (μ.prod ν).restrict (Set.univ ×ˢ S) := by
    simpa using Measure.prod_restrict (μ := μ) (ν := ν) Set.univ S
  have hφcell : Integrable φ (μ.prod (ν.restrict S)) := by
    rw [hmeasure]
    simpa using hφ.restrict
  have hiter : (∫ x, ∫ τ, φ (x, τ) ∂ν.restrict S ∂μ) =
      ∫ τ, ∫ x, φ (x, τ) ∂μ ∂ν.restrict S := by
    rw [← integral_prod φ hφcell, ← integral_prod_symm φ hφcell]
  have hrawrepr (x : Space n) : intervalAverageCellMean s t f x =
      (t.val - s.val)⁻¹ • ∫ τ, f (x, τ) ∂ν.restrict S := by
    rw [intervalAverageCellMean, FunctionSpaces.Evolution.timeSliceMeasure]
  have hleft : PParabolic.Analysis.Internal.fluxLpPairing r
      (hraw.toLp (intervalAverageCellMean s t f)) g =
      (t.val - s.val)⁻¹ * ∫ x, ∫ τ, φ (x, τ) ∂ν.restrict S ∂μ := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    calc
      _ = ∫ x, inner ℝ (g x) (intervalAverageCellMean s t f x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hraw.coeFn_toLp] with x hx
        rw [hx, real_inner_comm]
      _ = ∫ x, (t.val - s.val)⁻¹ * ∫ τ, φ (x, τ) ∂ν.restrict S ∂μ := by
        apply integral_congr_ae
        filter_upwards [hsections] with x hx
        have hfx : Integrable (fun τ => f (x, τ)) (ν.restrict S) :=
          (hx.integrable r.dual.q_one_lt.le).integrableOn
        have hinner : inner ℝ (g x) (∫ τ, f (x, τ) ∂ν.restrict S) =
            ∫ τ, φ (x, τ) ∂ν.restrict S := by
          rw [← integral_inner hfx (g x)]
        calc
          inner ℝ (g x) (intervalAverageCellMean s t f x) =
              (t.val - s.val)⁻¹ * inner ℝ (g x) (∫ τ, f (x, τ) ∂ν.restrict S) := by
            simp [hrawrepr, inner_smul_right]
          _ = (t.val - s.val)⁻¹ * ∫ τ, φ (x, τ) ∂ν.restrict S := by
            exact congrArg (fun y : ℝ => (t.val - s.val)⁻¹ * y) hinner
          _ = _ := rfl
      _ = _ := by rw [integral_const_mul]
  have hright : PParabolic.Analysis.Internal.fluxLpPairing r
      ((t.val - s.val)⁻¹ • ∫ τ in S, prof τ ∂ν) g =
      (t.val - s.val)⁻¹ * ∫ τ, ∫ x, φ (x, τ) ∂μ ∂ν.restrict S := by
    have hprofint : Integrable prof (ν.restrict S) :=
      (Lp.memLp prof).integrable r.dual.q_one_lt.le |>.integrableOn
    change PParabolic.Analysis.Internal.fluxLpPairing r
      ((t.val - s.val)⁻¹ • ∫ τ in S, prof τ ∂ν) g = _
    calc
      _ = (t.val - s.val)⁻¹ *
          PParabolic.Analysis.Internal.fluxLpPairing r (∫ τ in S, prof τ ∂ν) g := by
        simpa only [ContinuousLinearMap.flip_apply, smul_eq_mul] using
          (((PParabolic.Analysis.Internal.fluxLpPairing r).flip g).map_smul
            ((t.val - s.val)⁻¹) (∫ τ in S, prof τ ∂ν))
      _ = (t.val - s.val)⁻¹ *
          ∫ τ in S, PParabolic.Analysis.Internal.fluxLpPairing r (prof τ) g ∂ν := by
        congr 1
        simpa only [ContinuousLinearMap.flip_apply] using
          (((PParabolic.Analysis.Internal.fluxLpPairing r).flip g).integral_comp_comm hprofint).symm
      _ = (t.val - s.val)⁻¹ *
          ∫ τ in S, ∫ x, φ (x, τ) ∂μ ∂ν := by
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hprof_section] with τ hτ
        rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
        apply integral_congr_ae
        filter_upwards [hτ] with x hx
        rw [hx, real_inner_comm]
  rw [hleft, hright, hiter]

private theorem raw_cell_eq_bochner {n : ℕ} (r : Exponent)
    {D : Set (Space n)} [IsFiniteMeasure (FunctionSpaces.spatialMeasure D)]
    {b T : ℝ} (s t : FunctionSpaces.Evolution.ClosedTime b T)
    (hst : s.val < t.val) (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hf : MemLp f r.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hraw : MemLp (intervalAverageCellMean s t f) r.dual.q
      (FunctionSpaces.spatialMeasure D))
    (e : Lp (HilbertVec n) r.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
      Lp (Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D)) r.dual.q
        (FunctionSpaces.Evolution.timeMeasure b T))
    (hesection : ∀ u, ∀ᵐ τ ∂FunctionSpaces.Evolution.timeMeasure b T,
      (e u τ : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D] fun x => u (x, τ)) :
    hraw.toLp (intervalAverageCellMean s t f) =
      (t.val - s.val)⁻¹ • ∫ τ in FunctionSpaces.Internal.Evolution.timeSlice s t,
        e (hf.toLp f) τ ∂FunctionSpaces.Evolution.timeMeasure b T := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)
    (V := Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D))).mpr
  intro L
  obtain ⟨g, hL⟩ :=
    PParabolic.Existence.Internal.Replacement.FluxAverage.exists_eq_fluxLpPairing r L
  rw [hL]
  exact raw_cell_pairing r s t hst f hf hraw g e hesection

private theorem cell_pairing_integral {n : ℕ} (r : Exponent)
    {b T : ℝ} (s t : FunctionSpaces.Evolution.ClosedTime b T) (_hst : s.val < t.val)
    (f g : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n) (x : Space n)
    (hf : MemLp (fun τ => f (x, τ)) r.dual.q (FunctionSpaces.Evolution.timeMeasure b T))
    (hg : MemLp (fun τ => g (x, τ)) r.q (FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ τ, inner ℝ (intervalAverageCellMean s t f x) (g (x, τ))
        ∂FunctionSpaces.Evolution.timeSliceMeasure s t) =
      ∫ τ, inner ℝ (f (x, τ)) (intervalAverageCellMean s t g x)
        ∂FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let S := FunctionSpaces.Internal.Evolution.timeSlice s t
  have hfi : Integrable (fun τ => f (x, τ)) (ν.restrict S) :=
    (hf.integrable r.dual.q_one_lt.le).integrableOn
  have hgi : Integrable (fun τ => g (x, τ)) (ν.restrict S) :=
    (hg.integrable r.q_one_lt.le).integrableOn
  have hmeanF : intervalAverageCellMean s t f x =
      (t.val - s.val)⁻¹ • ∫ τ, f (x, τ) ∂ν.restrict S := by
    rw [intervalAverageCellMean, FunctionSpaces.Evolution.timeSliceMeasure]
  have hmeanG : intervalAverageCellMean s t g x =
      (t.val - s.val)⁻¹ • ∫ τ, g (x, τ) ∂ν.restrict S := by
    rw [intervalAverageCellMean, FunctionSpaces.Evolution.timeSliceMeasure]
  calc
    _ = inner ℝ (intervalAverageCellMean s t f x) (∫ τ, g (x, τ) ∂ν.restrict S) :=
      integral_inner hgi (intervalAverageCellMean s t f x)
    _ = inner ℝ (∫ τ, f (x, τ) ∂ν.restrict S) (intervalAverageCellMean s t g x) := by
      rw [hmeanF, hmeanG, inner_smul_left, inner_smul_right]
      simp
    _ = inner ℝ (intervalAverageCellMean s t g x) (∫ τ, f (x, τ) ∂ν.restrict S) :=
      real_inner_comm _ _
    _ = ∫ τ, inner ℝ (intervalAverageCellMean s t g x) (f (x, τ)) ∂ν.restrict S :=
      (integral_inner hfi (intervalAverageCellMean s t g x)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with τ
      exact real_inner_comm _ _

private theorem section_pairing {n : ℕ} (r : Exponent)
    {b T : ℝ} (N : ℕ) (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : StrictMono (fun j => (c j).val))
    (f g : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n) (x : Space n)
    (hf : MemLp (fun τ => f (x, τ)) r.dual.q (FunctionSpaces.Evolution.timeMeasure b T))
    (hg : MemLp (fun τ => g (x, τ)) r.q (FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ τ, inner ℝ (intervalAverageProductProfile N c f (x, τ)) (g (x, τ))
        ∂FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ τ, inner ℝ (f (x, τ)) (intervalAverageProductProfile N c g (x, τ))
        ∂FunctionSpaces.Evolution.timeMeasure b T := by
  classical
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let S (k : Fin N) := FunctionSpaces.Internal.Evolution.timeSlice (c k.castSucc) (c k.succ)
  let mF (k : Fin N) := intervalAverageCellMean (c k.castSucc) (c k.succ) f x
  let mG (k : Fin N) := intervalAverageCellMean (c k.castSucc) (c k.succ) g x
  have hfint : Integrable (fun τ => f (x, τ)) ν := hf.integrable r.dual.q_one_lt.le
  have hgint : Integrable (fun τ => g (x, τ)) ν := hg.integrable r.q_one_lt.le
  have hleftPoint (τ : FunctionSpaces.Evolution.Time b T) :
      inner ℝ (intervalAverageProductProfile N c f (x, τ)) (g (x, τ)) =
        ∑ k : Fin N, (S k).indicator (fun τ' => inner ℝ (mF k) (g (x, τ'))) τ := by
    change ((innerSL ℝ).flip (g (x, τ)))
        (∑ k : Fin N, (S k).indicator (fun _ => mF k) τ) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hτ : τ ∈ S k
    · simp [S, mF, hτ]
      exact real_inner_comm (mF k) (g (x, τ))
    · simp [S, mF, hτ]
  have hrightPoint (τ : FunctionSpaces.Evolution.Time b T) :
      inner ℝ (f (x, τ)) (intervalAverageProductProfile N c g (x, τ)) =
        ∑ k : Fin N, (S k).indicator (fun τ' => inner ℝ (f (x, τ')) (mG k)) τ := by
    change (innerSL ℝ (f (x, τ)))
        (∑ k : Fin N, (S k).indicator (fun _ => mG k) τ) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hτ : τ ∈ S k
    · simp [S, mG, hτ]
    · simp [S, mG, hτ]
  have hleftTerm (k : Fin N) : Integrable
      (fun τ => (S k).indicator (fun τ' => inner ℝ (mF k) (g (x, τ'))) τ) ν := by
    exact (MeasureTheory.Integrable.const_inner (mF k) hgint).indicator
      (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
  have hrightTerm (k : Fin N) : Integrable
      (fun τ => (S k).indicator (fun τ' => inner ℝ (f (x, τ')) (mG k)) τ) ν := by
    exact (MeasureTheory.Integrable.inner_const hfint (mG k)).indicator
      (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
  have hleft : (∫ τ, inner ℝ (intervalAverageProductProfile N c f (x, τ)) (g (x, τ)) ∂ν) =
      ∑ k : Fin N, ∫ τ in S k, inner ℝ (mF k) (g (x, τ)) ∂ν := by
    calc
      _ = ∫ τ, ∑ k : Fin N,
          (S k).indicator (fun τ' => inner ℝ (mF k) (g (x, τ'))) τ ∂ν := by
        congr 1
        funext τ
        exact hleftPoint τ
      _ = ∑ k : Fin N,
          ∫ τ, (S k).indicator (fun τ' => inner ℝ (mF k) (g (x, τ'))) τ ∂ν := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun k _ => hleftTerm k)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simpa [S] using (MeasureTheory.integral_indicator
          (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice
            (c k.castSucc) (c k.succ)))
  have hright : (∫ τ, inner ℝ (f (x, τ)) (intervalAverageProductProfile N c g (x, τ)) ∂ν) =
      ∑ k : Fin N, ∫ τ in S k, inner ℝ (f (x, τ)) (mG k) ∂ν := by
    calc
      _ = ∫ τ, ∑ k : Fin N,
          (S k).indicator (fun τ' => inner ℝ (f (x, τ')) (mG k)) τ ∂ν := by
        congr 1
        funext τ
        exact hrightPoint τ
      _ = ∑ k : Fin N,
          ∫ τ, (S k).indicator (fun τ' => inner ℝ (f (x, τ')) (mG k)) τ ∂ν := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun k _ => hrightTerm k)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simpa [S] using (MeasureTheory.integral_indicator
          (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice
            (c k.castSucc) (c k.succ)))
  rw [hleft, hright]
  apply Finset.sum_congr rfl
  intro k _
  simpa [S, mF, mG, FunctionSpaces.Evolution.timeSliceMeasure] using
    cell_pairing_integral r (c k.castSucc) (c k.succ)
      (hc Fin.castSucc_lt_succ) f g x hf hg

private theorem raw_average_identification {n : ℕ} (r : Exponent)
    {D : Set (Space n)} [IsFiniteMeasure (FunctionSpaces.spatialMeasure D)]
    {b T : ℝ} (hbt : b < T) (N : ℕ)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : StrictMono (fun j => (c j).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hf : MemLp f r.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    let P := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt N c hc hfirst hlast
    ∃ hraw : MemLp (intervalAverageProductProfile N c f) r.dual.q
        (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      ∃ e : Lp (HilbertVec n) r.dual.q
          (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
          Lp (Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D)) r.dual.q
            (FunctionSpaces.Evolution.timeMeasure b T),
        (∀ u, ∀ᵐ τ ∂FunctionSpaces.Evolution.timeMeasure b T,
          (e u τ : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
            fun x => u (x, τ)) ∧
        e (hraw.toLp (intervalAverageProductProfile N c f)) =
            intervalAverageProductBochnerFamily D hbt r P (e (hf.toLp f)) ∧
          ‖hraw.toLp (intervalAverageProductProfile N c f) - hf.toLp f‖ =
            ‖intervalAverageProductBochnerFamily D hbt r P (e (hf.toLp f)) - e (hf.toLp f)‖ := by
  classical
  let μ := FunctionSpaces.spatialMeasure D
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let P := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt N c hc hfirst hlast
  let : Fact (1 ≤ r.dual.q) := ⟨r.dual.q_one_lt.le⟩
  obtain ⟨e, he, hesymm⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
      (E := HilbertVec n) D b T
      r.dual.q r.dual.q_lt_top.ne
  have hraw : MemLp (intervalAverageProductProfile N c f) r.dual.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    change MemLp (intervalAverageProductProfile N c f) r.dual.q (μ.prod ν)
    have hsum : MemLp (∑ k : Fin N, fun z : Space n × FunctionSpaces.Evolution.Time b T =>
        (FunctionSpaces.Internal.Evolution.timeSlice (c k.castSucc) (c k.succ)).indicator
          (fun _ => intervalAverageCellMean (c k.castSucc) (c k.succ) f z.1) z.2)
        r.dual.q (μ.prod ν) := by
      apply memLp_finsetSum' Finset.univ
      intro k _
      have hcell := raw_cell_mean_mem_lp r (c k.castSucc) (c k.succ)
        (hc Fin.castSucc_lt_succ) f hf
      have hprod : MemLp (fun z : Space n × FunctionSpaces.Evolution.Time b T =>
          intervalAverageCellMean (c k.castSucc) (c k.succ) f z.1) r.dual.q (μ.prod ν) :=
        hcell.comp_fst ν
      exact hprod.indicator
        ((FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _).preimage measurable_snd)
    convert hsum using 1
    ext z
    simp [intervalAverageProductProfile, FunctionSpaces.Internal.Evolution.timeSlice]
  let rawLp := hraw.toLp (intervalAverageProductProfile N c f)
  let avgB := intervalAverageProductBochnerFamily D hbt r P (e (hf.toLp f))
  have hcellEq : ∀ᵐ τ ∂ν, ∀ k : Fin N,
      τ ∈ FunctionSpaces.Internal.Evolution.timeSlice (c k.castSucc) (c k.succ) →
      avgB τ = (raw_cell_mean_mem_lp r (c k.castSucc) (c k.succ)
        (hc Fin.castSucc_lt_succ) f hf).toLp
          (intervalAverageCellMean (c k.castSucc) (c k.succ) f) := by
    apply ae_all_iff.mpr
    intro k
    let s := c k.castSucc
    let t := c k.succ
    have hrawcell := raw_cell_mean_mem_lp r s t (hc Fin.castSucc_lt_succ) f hf
    have hid := raw_cell_eq_bochner r s t (hc Fin.castSucc_lt_succ) f hf hrawcell e he
    have hspec := PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily_spec
      (X := Lp (HilbertVec n) r.dual.q (FunctionSpaces.spatialMeasure D)) hbt r.dual.q
      r.dual.q_lt_top.ne
    have hfamily := hspec.2.1 P (e (hf.toLp f)) k
    have hfamily' : ∀ᵐ τ ∂ν,
        τ ∈ FunctionSpaces.Internal.Evolution.timeSlice s t →
          avgB τ = (t.val - s.val)⁻¹ •
            ∫ τ in FunctionSpaces.Internal.Evolution.timeSlice s t,
              e (hf.toLp f) τ ∂ν := by
      filter_upwards [hfamily.2.1] with τ hτ
      intro hτcell
      simpa [avgB, intervalAverageProductBochnerFamily, P,
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
        FunctionSpaces.Internal.Evolution.IntervalPartition.cell,
        FunctionSpaces.Internal.Evolution.IntervalPartition.length,
        FunctionSpaces.Internal.Evolution.timeSlice, s, t] using
        hτ hτcell
    have hid' : hrawcell.toLp (intervalAverageCellMean s t f) =
        (t.val - s.val)⁻¹ • ∫ τ in FunctionSpaces.Internal.Evolution.timeSlice s t,
          e (hf.toLp f) τ ∂ν := by
      simpa [s, t] using hid
    filter_upwards [hfamily'] with τ hτ
    intro hτcell
    rw [hτ hτcell, ← hid']
  have hrawSec : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ,
      rawLp (x, τ) = intervalAverageProductProfile N c f (x, τ) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hraw.coeFn_toLp)
  have heSec : ∀ᵐ τ ∂ν,
      (e rawLp τ : Space n → HilbertVec n) =ᵐ[μ] fun x => rawLp (x, τ) := he rawLp
  have hclassEq : ∀ᵐ τ ∂ν, e rawLp τ = avgB τ := by
    filter_upwards [hrawSec, heSec, hcellEq, P.cover] with τ hrawτ heτ hcellτ hcover
    obtain ⟨k, hk⟩ := hcover
    change Fin N at k
    have hrawpoint (x : Space n) : intervalAverageProductProfile N c f (x, τ) =
        intervalAverageCellMean (c k.castSucc) (c k.succ) f x := by
      change ∑ i : Fin N,
          (FunctionSpaces.Internal.Evolution.timeSlice (c i.castSucc) (c i.succ)).indicator
            (fun _ => intervalAverageCellMean (c i.castSucc) (c i.succ) f x) τ = _
      rw [Finset.sum_eq_single k]
      · have hkQ : τ ∈ FunctionSpaces.Internal.Evolution.timeSlice
            (c k.castSucc) (c k.succ) := by
          change (c k.castSucc).val < τ.val ∧ τ.val ≤ (c k.succ).val
          exact hk
        simp [hkQ]
      · intro i _ hik
        have hnot : τ ∉ FunctionSpaces.Internal.Evolution.timeSlice (c i.castSucc) (c i.succ) := by
          intro hi
          have hi' : τ ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i := by
            change (c i.castSucc).val < τ.val ∧ τ.val ≤ (c i.succ).val
            change (c i.castSucc).val < τ.val ∧ τ.val ≤ (c i.succ).val at hi
            exact hi
          have hk' : τ ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k := by
            change (c k.castSucc).val < τ.val ∧ τ.val ≤ (c k.succ).val
            exact hk
          exact Set.disjoint_left.mp (P.disjoint hik) hi' hk'
        simp [hnot]
      · intro hk'
        exact (hk' (Finset.mem_univ k)).elim
    have hcellLp := (raw_cell_mean_mem_lp r (c k.castSucc) (c k.succ)
      (hc Fin.castSucc_lt_succ) f hf)
    have hcellEq' := hcellτ k hk
    apply Lp.ext
    filter_upwards [heτ, hrawτ, hcellLp.coeFn_toLp] with x heval hrawval hcellval
    rw [hcellEq']
    exact heval.trans (hrawval.trans ((hrawpoint x).trans hcellval.symm))
  have hclass : e rawLp = avgB := by
    apply Lp.ext
    exact hclassEq
  refine ⟨hraw, e, he, hclass, ?_⟩
  calc
    ‖rawLp - hf.toLp f‖ = ‖e (rawLp - hf.toLp f)‖ := by rw [e.norm_map]
    _ = ‖avgB - e (hf.toLp f)‖ := by rw [map_sub, hclass]

/-- (manuscript, `bridge:averaging-pairing`): Raw arbitrary
finite-cell product means belong to both conjugate product-Lp classes, agree
under product–Bochner isometries with the cell means of the time profiles, and
preserve both difference norms. The same means satisfy the integrable
finite-cell pairing identity. -/
theorem integral_inner_intervalAverageProductProfile
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hD : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (_hN : 0 < N)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : StrictMono (fun j => (c j).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (F Phi : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hF : MemLp F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hPhi : MemLp Phi p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    let P := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt N c hc hfirst hlast
    ∃ hFAvg : MemLp (intervalAverageProductProfile N c F) p.dual.q
        (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      ∃ hPhiOriginalRaw : MemLp Phi p.dual.dual.q
          (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
        ∃ hPhiAvgRaw : MemLp (intervalAverageProductProfile N c Phi) p.dual.dual.q
            (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
        ∃ eF : Lp (HilbertVec n) p.dual.q
            (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
            Lp (Lp (HilbertVec n) p.dual.q (FunctionSpaces.spatialMeasure D)) p.dual.q
              (FunctionSpaces.Evolution.timeMeasure b T),
          ∃ ePhi : Lp (HilbertVec n) p.dual.dual.q
              (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
              Lp (Lp (HilbertVec n) p.dual.dual.q (FunctionSpaces.spatialMeasure D)) p.dual.dual.q
                (FunctionSpaces.Evolution.timeMeasure b T),
            (∀ u, ∀ᵐ τ ∂FunctionSpaces.Evolution.timeMeasure b T,
              (eF u τ : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
                fun x => u (x, τ)) ∧
            (∀ u, ∀ᵐ τ ∂FunctionSpaces.Evolution.timeMeasure b T,
              (ePhi u τ : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
                fun x => u (x, τ)) ∧
            eF (hFAvg.toLp (intervalAverageProductProfile N c F)) =
                intervalAverageProductBochnerFamily D hbt p P (eF (hF.toLp F)) ∧
            ePhi (hPhiAvgRaw.toLp (intervalAverageProductProfile N c Phi)) =
                intervalAverageProductBochnerFamily D hbt p.dual P
                  (ePhi (hPhiOriginalRaw.toLp Phi)) ∧
            ‖hFAvg.toLp (intervalAverageProductProfile N c F) - hF.toLp F‖ =
                ‖intervalAverageProductBochnerFamily D hbt p P (eF (hF.toLp F)) - eF (hF.toLp F)‖ ∧
            ‖hPhiAvgRaw.toLp (intervalAverageProductProfile N c Phi) - hPhiOriginalRaw.toLp Phi‖ =
                ‖intervalAverageProductBochnerFamily D hbt p.dual P
                    (ePhi (hPhiOriginalRaw.toLp Phi)) -
                  ePhi (hPhiOriginalRaw.toLp Phi)‖ ∧
            Integrable (fun z => inner ℝ (intervalAverageProductProfile N c F z) (Phi z))
              (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
            Integrable (fun z => inner ℝ (F z) (intervalAverageProductProfile N c Phi z))
              (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
            (∫ z, inner ℝ (intervalAverageProductProfile N c F z) (Phi z)
                ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
              ∫ z, inner ℝ (F z) (intervalAverageProductProfile N c Phi z)
                ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T ∧
            MemLp (intervalAverageProductProfile N c Phi) p.q
              (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  classical
  let μ := FunctionSpaces.spatialMeasure D
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    change IsFiniteMeasure (μ.prod ν)
    infer_instance
  let P := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt N c hc hfirst hlast
  obtain ⟨hFAvg, eF, hFsection, hFid, hFnorm⟩ :=
    raw_average_identification p hbt N c hc hfirst hlast F hF
  have hPhi' : MemLp Phi p.dual.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [Exponent.dual_dual] using hPhi
  obtain ⟨hPhiAvg', ePhi', hPhiSection', hPhiId', hPhiNorm'⟩ :=
    raw_average_identification p.dual hbt N c hc hfirst hlast Phi hPhi'
  have hPhiAvg : MemLp (intervalAverageProductProfile N c Phi) p.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [Exponent.dual_dual] using hPhiAvg'
  have hLeft : Integrable
      (fun z => inner ℝ (intervalAverageProductProfile N c F z) (Phi z))
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hFAvg hPhi
  have hRight : Integrable
      (fun z => inner ℝ (F z) (intervalAverageProductProfile N c Phi z))
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hF hPhiAvg
  have hPair :
      (∫ z, inner ℝ (intervalAverageProductProfile N c F z) (Phi z)
          ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ z, inner ℝ (F z) (intervalAverageProductProfile N c Phi z)
          ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    change (∫ z, inner ℝ (intervalAverageProductProfile N c F z) (Phi z) ∂(μ.prod ν)) =
      ∫ z, inner ℝ (F z) (intervalAverageProductProfile N c Phi z) ∂(μ.prod ν)
    rw [integral_prod _ hLeft, integral_prod _ hRight]
    apply integral_congr_ae
    filter_upwards [
      PParabolic.Existence.Internal.Replacement.FluxAverage.ae_memLp_time_sections
        p.dual hF,
      PParabolic.Existence.Internal.Replacement.FluxAverage.ae_memLp_time_sections
        p hPhi] with x hxF hxPhi
    exact section_pairing p N c hc F Phi x hxF hxPhi
  exact ⟨hFAvg, hPhi', hPhiAvg', eF, ePhi', hFsection,
    hPhiSection', hFid,
    (by simpa only [P] using hPhiId'), hFnorm,
    (by simpa only [P] using hPhiNorm'), hLeft, hRight, hPair, hPhiAvg⟩

end PParabolic.FunctionSpaces.Internal.Evolution

namespace PParabolic.FunctionSpaces.Evolution

/-- Specialize the arbitrary-partition product-average and pairing result to
the fixed endpoint partition. -/
theorem integral_inner_interval_average_product
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (hN : 0 < N)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : StrictMono (fun k => (c k).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (F Φ : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hF : MemLp F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hΦ : MemLp Φ p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
      (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let E := fun (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
        (xt : Space n × FunctionSpaces.Evolution.Time b T) =>
      ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, f (xt.1, s) ∂FunctionSpaces.Evolution.timeMeasure b T) xt.2
    MemLp (E F) p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    MemLp (E Φ) p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (E F xt) (Φ xt))
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (F xt) (E Φ xt))
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ xt, inner ℝ (E F xt) (Φ xt)
        ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ xt, inner ℝ (F xt) (E Φ xt)
        ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  classical
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_intervalAverageProductProfile
    p D hb hbt N hN c hc hfirst hlast F Φ hF hΦ
  rcases h with
    ⟨hFAvg, _, _, _, _, _, _, _, _, _, _, hIntegrableLeft, hIntegrableRight,
      hPairing, hPhiAvg⟩
  refine ⟨?_, ?_, hIntegrableLeft, hIntegrableRight, hPairing⟩
  · change MemLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile N c F) p.dual.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T)
    exact hFAvg
  · change MemLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile N c Φ) p.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T)
    exact hPhiAvg

end PParabolic.FunctionSpaces.Evolution
