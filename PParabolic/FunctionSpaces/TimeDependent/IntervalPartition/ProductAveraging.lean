/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.TimeCells

import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! Finite-cell Bochner averages and their mesh-zero convergence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section


open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open MeasureTheory Set


namespace PParabolic.FunctionSpaces.TimeIntervalPartition

/-- (manuscript, `lem:e5-superposition`): Average a Bochner-valued product
function over the time cell containing the outer time. -/
def averageProduct
    {α : Type*} [MeasurableSpace α] {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (z : α × PParabolic.FunctionSpaces.Evolution.Time b T) : E :=
  ∑ k : Fin P.count,
    ({w | w.2 ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k}).indicator
      (fun w => (P.point k.succ - P.point k.castSucc)⁻¹ •
        ∫ s, F (w.1, s) ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict
          (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) z

theorem measurableSet_cell_cylinder
    {α : Type*} [MeasurableSpace α] {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T) (k : Fin P.count) :
    MeasurableSet {z : α × PParabolic.FunctionSpaces.Evolution.Time b T |
      z.2 ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k} := by
  exact (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).1.preimage
    measurable_snd

private theorem integrable_partitionCellAverage
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (k : Fin P.count) :
    Integrable
      ({z | z.2 ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k}.indicator
        (fun z => (P.point k.succ - P.point k.castSucc)⁻¹ •
          ∫ s, F (z.1, s) ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict
            (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)))
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let C : Set (α × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {z | z.2 ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k}
  let ℓ := P.point k.succ - P.point k.castSucc
  have hFcell : Integrable F (μ.prod (ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k))) :=
    hF.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hmean : Integrable
      (fun y => ℓ⁻¹ • ∫ s, F (y, s) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) μ :=
    hFcell.integral_prod_left.smul ℓ⁻¹
  have hC : MeasurableSet C := measurableSet_cell_cylinder P k
  exact (hmean.comp_fst ν).indicator hC

theorem integrable_averageProduct
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Integrable (averageProduct P F)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  classical
  unfold averageProduct
  exact integrable_finsetSum Finset.univ (fun k _ => integrable_partitionCellAverage μ P hF k)

/-- (manuscript, `lem:e5-superposition`): Arbitrary positive finite-cell
time averaging contracts the product L¹ norm. -/
theorem integral_norm_averageProduct_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    (∫ z, ‖averageProduct P F z‖
      ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤
    ∫ z, ‖F z‖ ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  classical
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let C : Fin P.count → Set (α × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    fun k => {z | z.2 ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k}
  let A : Fin P.count → α → E := fun k y =>
    (P.point k.succ - P.point k.castSucc)⁻¹ •
      ∫ s, F (y, s) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)
  have hC (k : Fin P.count) : MeasurableSet (C k) := measurableSet_cell_cylinder P k
  have hTk (k : Fin P.count) : Integrable ((C k).indicator (fun z => A k z.1)) (μ.prod ν) := by
    simpa only [A, C, ν] using integrable_partitionCellAverage μ P hF k
  have hSk (k : Fin P.count) : Integrable ((C k).indicator (fun z => ‖F z‖)) (μ.prod ν) :=
    hF.norm.indicator (hC k)
  have hbound (k : Fin P.count) :
      (∫ z, ‖(C k).indicator (fun z => A k z.1) z‖ ∂μ.prod ν) ≤
        ∫ z, (C k).indicator (fun z => ‖F z‖) z ∂μ.prod ν := by
    rw [integral_prod _ (hTk k).norm, integral_prod _ (hSk k)]
    apply integral_mono_ae (hTk k).norm.integral_prod_left (hSk k).integral_prod_left
    have hFcell (k : Fin P.count) :
        Integrable F (μ.prod (ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k))) :=
      hF.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    filter_upwards [(hFcell k).prod_right_ae] with y hy
    have hyCell : Integrable (fun s => F (y, s))
        (ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) :=
      hy
    have hlen :=
      (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).2
    have hmass :=
      (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).2.2.2
    have hscalar :
        ∫ t, ‖(C k).indicator (fun z => A k z.1) (y, t)‖ ∂ν =
          (P.point k.succ - P.point k.castSucc) * ‖A k y‖ := by
      calc
        _ = ∫ t, (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k).indicator
            (fun _ => ‖A k y‖) t ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with t
          by_cases ht : t ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k <;>
            simp [C, ht]
        _ = ν.real (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) * ‖A k y‖ := by
          rw [integral_indicator_const _
            (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).1,
            smul_eq_mul]
        _ = (P.point k.succ - P.point k.castSucc) * ‖A k y‖ := by
          dsimp [ν]
          rw [hmass]
    have hnorm :
        ‖∫ s, F (y, s) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ ≤
          ∫ s, ‖F (y, s)‖ ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) :=
      norm_integral_le_integral_norm (μ := ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k))
        (fun s => F (y, s))
    have hmean :
        (P.point k.succ - P.point k.castSucc) * ‖A k y‖ ≤
          ∫ s, ‖F (y, s)‖ ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := by
      have hnormA : ‖A k y‖ =
          (P.point k.succ - P.point k.castSucc)⁻¹ *
            ‖∫ s, F (y, s) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ := by
        change ‖(P.point k.succ - P.point k.castSucc)⁻¹ •
          ∫ s, F (y, s) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ = _
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hlen.1)]
      calc
        _ = (P.point k.succ - P.point k.castSucc) *
            ((P.point k.succ - P.point k.castSucc)⁻¹ *
              ‖∫ s, F (y, s) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖) := by
          rw [hnormA]
        _ = ‖∫ s, F (y, s) ∂ν.restrict
            (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hlen.1.ne', one_mul]
        _ ≤ _ := hnorm
    rw [hscalar]
    calc
      _ ≤ ∫ s, ‖F (y, s)‖ ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := hmean
      _ = ∫ t, (C k).indicator (fun z => ‖F z‖) (y, t) ∂ν := by
        symm
        calc
          _ = ∫ t, (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k).indicator
              (fun t => ‖F (y, t)‖) t ∂ν := by
            apply integral_congr_ae
            filter_upwards [] with t
            by_cases ht : t ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k <;>
              simp [C, ht]
          _ = _ := by
            rw [integral_indicator (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).1]
  have hsumNorm : Integrable
      (fun z => ∑ k : Fin P.count, ‖(C k).indicator (fun z => A k z.1) z‖)
      (μ.prod ν) :=
    integrable_finsetSum Finset.univ (fun k _ => (hTk k).norm)
  calc
    (∫ z, ‖averageProduct P F z‖ ∂μ.prod ν) ≤
        ∫ z, ∑ k : Fin P.count, ‖(C k).indicator (fun z => A k z.1) z‖ ∂μ.prod ν := by
      apply integral_mono (integrable_averageProduct μ P hF).norm hsumNorm
      intro z
      change ‖∑ k : Fin P.count, (C k).indicator (fun z => A k z.1) z‖ ≤ _
      exact norm_sum_le _ _
    _ = ∑ k : Fin P.count,
        ∫ z, ‖(C k).indicator (fun z => A k z.1) z‖ ∂μ.prod ν := by
      rw [integral_finsetSum Finset.univ (fun k _ => (hTk k).norm)]
    _ ≤ ∑ k : Fin P.count,
        ∫ z, (C k).indicator (fun z => ‖F z‖) z ∂μ.prod ν :=
      Finset.sum_le_sum fun k _ => hbound k
    _ = ∫ z, ‖F z‖ ∂μ.prod ν := by
      symm
      rw [← integral_finsetSum Finset.univ (fun k _ => hSk k)]
      apply integral_congr_ae
      filter_upwards [] with z
      obtain ⟨k, hk, hu⟩ :=
        PParabolic.FunctionSpaces.TimeIntervalPartition.existsUnique_mem_cell P z.2
      rw [Finset.sum_eq_single k]
      · change z.2 ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k at hk
        simp [C, hk]
      · intro l _ hl
        have hnot : z.2 ∉ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P l := by
          intro hmem
          exact hl (hu l hmem)
        simp [C, hnot]
      · intro hknot
        exact (hknot (Finset.mem_univ k)).elim

private def partitionAverageTime
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) : E :=
  ∑ k : Fin P.count,
    (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k).indicator
      (fun _ => (P.point k.succ - P.point k.castSucc)⁻¹ •
        ∫ s, f s ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict
          (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) t

private theorem integrable_partitionAverageTime
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    :
    Integrable (partitionAverageTime P f) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  classical
  unfold partitionAverageTime
  apply integrable_finsetSum
  intro k hk
  have hcell := PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k
  exact (integrable_const _).indicator hcell.1

private theorem integral_norm_partitionAverageTime_le
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, ‖partitionAverageTime P f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  classical
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let C : Fin P.count → Set (PParabolic.FunctionSpaces.Evolution.Time b T) := fun k => PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k
  let A : Fin P.count → E := fun k => (P.point k.succ - P.point k.castSucc)⁻¹ •
    ∫ s, f s ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)
  have hC (k : Fin P.count) : MeasurableSet (C k) := (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).1
  have hA (k : Fin P.count) : Integrable ((C k).indicator fun _ => A k) ν := by
    exact (integrable_const _).indicator (hC k)
  have hB (k : Fin P.count) : Integrable ((C k).indicator fun t => ‖f t‖) ν :=
    hf.norm.indicator (hC k)
  have hsum : Integrable (fun t => ∑ k : Fin P.count, ‖(C k).indicator (fun _ => A k) t‖) ν :=
    integrable_finsetSum Finset.univ (fun k _ => (hA k).norm)
  have hbound (k : Fin P.count) :
      (∫ t, ‖(C k).indicator (fun _ => A k) t‖ ∂ν) ≤
        ∫ t, (C k).indicator (fun t => ‖f t‖) t ∂ν := by
    have hlen := (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).2.1
    have hmass := (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).2.2.2
    have hscalar :
        (∫ t, ‖(C k).indicator (fun _ => A k) t‖ ∂ν) =
          (P.point k.succ - P.point k.castSucc) * ‖A k‖ := by
      calc
        _ = ∫ t, (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k).indicator (fun _ => ‖A k‖) t ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with t
          by_cases ht : t ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k <;> simp [C, ht]
        _ = ν.real (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) * ‖A k‖ := by
          rw [integral_indicator_const _ (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).1,
            smul_eq_mul]
        _ = _ := by rw [hmass]
    have hnorm :
        ‖∫ s, f s ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ ≤
          ∫ s, ‖f s‖ ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) :=
      norm_integral_le_integral_norm
        (μ := ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) (fun s => f s)
    have hmean :
        (P.point k.succ - P.point k.castSucc) * ‖A k‖ ≤
          ∫ s, ‖f s‖ ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := by
      have hnormA : ‖A k‖ =
          (P.point k.succ - P.point k.castSucc)⁻¹ *
            ‖∫ s, f s ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ := by
        dsimp [A]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hlen)]
      calc
        _ = (P.point k.succ - P.point k.castSucc) *
            ((P.point k.succ - P.point k.castSucc)⁻¹ *
              ‖∫ s, f s ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖) := by rw [hnormA]
        _ = ‖∫ s, f s ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hlen.ne', one_mul]
        _ ≤ _ := hnorm
    rw [hscalar]
    calc
      _ ≤ ∫ s, ‖f s‖ ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := hmean
      _ = ∫ t, (C k).indicator (fun t => ‖f t‖) t ∂ν := by
        symm
        rw [integral_indicator (PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k).1]
  calc
    (∫ t, ‖partitionAverageTime P f t‖ ∂ν) ≤
        ∫ t, ∑ k : Fin P.count, ‖(C k).indicator (fun _ => A k) t‖ ∂ν := by
      apply integral_mono (integrable_partitionAverageTime P).norm hsum
      intro t
      change ‖∑ k : Fin P.count, (C k).indicator (fun _ => A k) t‖ ≤ _
      exact norm_sum_le _ _
    _ = ∑ k : Fin P.count,
        ∫ t, ‖(C k).indicator (fun _ => A k) t‖ ∂ν := by
      rw [integral_finsetSum Finset.univ (fun k _ => (hA k).norm)]
    _ ≤ ∑ k : Fin P.count,
        ∫ t, (C k).indicator (fun t => ‖f t‖) t ∂ν :=
      Finset.sum_le_sum fun k _ => hbound k
    _ = ∫ t, ‖f t‖ ∂ν := by
      symm
      rw [← integral_finsetSum Finset.univ (fun k _ => hB k)]
      apply integral_congr_ae
      filter_upwards [] with t
      obtain ⟨k, hk, hu⟩ := PParabolic.FunctionSpaces.TimeIntervalPartition.existsUnique_mem_cell P t
      rw [Finset.sum_eq_single k]
      · change t ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k at hk
        simp [C, hk]
      · intro l _ hl
        have hnot : t ∉ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P l := by
          intro hmem
          exact hl (hu l hmem)
        simp [C, hnot]
      · intro hknot
        exact (hknot (Finset.mem_univ k)).elim

private theorem partitionAverageTime_sub
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    partitionAverageTime P (fun t => f t - g t) =
      fun t => partitionAverageTime P f t - partitionAverageTime P g t := by
  classical
  funext t
  unfold partitionAverageTime
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases ht : t ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k
  · simp only [Set.indicator_of_mem ht]
    rw [integral_sub (hf.mono_measure Measure.restrict_le_self)
      (hg.mono_measure Measure.restrict_le_self), smul_sub]
  · simp only [Set.indicator_of_notMem ht, sub_zero]

private theorem integral_norm_partitionAverageTime_sub_le_two
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, ‖partitionAverageTime P f t - f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      2 * ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hA := integrable_partitionAverageTime (P := P) (f := f)
  calc
    _ ≤ ∫ t, (‖partitionAverageTime P f t‖ + ‖f t‖) ∂ν := by
      apply integral_mono (hA.sub hf).norm (hA.norm.add hf.norm)
      exact fun t => norm_sub_le _ _
    _ = (∫ t, ‖partitionAverageTime P f t‖ ∂ν) +
        ∫ t, ‖f t‖ ∂ν := integral_add hA.norm hf.norm
    _ ≤ _ := by
      linarith only [integral_norm_partitionAverageTime_le P hf]

private def timeZeroExtension {b T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) (x : ℝ) : E :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem timeZeroExtension_val {b T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    timeZeroExtension f t.val = f t := by
  simp [timeZeroExtension, t.property]

private theorem integrable_timeZeroExtension {b T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (timeZeroExtension f) := by
  have hi : IntegrableOn (timeZeroExtension f) (Ioo b T) := by
    unfold IntegrableOn
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, timeZeroExtension_val,
      PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have heq : (Ioo b T).indicator (timeZeroExtension f) = timeZeroExtension f := by
    ext x
    by_cases hx : x ∈ Ioo b T
    · simp [hx, timeZeroExtension]
    · simp [hx, timeZeroExtension]
  rw [← heq]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

private theorem partitionAverageTime_eq_cell
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T)
    {k : Fin P.count} (hk : t ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) :
    partitionAverageTime P f t =
      (P.point k.succ - P.point k.castSucc)⁻¹ •
        ∫ s, f s ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict
          (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := by
  classical
  unfold partitionAverageTime
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro l hl hne
    have hnot : t ∉ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P l := by
      intro htl
      obtain ⟨j, _, hu⟩ := PParabolic.FunctionSpaces.TimeIntervalPartition.existsUnique_mem_cell P t
      have hlj : l = j := hu l htl
      have hkj : k = j := hu k hk
      exact hne (hlj.trans hkj.symm)
    simp [hnot]
  · intro hnot
    exact (hnot (Finset.mem_univ k)).elim

private theorem norm_partitionAverageTime_sub_le_of_modulus
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E)
    (hgtime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {mesh δ ε : ℝ}
    (hmod : ∀ x y : ℝ, b ≤ x → x ≤ T → b ≤ y → y ≤ T →
      |x - y| < δ → ‖g x - g y‖ ≤ ε)
    (hmesh : ∀ k : Fin P.count,
      P.point k.succ - P.point k.castSucc ≤ mesh) (hmeshδ : mesh < δ) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖partitionAverageTime P (fun s => g s.val) t - g t.val‖ ≤ ε := by
  intro t
  obtain ⟨k, hk, hu⟩ := PParabolic.FunctionSpaces.TimeIntervalPartition.existsUnique_mem_cell P t
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let ℓ := P.point k.succ - P.point k.castSucc
  have hcell := PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k
  have hlen : 0 < ℓ := hcell.2.1
  have hmass : ν.real (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) = ℓ := hcell.2.2.2
  have hmass' : (ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)).real univ = ℓ := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact hmass
  have hgcell : Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => g s.val)
      (ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) := hgtime.mono_measure Measure.restrict_le_self
  have hAvg := partitionAverageTime_eq_cell P (fun s => g s.val) t hk
  have hlin :
      ℓ⁻¹ • ∫ s, (g s.val - g t.val) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) =
        ℓ⁻¹ • ∫ s, g s.val ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) - g t.val := by
    rw [integral_sub hgcell (integrable_const _), integral_const, hmass']
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hlen.ne', one_smul]
  have hEq :
      partitionAverageTime P (fun s => g s.val) t - g t.val =
        ℓ⁻¹ • ∫ s, (g s.val - g t.val) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := by
    rw [hAvg]
    exact hlin.symm
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen)]
  have hnorm :
      ‖∫ s, (g s.val - g t.val) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ ≤ ℓ * ε := by
    calc
      _ ≤ ∫ s, ‖g s.val - g t.val‖ ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) :=
        norm_integral_le_integral_norm
          (μ := ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) (fun s => g s.val - g t.val)
      _ ≤ ∫ s, ε ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := by
        apply integral_mono_ae (hgcell.sub (integrable_const _)).norm (integrable_const _)
        filter_upwards [ae_restrict_mem hcell.1] with s hs
        change s.val ∈ Ioc (P.point k.castSucc) (P.point k.succ) at hs
        change t.val ∈ Ioc (P.point k.castSucc) (P.point k.succ) at hk
        have hdist : |s.val - t.val| ≤ ℓ := by
          rw [abs_le]
          constructor
          · dsimp [ℓ]
            linarith [hs.1, hk.2]
          · dsimp [ℓ]
            linarith [hk.1, hs.2]
        exact hmod s.val t.val s.property.1.le s.property.2.le
          t.property.1.le t.property.2.le
          (hdist.trans_lt (lt_of_le_of_lt (hmesh k) hmeshδ))
      _ = ℓ * ε := by
        rw [integral_const, hmass', smul_eq_mul]
  calc
    _ = ℓ⁻¹ * ‖∫ s, (g s.val - g t.val) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)‖ := rfl
    _ ≤ ℓ⁻¹ * (ℓ * ε) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hlen.le)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hlen.ne', one_mul]

private theorem tendsto_integral_norm_partitionAverageTime_sub
    {b T : ℝ} (hbt : b < T)
    (P : ℕ → PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (h : ℕ → ℝ)
    (hzero : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j (k : Fin (P j).count),
      (P j).point k.succ - (P j).point k.castSucc ≤ h j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Tendsto (fun j => ∫ t,
      ‖partitionAverageTime (P j) f t - f t‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have htotal : ν.real univ = T - b := by
    rw [Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,
      Real.volume_Ioo]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hbt.le)
  have htotalPos : 0 < T - b := sub_pos.mpr hbt
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / (2 * (T - b))
  have hη : 0 < η := by dsimp [η]; positivity
  let f₀ := timeZeroExtension f
  have hf₀ : Integrable f₀ := integrable_timeZeroExtension hf
  obtain ⟨g, _, hgerror, hgcont, hgint⟩ :=
    hf₀.exists_hasCompactSupport_integral_sub_le (ε := ε / 8) (by positivity)
  have happrox :
      (∫ t, ‖f t - g t.val‖ ∂ν) ≤ ε / 8 := by
    calc
      _ = ∫ x in Ioo b T, ‖f₀ x - g x‖ ∂volume := by
        calc
          _ = ∫ t, ‖f₀ t.val - g t.val‖ ∂ν := by
            apply integral_congr_ae
            filter_upwards [] with t
            change ‖f t - g t.val‖ = ‖timeZeroExtension f t.val - g t.val‖
            rw [timeZeroExtension_val]
          _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
              ‖f₀ t.val - g t.val‖ ∂(volume.comap
                (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)) := rfl
          _ = _ := integral_subtype_comap (α := ℝ) (μ := volume) (s := Ioo b T)
            measurableSet_Ioo (fun x : ℝ => ‖f₀ x - g x‖)
      _ ≤ ∫ x, ‖f₀ x - g x‖ ∂volume :=
        setIntegral_le_integral ((hf₀.sub hgint).norm)
          (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ ε / 8 := hgerror
  have hgtime : Integrable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val) ν := by
    have hgon : IntegrableOn g (Ioo b T) := hgint.mono_measure Measure.restrict_le_self
    unfold IntegrableOn at hgon
    rw [← map_comap_subtype_coe measurableSet_Ioo] at hgon
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mp hgon
  let gC : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → E := fun t => g t.val
  let : CompactSpace (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hgC : Continuous gC := hgcont.comp continuous_subtype_val
  have hgU : UniformContinuous gC := CompactSpace.uniformContinuous_of_continuous hgC
  obtain ⟨δ, hδ, hδmod⟩ := (Metric.uniformContinuous_iff.mp hgU) η hη
  have hmod : ∀ x y : ℝ, b ≤ x → x ≤ T → b ≤ y → y ≤ T →
      |x - y| < δ → ‖g x - g y‖ ≤ η := by
    intro x y hxb hxT hyb hyT hxy
    let sx : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨x, hxb, hxT⟩
    let sy : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨y, hyb, hyT⟩
    have hdist : dist sx sy < δ := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hxy
    have hval := hδmod hdist
    have hnorm : ‖g x - g y‖ < η := by
      simpa only [dist_eq_norm, gC, sx, sy] using hval
    exact hnorm.le
  have hcontErr (j : ℕ) (hj : h j < δ) :
      (∫ t, ‖partitionAverageTime (P j) (fun s => g s.val) t - g t.val‖ ∂ν) ≤
        (T - b) * η := by
    have hA := integrable_partitionAverageTime (P := P j)
      (f := fun s => g s.val)
    calc
      _ ≤ ∫ t, η ∂ν := by
        apply integral_mono (hA.sub hgtime).norm (integrable_const _)
        intro t
        exact norm_partitionAverageTime_sub_le_of_modulus (P j) g hgtime
          hmod (hmesh j) hj t
      _ = (T - b) * η := by rw [integral_const, htotal, smul_eq_mul]
  have hsplit (j : ℕ) :
      (∫ t, ‖partitionAverageTime (P j) f t - f t‖ ∂ν) ≤
        2 * (∫ t, ‖f t - g t.val‖ ∂ν) +
          ∫ t, ‖partitionAverageTime (P j) (fun s => g s.val) t - g t.val‖ ∂ν := by
    let Af : PParabolic.FunctionSpaces.Evolution.Time b T → E := partitionAverageTime (P j) f
    let Ag : PParabolic.FunctionSpaces.Evolution.Time b T → E :=
      partitionAverageTime (P j) (fun s => g s.val)
    have hAf : Integrable Af ν := integrable_partitionAverageTime (P := P j) (f := f)
    have hAg : Integrable Ag ν := integrable_partitionAverageTime (P := P j)
      (f := fun s => g s.val)
    have hsub := partitionAverageTime_sub (P := P j) hf hgtime
    have hcontract := integral_norm_partitionAverageTime_le (P := P j) (hf.sub hgtime)
    change (∫ t, ‖partitionAverageTime (P j) (fun t => f t - g t.val) t‖ ∂ν) ≤ _ at hcontract
    rw [hsub] at hcontract
    change (∫ t, ‖Af t - Ag t‖ ∂ν) ≤
      ∫ t, ‖f t - g t.val‖ ∂ν at hcontract
    have heqGF :
        (∫ t, ‖g t.val - f t‖ ∂ν) = ∫ t, ‖f t - g t.val‖ ∂ν :=
      integral_congr_ae (ae_of_all _ fun t => norm_sub_rev _ _)
    have hAB :
        (∫ t, ‖Af t - Ag t‖ + ‖Ag t - g t.val‖ ∂ν) =
          (∫ t, ‖Af t - Ag t‖ ∂ν) +
            ∫ t, ‖Ag t - g t.val‖ ∂ν :=
      integral_add ((hAf.sub hAg).norm) ((hAg.sub hgtime).norm)
    calc
      _ ≤ ∫ t, (‖Af t - Ag t‖ + ‖Ag t - g t.val‖ + ‖g t.val - f t‖) ∂ν := by
        have hsumInt : Integrable
            (fun t => ‖Af t - Ag t‖ + ‖Ag t - g t.val‖ + ‖g t.val - f t‖) ν :=
          ((hAf.sub hAg).norm.add (hAg.sub hgtime).norm).add (hgtime.sub hf).norm
        change (∫ t, ‖Af t - f t‖ ∂ν) ≤ _
        apply integral_mono ((hAf.sub hf).norm) hsumInt
        intro t
        calc
          ‖Af t - f t‖ = ‖(Af t - Ag t) + (Ag t - g t.val) + (g t.val - f t)‖ := by
            congr 1
            abel
          _ ≤ ‖Af t - Ag t‖ + ‖Ag t - g t.val‖ + ‖g t.val - f t‖ := by
            calc
              _ ≤ ‖(Af t - Ag t) + (Ag t - g t.val)‖ + ‖g t.val - f t‖ := norm_add_le _ _
              _ ≤ ‖Af t - Ag t‖ + ‖Ag t - g t.val‖ + ‖g t.val - f t‖ := by
                have h := norm_add_le (Af t - Ag t) (Ag t - g t.val)
                linarith only [h]
      _ = (∫ t, (‖Af t - Ag t‖ + ‖Ag t - g t.val‖) ∂ν) +
          (∫ t, ‖g t.val - f t‖ ∂ν) :=
        integral_add ((hAf.sub hAg).norm.add (hAg.sub hgtime).norm) (hgtime.sub hf).norm
      _ = (∫ t, ‖Af t - Ag t‖ ∂ν) +
          (∫ t, ‖Ag t - g t.val‖ ∂ν) +
          ∫ t, ‖g t.val - f t‖ ∂ν := by
        rw [hAB]
      _ ≤ (∫ t, ‖f t - g t.val‖ ∂ν) +
          (∫ t, ‖Ag t - g t.val‖ ∂ν) +
          ∫ t, ‖g t.val - f t‖ ∂ν := by
        linarith only [hcontract]
      _ = 2 * (∫ t, ‖f t - g t.val‖ ∂ν) +
          ∫ t, ‖Ag t - g t.val‖ ∂ν := by rw [heqGF]; ring
  filter_upwards [hzero.eventually (Iio_mem_nhds hδ)] with j hj
  have hbound :
      (∫ t, ‖partitionAverageTime (P j) f t - f t‖ ∂ν) ≤ ε / 4 + ε / 2 := by
    calc
      _ ≤ 2 * (∫ t, ‖f t - g t.val‖ ∂ν) +
          ∫ t, ‖partitionAverageTime (P j) (fun s => g s.val) t - g t.val‖ ∂ν := hsplit j
      _ ≤ 2 * (ε / 8) + (T - b) * η := add_le_add (mul_le_mul_of_nonneg_left happrox (by norm_num)) (hcontErr j hj)
      _ = ε / 4 + ε / 2 := by
        dsimp [η]
        field_simp [ne_of_gt htotalPos]
        ; ring
  have hlt : ε / 4 + ε / 2 < ε := by linarith
  have hnonneg : 0 ≤ ∫ t, ‖partitionAverageTime (P j) f t - f t‖ ∂ν :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hbound hlt

/-- (manuscript, `lem:e5-superposition`): Arbitrary finite positive
time cells with maximal length bounded by a vanishing real sequence give strong
product (L^1) convergence of the frozen cell mean for every Bochner integrable
product function. No nesting or equal cell lengths are assumed. -/
theorem tendsto_integral_norm_averageProduct_sub
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T)
    (P : ℕ → PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (h : ℕ → ℝ)
    (hzero : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j (k : Fin (P j).count),
      (P j).point k.succ - (P j).point k.castSucc ≤ h j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Tendsto (fun j => ∫ z,
      ‖averageProduct (P j) F z - F z‖
        ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hAvg (j : ℕ) : Integrable (averageProduct (P j) F) (μ.prod ν) :=
    integrable_averageProduct μ (P j) hF
  have hErr (j : ℕ) : Integrable
      (fun z => averageProduct (P j) F z - F z) (μ.prod ν) :=
    (hAvg j).sub hF
  have hsection : ∀ᵐ y ∂μ, Integrable (fun t => F (y, t)) ν := hF.prod_right_ae
  let e (j : ℕ) (y : α) : ℝ :=
    ∫ t, ‖averageProduct (P j) F (y, t) - F (y, t)‖ ∂ν
  have heMeas (j : ℕ) : AEStronglyMeasurable (e j) μ := by
    exact (hErr j).norm.aestronglyMeasurable.integral_prod_right'
  have hdomInt : Integrable (fun y => 2 * ∫ t, ‖F (y, t)‖ ∂ν) μ :=
    hF.integral_norm_prod_left.const_mul 2
  have hAvgPointwise (j : ℕ) (y : α) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      averageProduct (P j) F (y, t) =
        partitionAverageTime (P j) (fun t => F (y, t)) t := by
    unfold averageProduct partitionAverageTime
    apply Finset.sum_congr rfl
    intro k hk
    simp [Set.indicator]
  have hdom : ∀ᵐ y ∂μ, ∀ j, e j y ≤ 2 * ∫ t, ‖F (y, t)‖ ∂ν := by
    filter_upwards [hsection] with y hy j

    calc
      e j y = ∫ t, ‖averageProduct (P j) F (y, t) - F (y, t)‖ ∂ν := rfl
      _ = ∫ t, ‖partitionAverageTime (P j) (fun t => F (y, t)) t - F (y, t)‖ ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hAvgPointwise j y t]
      _ ≤ 2 * ∫ t, ‖F (y, t)‖ ∂ν := integral_norm_partitionAverageTime_sub_le_two (P j) hy
  have hdom' : ∀ j, ∀ᵐ y ∂μ, ‖e j y‖ ≤ 2 * ∫ t, ‖F (y, t)‖ ∂ν := by
    intro j
    filter_upwards [hdom] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hy j
  have hpoint : ∀ᵐ y ∂μ,
      Tendsto (fun j => e j y) atTop (𝓝 0) := by
    filter_upwards [hsection] with y hy
    have hconv := tendsto_integral_norm_partitionAverageTime_sub hbt P h hzero hmesh hy
    convert hconv using 1
    funext j
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hAvgPointwise j y t]
  have hIntConv := tendsto_integral_of_dominated_convergence
    (fun y => 2 * ∫ t, ‖F (y, t)‖ ∂ν) heMeas hdomInt hdom' hpoint
  have hprod (j : ℕ) :
      (∫ z, ‖averageProduct (P j) F z - F z‖ ∂μ.prod ν) =
        ∫ y, e j y ∂μ := by
    simp only [e]
    exact integral_prod _ (hErr j).norm
  have hIntConv' : Tendsto (fun j => ∫ y, e j y ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using hIntConv
  convert hIntConv' using 1
  funext j
  exact hprod j

end PParabolic.FunctionSpaces.TimeIntervalPartition

end
