/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.TimeCells
public import PParabolic.Equation.API.FrozenPartitionAverage

import PParabolic.Equation.Evolution.CellReaction
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-! Measurability and norm bounds for state-frozen partition averages. -/

public section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace PParabolic.Equation.Reaction
private def partitionCellScalarAverage
    {Y : Type*} {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (k : Fin P.count) (y : Y × PParabolic.FunctionSpaces.Evolution.Time b T)
    (r : ℝ) : ℝ :=
  (∫ s, f y.1 s r ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict
    (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) / (P.point k.succ - P.point k.castSucc)

private theorem partitionCell_scalar_conditions
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable
      (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    (k : Fin P.count) :
    (∀ r, AEStronglyMeasurable
      (fun y : Y × PParabolic.FunctionSpaces.Evolution.Time b T =>
        partitionCellScalarAverage P f k y r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ∧
    ∀ᵐ y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (fun r => partitionCellScalarAverage P f k y r) ∧
        ∀ r, |partitionCellScalarAverage P f k y r| ≤ |M| := by
  let τ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let ν := τ.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)
  let μst := μ.prod τ
  have hcell := PParabolic.FunctionSpaces.TimeIntervalPartition.measure_cell_eq P k
  have hlen : 0 < P.point k.succ - P.point k.castSucc := hcell.2.1
  have hle : μ.prod ν ≤ μ.prod τ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hp : QuasiMeasurePreserving
      (fun w : (Y × PParabolic.FunctionSpaces.Evolution.Time b T) ×
          PParabolic.FunctionSpaces.Evolution.Time b T => (w.1.1, w.2))
      (μst.prod ν) (μ.prod ν) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (quasiMeasurePreserving_fst (μ := μ) (ν := τ))
      (QuasiMeasurePreserving.id ν)
  have hνmass : ν.real Set.univ = P.point k.succ - P.point k.castSucc := by
    change (ν Set.univ).toReal = _
    rw [Measure.restrict_apply_univ]
    exact hcell.2.2.2
  constructor
  · intro r
    have hfun : AEStronglyMeasurable
        (fun w : (Y × PParabolic.FunctionSpaces.Evolution.Time b T) ×
            PParabolic.FunctionSpaces.Evolution.Time b T => f w.1.1 w.2 r)
        (μst.prod ν) :=
      ((hm r).mono_measure hle).comp_quasiMeasurePreserving hp
    have hI : AEStronglyMeasurable
        (fun y : Y × PParabolic.FunctionSpaces.Evolution.Time b T =>
          ∫ s, f y.1 s r ∂ν) μst := hfun.integral_prod_right'
    simpa [partitionCellScalarAverage, ν, τ, div_eq_mul_inv] using
      hI.mul_const (P.point k.succ - P.point k.castSucc)⁻¹
  · have hrat : ∀ q : ℚ, ∀ᵐ y ∂μst,
        AEStronglyMeasurable (fun s => f y.1 s q) ν := by
      intro q
      have hq : AEStronglyMeasurable
          (fun w : (Y × PParabolic.FunctionSpaces.Evolution.Time b T) ×
              PParabolic.FunctionSpaces.Evolution.Time b T => f w.1.1 w.2 q)
          (μst.prod ν) :=
        ((hm q).mono_measure hle).comp_quasiMeasurePreserving hp
      exact hq.prodMk_left
    have hsections : ∀ᵐ y ∂μst, ∀ᵐ s ∂ν,
        Continuous (fun r => f y.1 s r) ∧ ∀ r, |f y.1 s r| ≤ M := by
      have hpull : ∀ᵐ w ∂(μst.prod ν),
          Continuous (fun r => f w.1.1 w.2 r) ∧ ∀ r, |f w.1.1 w.2 r| ≤ M :=
        hp.ae (hg.filter_mono (ae_mono hle))
      exact Measure.ae_ae_of_ae_prod hpull
    filter_upwards [ae_all_iff.mpr hrat, hsections] with y hym hys
    have hc : ∀ᵐ s ∂ν, Continuous (fun r => f y.1 s r) :=
      hys.mono fun _ hs => hs.1
    have hm' : ∀ r : ℝ, AEStronglyMeasurable (fun s => f y.1 s r) ν :=
      PParabolic.Equation.Internal.Evolution.aestronglyMeasurable_all_scalar_of_rat ν (fun s r => f y.1 s r)
        (fun q => hym q) hc
    have hb (r : ℝ) : ∀ᵐ s ∂ν, ‖f y.1 s r‖ ≤ |M| :=
      hys.mono fun _ hs => by
        rw [Real.norm_eq_abs]
        exact (hs.2 r).trans (le_abs_self M)
    have hcontinuous : Continuous (fun r => ∫ s, f y.1 s r ∂ν) :=
      continuous_of_dominated hm' hb (integrable_const |M|) hc
    refine ⟨?_, ?_⟩
    · simpa [partitionCellScalarAverage] using
        hcontinuous.div_const (P.point k.succ - P.point k.castSucc)
    · intro r
      have hi := norm_integral_le_of_norm_le_const (hb r)
      rw [Real.norm_eq_abs, hνmass] at hi
      rw [partitionCellScalarAverage, abs_div, abs_of_pos hlen]
      exact (div_le_iff₀ hlen).2 hi

/-- (manuscript, `lem:e5-superposition`): the frozen partition average
is jointly almost everywhere strongly measurable for every measurable state. -/
theorem aestronglyMeasurable_frozenPartitionAverage
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable
      (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hz : AEStronglyMeasurable z
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    AEStronglyMeasurable
      (PParabolic.Equation.Reaction.frozenPartitionAverage P f z)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  classical
  let μst := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let C : Fin P.count → Set (Y × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    fun k => {y | y.2.val ∈ Ioc (P.point k.castSucc) (P.point k.succ)}
  have hC (k : Fin P.count) : MeasurableSet (C k) := by
    exact measurableSet_Ioc.preimage
      (measurable_subtype_coe.comp measurable_snd)
  have hcell (k : Fin P.count) := partitionCell_scalar_conditions μ P f M hm hg k
  have hcomp (k : Fin P.count) : AEStronglyMeasurable
      (fun y => partitionCellScalarAverage P f k y (z y)) μst :=
    PParabolic.Analysis.Internal.aestronglyMeasurable_superposition
      (hcell k).1 ((hcell k).2.mono fun _ hy => hy.1) hz
  have hsum := Finset.aestronglyMeasurable_sum Finset.univ
    (fun k _ => (hcomp k).indicator (hC k))
  have heq : PParabolic.Equation.Reaction.frozenPartitionAverage P f z =
      fun y => ∑ k : Fin P.count,
        (C k).indicator (fun y => partitionCellScalarAverage P f k y (z y)) y := by
    funext y
    simp [PParabolic.Equation.Reaction.frozenPartitionAverage, C,
      Set.indicator_apply, partitionCellScalarAverage, PParabolic.FunctionSpaces.TimeIntervalPartition.cell]
  rw [heq]
  convert hsum using 1
  funext y
  simp only [Finset.sum_apply]

private theorem frozenPartitionAverage_eq_cellScalarAverage
    {Y : Type*} {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (y : Y × PParabolic.FunctionSpaces.Evolution.Time b T)
    (k : Fin P.count)
    (hk : y.2.val ∈ Ioc (P.point k.castSucc) (P.point k.succ))
    (hu : ∀ l, y.2.val ∈ Ioc (P.point l.castSucc) (P.point l.succ) → l = k) :
    PParabolic.Equation.Reaction.frozenPartitionAverage P f z y =
      partitionCellScalarAverage P f k y (z y) := by
  classical
  unfold PParabolic.Equation.Reaction.frozenPartitionAverage
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp only [if_pos hk]
    rfl
  · intro l _ hlk
    by_cases hmem : y.2.val ∈ Ioc (P.point l.castSucc) (P.point l.succ)
    · exact (hlk (hu l hmem)).elim
    · simp [hmem]

/-- (manuscript, `lem:e5-superposition`): the frozen partition average obeys
the original real bound almost everywhere, without a sign condition on M. -/
theorem ae_norm_frozenPartitionAverage_le
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable
      (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (_hz : AEStronglyMeasurable z
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∀ᵐ y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖PParabolic.Equation.Reaction.frozenPartitionAverage P f z y‖ ≤ |M| := by
  classical
  let μst := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hcell (k : Fin P.count) := partitionCell_scalar_conditions μ P f M hm hg k
  have hbound : ∀ᵐ y ∂μst, ∀ k : Fin P.count, ∀ r,
      |partitionCellScalarAverage P f k y r| ≤ |M| :=
    ae_all_iff.mpr fun k => (hcell k).2.mono fun _ hy => hy.2
  filter_upwards [hbound] with y hy
  obtain ⟨k, hk, hu⟩ := PParabolic.FunctionSpaces.TimeIntervalPartition.existsUnique_mem_cell P y.2
  rw [frozenPartitionAverage_eq_cellScalarAverage P f z y k hk hu]
  simpa only [Real.norm_eq_abs] using hy k (z y)

/-- (manuscript, `lem:e5-superposition`): every finite or infinite ENNReal
exponent gives MemLp membership for each AE strongly measurable state. -/
theorem memLp_frozenPartitionAverage
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable
      (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hz : AEStronglyMeasurable z
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (q : ℝ≥0∞) :
    MemLp (PParabolic.Equation.Reaction.frozenPartitionAverage P f z) q
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  exact MemLp.of_bound
    (aestronglyMeasurable_frozenPartitionAverage μ P f M hm hg hz) |M|
    (ae_norm_frozenPartitionAverage_le μ P f M hm hg hz)


end PParabolic.Equation.Reaction
