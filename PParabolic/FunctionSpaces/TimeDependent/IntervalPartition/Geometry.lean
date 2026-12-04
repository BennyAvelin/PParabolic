/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.TimeCells
public import PParabolic.FunctionSpaces.TimeDependent.TimeTranslationIntegrals

import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.NullMeasurable
import PParabolic.FunctionSpaces.TimeDependent.TimeSliceMeasure


/-! Geometry of endpoint partitions and the associated time cells. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace Wiener.Evolution.IntervalPartition

structure _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition (b T : ℝ) (_hbt : b < T) where
  Cell : Type
  [cellCountable : Countable Cell]
  left : Cell → PParabolic.FunctionSpaces.Evolution.ClosedTime b T
  right : Cell → PParabolic.FunctionSpaces.Evolution.ClosedTime b T
  positive : ∀ i, (left i).val < (right i).val
  disjoint : Pairwise fun i j => Disjoint
    {t : PParabolic.FunctionSpaces.Evolution.Time b T | (left i).val < t.val ∧ t.val ≤ (right i).val}
    {t : PParabolic.FunctionSpaces.Evolution.Time b T | (left j).val < t.val ∧ t.val ≤ (right j).val}
  cover : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∃ i, (left i).val < t.val ∧ t.val ≤ (right i).val

attribute [instance] PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.cellCountable

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) (i : P.Cell) :
    Set (PParabolic.FunctionSpaces.Evolution.Time b T) := {t | (P.left i).val < t.val ∧ t.val ≤ (P.right i).val}

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) (i : P.Cell) : ℝ :=
  (P.right i).val - (P.left i).val

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) : ℝ :=
  sSup (range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P))

private theorem partition_cell_measurable {b T : ℝ} {hbt : b < T}
    (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) (i : P.Cell) : MeasurableSet (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) := by
  exact measurableSet_Ioc.preimage measurable_subtype_coe

private theorem partition_cell_measure {b T : ℝ} {hbt : b < T}
    (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) (i : P.Cell) :
    PParabolic.FunctionSpaces.Evolution.timeMeasure b T (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) = ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (partition_cell_measurable P i)]
  apply le_antisymm
  · calc
      _ ≤ volume (Ioc (P.left i).val (P.right i).val) := measure_mono (by
        rintro y ⟨τ, hτ, rfl⟩
        exact hτ)
      _ = _ := Real.volume_Ioc
  · calc
      _ = volume (Ioo (P.left i).val (P.right i).val) := Real.volume_Ioo.symm
      _ ≤ _ := measure_mono (by
        intro y hy
        refine ⟨⟨y, lt_of_le_of_lt (P.left i).property.1 hy.1,
          lt_of_lt_of_le hy.2 (P.right i).property.2⟩, ?_, rfl⟩
        exact ⟨hy.1, hy.2.le⟩)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) :
    Nonempty P.Cell ∧ 0 < PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P ∧ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P ≤ T-b ∧
    ∀ i, MeasurableSet (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) ∧ 0 < PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i ∧
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i := by
  have hmass : PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ ≠ 0 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt))
  have : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := ⟨by
    intro h
    apply hmass
    rw [h]
    rfl⟩
  obtain ⟨t, i, _hi⟩ := P.cover.exists
  have : Nonempty P.Cell := ⟨i⟩
  have hupper : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P j ≤ T-b := by
    intro j
    exact sub_le_sub (P.right j).property.2 (P.left j).property.1
  have hbounded : BddAbove (range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P)) := ⟨T-b, by
    rintro a ⟨j, rfl⟩
    exact hupper j⟩
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact (sub_pos.mpr (P.positive i)).trans_le
      (le_csSup hbounded (mem_range_self i))
  · exact csSup_le (Set.range_nonempty _) (by rintro a ⟨j, rfl⟩; exact hupper j)
  · intro j
    refine ⟨Wiener.Evolution.IntervalPartition.partition_cell_measurable P j, sub_pos.mpr (P.positive j), ?_⟩
    rw [Measure.real, Wiener.Evolution.IntervalPartition.partition_cell_measure]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (P.positive j).le)

structure _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid (b T : ℝ) (_hbt : b < T) where
  intervals : ℕ
  node : Fin (intervals+2) → ℝ
  strict : StrictMono node
  first : node 0 = b
  last : node (Fin.last (intervals+1)) = T

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (i : Fin (P.intervals+1)) : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
  {t | P.node i.castSucc < t.val ∧ t.val ≤ P.node i.succ}

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (i : Fin (P.intervals+1)) : ℝ := P.node i.succ-P.node i.castSucc

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridMesh {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt) : ℝ :=
  sSup (range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P))

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.step {E : Type*} [AddCommGroup E] {b T : ℝ} {hbt : b < T}
    (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt) (u : Fin (P.intervals+2) → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : E :=
  ∑ i : Fin (P.intervals+1), (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P i).indicator (fun _ => u i.succ) t

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt) (u : Fin (P.intervals+2) → E)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : E :=
  u 0 + ∑ i : Fin (P.intervals+1),
    min 1 (max 0 ((t.val-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) • (u i.succ-u i.castSucc)

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope {E : Type*} [AddCommGroup E] [Module ℝ E]
    {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt) (u : Fin (P.intervals+2) → E)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) : E :=
  ∑ i : Fin (P.intervals+1), (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P i).indicator
    (fun _ => (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)⁻¹ • (u i.succ-u i.castSucc)) t

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {b T ρ : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt) (u : Fin (P.intervals+2) → E)
    (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ)) : E :=
  PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeShift hρ t)) -
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.eulerTimeRestrict hρ t))

private theorem grid_partition_characterization {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt) :
    ∃ Q : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt, ∃ e : Q.Cell ≃ Fin (P.intervals+1),
      (∀ i, (Q.left i).val = P.node (e i).castSucc ∧ (Q.right i).val = P.node (e i).succ) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh Q = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridMesh P := by
  classical
  let endpoint (i : Fin (P.intervals+2)) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
    ⟨P.node i, ⟨by simpa only [P.first] using P.strict.monotone (Fin.zero_le i),
      by simpa only [P.last] using P.strict.monotone (Fin.le_last i)⟩⟩
  have hdisjoint : Pairwise fun i j : Fin (P.intervals+1) => Disjoint
      {t : PParabolic.FunctionSpaces.Evolution.Time b T | P.node i.castSucc < t.val ∧ t.val ≤ P.node i.succ}
      {t : PParabolic.FunctionSpaces.Evolution.Time b T | P.node j.castSucc < t.val ∧ t.val ≤ P.node j.succ} := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hn : P.node i.succ ≤ P.node j.castSucc := P.strict.monotone hij
      exact (not_lt_of_ge (hti.2.trans hn)) htj.1
    · have hn : P.node j.succ ≤ P.node i.castSucc := P.strict.monotone hji
      exact (not_lt_of_ge (htj.2.trans hn)) hti.1
  have hcover : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∃ i : Fin (P.intervals+1),
      P.node i.castSucc < t.val ∧ t.val ≤ P.node i.succ := by
    intro t
    have hex : ∃ k : Fin (P.intervals+2), t.val ≤ P.node k :=
      ⟨Fin.last (P.intervals+1), by rw [P.last]; exact t.property.2.le⟩
    let j := Fin.find (fun k : Fin (P.intervals+2) => t.val ≤ P.node k) hex
    have hj : t.val ≤ P.node j := Fin.find_spec hex
    have hj0 : j ≠ 0 := by
      intro hz
      rw [hz, P.first] at hj
      exact (not_le_of_gt t.property.1) hj
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hj0
    have hij : i.castSucc < j := by rw [← hi]; exact Fin.castSucc_lt_succ
    refine ⟨i, lt_of_not_ge (Fin.find_min hex hij), ?_⟩
    rw [hi]
    exact hj
  let Q : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt := {
    Cell := Fin (P.intervals+1)
    left := fun i => endpoint i.castSucc
    right := fun i => endpoint i.succ
    positive := fun i => P.strict (Fin.castSucc_lt_succ)
    disjoint := hdisjoint
    cover := Eventually.of_forall hcover }
  exact ⟨Q, Equiv.refl _, (fun _ => ⟨rfl, rfl⟩), rfl⟩

/- Finite telescoping, adapted from the baseline AffineProfiles proof. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
private theorem sum_jumps_before {K : ℕ} (u : Fin (K + 1) → E)
    (j : Fin (K + 1)) :
    (∑ i : Fin K, if i.val < j.val then u i.succ - u i.castSucc else 0) =
      u j - u 0 := by
  induction K with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp only [Fin.sum_univ_zero, sub_self]
  | succ K ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, sub_self]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        Nat.succ_lt_succ_iff]
      simp only [Fin.castSucc_succ]
      rw [ih (fun i => u i.succ) j]
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
      abel


private theorem ramp_cell {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (k i : Fin (P.intervals+1)) (x : ℝ)
    (hl : P.node k.castSucc ≤ x) (hr : x ≤ P.node k.succ) :
    min 1 (max 0 ((x-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) =
      if i.val < k.val then 1 else
        if i = k then (x-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k else 0 := by
  have hh : 0 < PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i := sub_pos.mpr (P.strict Fin.castSucc_lt_succ)
  by_cases hik : i.val < k.val
  · rw [if_pos hik]
    have hin : P.node i.succ ≤ P.node k.castSucc := P.strict.monotone hik
    have hθ : 1 ≤ (x-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i := by
      apply (le_div_iff₀ hh).mpr
      dsimp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength]
      linarith only [hin, hl]
    rw [max_eq_right (zero_le_one.trans hθ), min_eq_left hθ]
  · rw [if_neg hik]
    by_cases he : i = k
    · subst i
      have hθ0 := div_nonneg (sub_nonneg.mpr hl) hh.le
      have hθ1 : (x-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k ≤ 1 := by
        apply (div_le_one hh).mpr
        exact sub_le_sub_right hr _
      rw [if_pos rfl, max_eq_right hθ0, min_eq_right hθ1]
    · rw [if_neg he]
      have hki : k.val < i.val := by
        have hne : i.val ≠ k.val := fun h => he (Fin.ext h)
        omega
      have hin : P.node k.succ ≤ P.node i.castSucc := P.strict.monotone hki
      have hθ : (x-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr.trans hin)) hh.le
      rw [max_eq_left hθ, min_eq_right zero_le_one]

private theorem raw_affine_cell {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (u : Fin (P.intervals+2) → E) (k : Fin (P.intervals+1)) (x : ℝ)
    (hl : P.node k.castSucc ≤ x) (hr : x ≤ P.node k.succ) :
    u 0 + (∑ i : Fin (P.intervals+1),
      min 1 (max 0 ((x-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) • (u i.succ-u i.castSucc)) =
    (1-(x-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k) • u k.castSucc +
      ((x-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k) • u k.succ := by
  let θ := (x-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k
  have hsum : (∑ i : Fin (P.intervals+1),
      min 1 (max 0 ((x-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) • (u i.succ-u i.castSucc)) =
      (∑ i : Fin (P.intervals+1), if i.val < k.val then u i.succ-u i.castSucc else 0) +
        θ • (u k.succ-u k.castSucc) := by
    have hs : (∑ i : Fin (P.intervals+1), if k = i then θ • (u i.succ-u i.castSucc) else 0) =
        θ • (u k.succ-u k.castSucc) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ramp_cell P k i x hl hr]
    by_cases hik : i.val < k.val
    · have hne : k ≠ i := by intro he; subst i; exact Nat.lt_irrefl _ hik
      simp only [hik, ↓reduceIte, one_smul, hne, add_zero]
    · by_cases he : i = k
      · subst i
        simp only [Nat.lt_irrefl, ↓reduceIte, zero_add, θ]
      · simp only [hik, he, Ne.symm he, ↓reduceIte, zero_smul, add_zero]
  rw [hsum]
  have hj := sum_jumps_before u k.castSucc
  simp only [Fin.val_castSucc] at hj
  rw [hj]
  change u 0 + (u k.castSucc-u 0 + θ • (u k.succ-u k.castSucc)) =
    (1-θ) • u k.castSucc + θ • u k.succ
  rw [sub_smul, one_smul, smul_sub]
  abel

private theorem raw_affine_node {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (u : Fin (P.intervals+2) → E) (j : Fin (P.intervals+2)) :
    u 0 + (∑ i : Fin (P.intervals+1),
      min 1 (max 0 ((P.node j-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) •
        (u i.succ-u i.castSucc)) = u j := by
  have hramp (i : Fin (P.intervals+1)) :
      min 1 (max 0 ((P.node j-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) =
        if i.val < j.val then 1 else 0 := by
    have hh : 0 < PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i := sub_pos.mpr (P.strict Fin.castSucc_lt_succ)
    by_cases h : i.val < j.val
    · rw [if_pos h]
      have hnodes : P.node i.succ ≤ P.node j := P.strict.monotone h
      have hθ : 1 ≤ (P.node j-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i := by
        apply (le_div_iff₀ hh).mpr
        dsimp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength]
        linarith only [hnodes]
      rw [max_eq_right (zero_le_one.trans hθ), min_eq_left hθ]
    · rw [if_neg h]
      have hnodes : P.node j ≤ P.node i.castSucc := P.strict.monotone (Nat.le_of_not_gt h)
      have hθ : (P.node j-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnodes) hh.le
      rw [max_eq_left hθ, min_eq_right zero_le_one]
  simp_rw [hramp, ite_smul, one_smul, zero_smul]
  rw [sum_jumps_before]
  exact add_sub_cancel _ _

private def gridNode {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (i : Fin (P.intervals+2)) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨P.node i, ⟨by simpa only [P.first] using P.strict.monotone (Fin.zero_le i),
    by simpa only [P.last] using P.strict.monotone (Fin.le_last i)⟩⟩

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
private theorem partial_grid_mass {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (k : Fin (P.intervals+1)) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t).real (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P k) =
      min (max (t.val-P.node k.castSucc) 0) (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k) := by
  let a := gridNode P k.castSucc
  let c := gridNode P k.succ
  let z : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨min t.val c.val,
    le_min t.property.1 c.property.1, (min_le_left _ _).trans t.property.2⟩
  have hi : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P k ∩ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t = PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a z := by
    ext τ
    change ((a.val < τ.val ∧ τ.val ≤ c.val) ∧ (b < τ.val ∧ τ.val ≤ t.val)) ↔
      (a.val < τ.val ∧ τ.val ≤ min t.val c.val)
    constructor
    · rintro ⟨⟨ha, hc⟩, hb, ht⟩
      exact ⟨ha, le_min ht hc⟩
    · rintro ⟨ha, hz⟩
      exact ⟨⟨ha, hz.trans (min_le_right _ _)⟩,
        a.property.1.trans_lt ha, hz.trans (min_le_left _ _)⟩
  have hm : MeasurableSet (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P k) := measurableSet_Ioc.preimage measurable_subtype_coe
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, measureReal_restrict_apply hm, hi,
    Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice, ENNReal.toReal_ofReal']
  change max (min t.val c.val-a.val) 0 = min (max (t.val-a.val) 0) (c.val-a.val)
  have hh : 0 < c.val-a.val := P.strict Fin.castSucc_lt_succ |> sub_pos.mpr
  by_cases hta : t.val ≤ a.val
  · rw [max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans hta)),
      max_eq_right (sub_nonpos.mpr hta), min_eq_left hh.le]
  · have hat := (lt_of_not_ge hta).le
    by_cases htc : t.val ≤ c.val
    · rw [min_eq_left htc, max_eq_left (sub_nonneg.mpr hat),
        min_eq_left (sub_le_sub_right htc _)]
    · have hct := (lt_of_not_ge htc).le
      rw [min_eq_right hct, max_eq_left hh.le,
        max_eq_left (sub_nonneg.mpr hat), min_eq_right (sub_le_sub_right hct _)]

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integrable_slope {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (u : Fin (P.intervals+2) → E) : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope P u) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope
  apply integrable_finsetSum
  intro i _
  exact (integrable_const _).indicator (measurableSet_Ioc.preimage measurable_subtype_coe)

private theorem grid_primitive {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (u : Fin (P.intervals+2) → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope P u) t = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u t-u 0 := by
  change (∫ τ, ∑ i : Fin (P.intervals+1), (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P i).indicator
    (fun _ => (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)⁻¹ • (u i.succ-u i.castSucc)) τ
    ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u t-u 0
  rw [integral_finsetSum]
  · simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro k _
    have hm : MeasurableSet (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P k) := measurableSet_Ioc.preimage measurable_subtype_coe
    rw [integral_indicator_const _ hm, partial_grid_mass, smul_smul]
    have hh : 0 < PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k := sub_pos.mpr (P.strict Fin.castSucc_lt_succ)
    have hclip : min 1 (max 0 ((t.val-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k)) =
        min (max (t.val-P.node k.castSucc) 0) (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k) / PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k := by
      calc
        _ = min (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k / PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k)
            (max (0 / PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k) ((t.val-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k)) := by
          rw [div_self hh.ne', zero_div]
        _ = min (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k) (max 0 (t.val-P.node k.castSucc)) / PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k := by
          rw [max_div_div_right hh.le, min_div_div_right hh.le]
        _ = _ := by rw [min_comm, max_comm 0]
    rw [hclip, div_eq_mul_inv]
  · intro k _
    exact ((integrable_const _).indicator
      (measurableSet_Ioc.preimage measurable_subtype_coe)).integrableOn

omit [CompleteSpace E] in
private theorem slope_on_cell {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt)
    (u : Fin (P.intervals+2) → E) (k : Fin (P.intervals+1)) (t : PParabolic.FunctionSpaces.Evolution.Time b T)
    (ht : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P k) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope P u t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k)⁻¹ • (u k.succ-u k.castSucc) := by
  classical
  unfold PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem ht _
  · intro i _ hik
    apply Set.indicator_of_notMem
    intro hit
    rcases lt_or_gt_of_ne hik with hik | hki
    · have hn : P.node i.succ ≤ P.node k.castSucc := P.strict.monotone hik
      exact (not_lt_of_ge (hit.2.trans hn)) ht.1
    · have hn : P.node k.succ ≤ P.node i.castSucc := P.strict.monotone hki
      exact (not_lt_of_ge (ht.2.trans hn)) hit.1
  · intro h
    exact False.elim (h (Finset.mem_univ k))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem time_ae_ne_real {b T : ℝ} (a : ℝ) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ≠ a := by
  have hr : ∀ᵐ x ∂volume.restrict (Ioo b T), x ≠ a := ae_restrict_of_ae (by simp [ae_iff])
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hr
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hr

private theorem affine_source_characterization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Grid b T hbt) (u : Fin (P.intervals+2) → E) :
    Continuous (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u) ∧
    (∀ i : Fin (P.intervals+2), PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u
      ⟨P.node i, ⟨by have := P.strict.monotone (Fin.zero_le i); simpa [P.first] using this,
        by have := P.strict.monotone (Fin.le_last i); simpa [P.last] using this⟩⟩ = u i) ∧
    (∀ i t, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridCell P i → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
      (1-(t.val-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i) • u i.castSucc +
        ((t.val-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i) • u i.succ) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, HasDerivAt
      (fun τ : ℝ => u 0 + ∑ i : Fin (P.intervals+1),
        min 1 (max 0 ((τ-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) • (u i.succ-u i.castSucc))
      (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope P u t) t.val) ∧
    (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u t-PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine P u s = ∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.slope P u τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.affine
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_const.min (continuous_const.max
        ((continuous_subtype_val.sub continuous_const).div_const _))).smul continuous_const)
  · intro i
    exact raw_affine_node P u i
  · intro i t ht
    exact raw_affine_cell P u i t.val ht.1.le ht.2
  · obtain ⟨Q, e, he, _hmesh⟩ := grid_partition_characterization P
    have havoid : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ i : Fin (P.intervals+2), t.val ≠ P.node i :=
      ae_all_iff.mpr fun i => time_ae_ne_real (P.node i)
    filter_upwards [Q.cover, havoid] with t ht hne
    obtain ⟨j, hj⟩ := ht
    let k := e j
    have hl : P.node k.castSucc < t.val := by rw [← (he j).1]; exact hj.1
    have hrle : t.val ≤ P.node k.succ := by rw [← (he j).2]; exact hj.2
    have hr : t.val < P.node k.succ := lt_of_le_of_ne hrle (hne k.succ)
    rw [slope_on_cell P u k t ⟨hl, hrle⟩]
    have hd := ((((hasDerivAt_id t.val).sub_const (P.node k.castSucc)).div_const
      (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k)).smul_const (u k.succ-u k.castSucc)).const_add (u k.castSucc)
    have hloc : (fun τ : ℝ => u 0 + ∑ i : Fin (P.intervals+1),
        min 1 (max 0 ((τ-P.node i.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P i)) • (u i.succ-u i.castSucc))
        =ᶠ[𝓝 t.val] (fun τ => u k.castSucc +
          ((τ-P.node k.castSucc)/PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.gridLength P k) • (u k.succ-u k.castSucc)) := by
      filter_upwards [Ioo_mem_nhds hl hr] with x hx
      rw [raw_affine_cell P u k x hx.1.le hx.2.le, sub_smul, one_smul, smul_sub]
      abel
    simpa only [one_div] using hd.congr_of_eventuallyEq hloc
  · intro s t hst
    have hi := PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt (integrable_slope P u) s t hst
    rw [grid_primitive P u t, grid_primitive P u s, sub_sub_sub_cancel_right] at hi
    exact hi

end Wiener.Evolution.IntervalPartition
end

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition

/-- (manuscript, `bridge:averaging-pairing`): The interval
partition associated with strictly increasing finite endpoints. -/
def ofEndpoints {b T : ℝ} (hbt : b < T) (N : ℕ)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : StrictMono (fun j => (c j).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T) :
    FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt := by
  have hdisjoint : Pairwise fun i j : Fin N => Disjoint
      {t : FunctionSpaces.Evolution.Time b T |
        (c i.castSucc).val < t.val ∧ t.val ≤ (c i.succ).val}
      {t : FunctionSpaces.Evolution.Time b T |
        (c j.castSucc).val < t.val ∧ t.val ≤ (c j.succ).val} := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    rcases lt_or_gt_of_ne hij with hij' | hji
    · have hidx : i.succ ≤ j.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      exact (not_lt_of_ge (hi.2.trans (hc.monotone hidx))) hj.1
    · have hidx : j.succ ≤ i.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      exact (not_lt_of_ge (hj.2.trans (hc.monotone hidx))) hi.1
  have hcover : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      ∃ k : Fin N, (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val := by
    apply Filter.Eventually.of_forall
    intro t
    have hex : ∃ k : Fin (N + 1), t.val ≤ (c k).val :=
      ⟨Fin.last N, by rw [hlast]; exact t.property.2.le⟩
    let j := Fin.find (fun k : Fin (N + 1) => t.val ≤ (c k).val) hex
    have hj : t.val ≤ (c j).val := Fin.find_spec hex
    have hj0 : j ≠ 0 := by
      intro hz
      rw [hz, hfirst] at hj
      exact (not_le_of_gt t.property.1) hj
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hj0
    refine ⟨i, ?_, ?_⟩
    · have hij : i.castSucc < j := by
        rw [← hi]
        exact Fin.castSucc_lt_succ
      exact lt_of_not_ge (Fin.find_min hex hij)
    · rw [hi]
      exact hj
  exact {
    Cell := Fin N
    left := fun k => c k.castSucc
    right := fun k => c k.succ
    positive := fun k => hc Fin.castSucc_lt_succ
    disjoint := hdisjoint
    cover := hcover }

end PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition

namespace PParabolic.FunctionSpaces.TimeIntervalPartition

/-- Distinct Ioc cells are disjoint (manuscript, `lem:e5-superposition`). -/
theorem pairwise_disjoint_partitionCell {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T) :
    Pairwise fun k l : Fin P.count => Disjoint (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P l) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro t htk htl
  change t.val ∈ Ioc (P.point k.castSucc) (P.point k.succ) at htk
  change t.val ∈ Ioc (P.point l.castSucc) (P.point l.succ) at htl
  rcases lt_or_gt_of_ne hkl with hkl' | hlk'
  · have hp : k.succ ≤ l.castSucc := Fin.succ_le_castSucc_iff.mpr hkl'
    have hp' := P.strictMono_point.monotone hp
    exact (not_lt_of_ge (htk.2.trans hp')) htl.1
  · have hp : l.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hlk'
    have hp' := P.strictMono_point.monotone hp
    exact (not_lt_of_ge (htl.2.trans hp')) htk.1

/-- Changing a positive Ioc cell to its open Ioo version does not change the
restricted time measure (manuscript, `lem:e5-superposition`). -/
theorem restrict_partitionCell_eq_restrict_preimage_Ioo {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (k : Fin P.count) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) =
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict
        {t | t.val ∈ Ioo (P.point k.castSucc) (P.point k.succ)} := by
  apply Measure.restrict_congr_set
  have hnot : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      t.val ≠ P.point k.succ := by
    rw [ae_iff]
    simpa only [not_not] using
      (PParabolic.FunctionSpaces.Evolution.timeMeasure_preimage_singleton (b := b) (T := T) (a := P.point k.succ))
  filter_upwards [hnot] with t ht
  change (t.val ∈ Ioc (P.point k.castSucc) (P.point k.succ)) =
    (t.val ∈ Ioo (P.point k.castSucc) (P.point k.succ))
  apply propext
  simp only [mem_Ioc, mem_Ioo]
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨ha, lt_of_le_of_ne hc ht⟩
  · rintro ⟨ha, hc⟩
    exact ⟨ha, hc.le⟩

end PParabolic.FunctionSpaces.TimeIntervalPartition

end
