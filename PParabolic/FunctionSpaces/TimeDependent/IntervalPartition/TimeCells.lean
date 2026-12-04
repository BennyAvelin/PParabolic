/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Equation.API.FrozenPartitionAverage

/-! Geometry and measure of the cells in a finite time partition. -/

@[expose] public section
noncomputable section
section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators
namespace PParabolic.FunctionSpaces.TimeIntervalPartition
/-- (manuscript, `lem:e5-superposition`): the positive Ioc cell indexed by a
consecutive pair of endpoints in the finite partition. -/
def cell {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (k : Fin P.count) : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
  {t | t.val ∈ Ioc (P.point k.castSucc) (P.point k.succ)}

end PParabolic.FunctionSpaces.TimeIntervalPartition
end

section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators
namespace PParabolic.FunctionSpaces.TimeIntervalPartition
/-- (manuscript, `lem:e5-superposition`): the strict endpoint data imply a
nonempty source interval. -/
theorem left_lt_right {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T) : b < T := by
  have hidx : (0 : Fin (P.count + 1)) < Fin.last P.count := by
    apply Fin.lt_def.mpr
    simpa using P.count_pos
  have h := P.strictMono_point hidx
  simpa only [P.first, P.last] using h

end PParabolic.FunctionSpaces.TimeIntervalPartition
end

section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators
namespace PParabolic.FunctionSpaces.TimeIntervalPartition
/-- (manuscript, `lem:e5-superposition`): every interior time belongs to
exactly one positive Ioc cell of the finite partition. -/
theorem existsUnique_mem_cell {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ∃! k : Fin P.count, t.val ∈ Ioc (P.point k.castSucc) (P.point k.succ) := by
  classical
  have hbt := left_lt_right P
  have hex : ∃ j : Fin (P.count + 1), t.val ≤ P.point j :=
    ⟨Fin.last P.count, by rw [P.last]; exact t.property.2.le⟩
  let j : Fin (P.count + 1) := Fin.find (fun j => t.val ≤ P.point j) hex
  have hj : t.val ≤ P.point j := Fin.find_spec hex
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, P.first] at hj
    exact (not_le_of_gt t.property.1) hj
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hj0
  have hkj : k.castSucc < j := by
    rw [← hk]
    exact Fin.castSucc_lt_succ
  have htk : t.val ∈ Ioc (P.point k.castSucc) (P.point k.succ) := by
    rw [hk]
    exact ⟨lt_of_not_ge (Fin.find_min hex hkj), hj⟩
  refine ⟨k, htk, ?_⟩
  intro l htl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · have hp : l.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hkl
    have hp' := P.strictMono_point.monotone hp
    exact (not_lt_of_ge (htl.2.trans hp')) htk.1
  · have hp : k.succ ≤ l.castSucc := Fin.succ_le_castSucc_iff.mpr hlk
    have hp' := P.strictMono_point.monotone hp
    exact (not_lt_of_ge (htk.2.trans hp')) htl.1

end PParabolic.FunctionSpaces.TimeIntervalPartition
end

section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators
namespace PParabolic.FunctionSpaces.TimeIntervalPartition
/-- (manuscript, `lem:e5-superposition`): each cell is measurable and has
positive mass equal to its endpoint difference. -/
theorem measure_cell_eq {b T : ℝ}
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (k : Fin P.count) :
    MeasurableSet (cell P k) ∧
      0 < P.point k.succ - P.point k.castSucc ∧
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T (cell P k) =
        ENNReal.ofReal (P.point k.succ - P.point k.castSucc) ∧
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real (cell P k) =
        P.point k.succ - P.point k.castSucc := by
  let a := P.point k.castSucc
  let c := P.point k.succ
  have hac : a < c := P.strictMono_point Fin.castSucc_lt_succ
  have hab : b ≤ a := by
    have hi := P.strictMono_point.monotone (Fin.zero_le k.castSucc)
    simpa only [P.first] using hi
  have hct : c ≤ T := by
    have hi := P.strictMono_point.monotone (Fin.le_last k.succ)
    simpa only [P.last] using hi
  have hmeas : MeasurableSet (cell P k) :=
    measurableSet_Ioc.preimage measurable_subtype_coe
  have hmass :
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T (cell P k) =
        ENNReal.ofReal (c - a) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T _ hmeas]
    apply le_antisymm
    · calc
        _ ≤ volume (Ioc a c) := measure_mono (by
          rintro x ⟨t, ht, rfl⟩
          exact ht)
        _ = ENNReal.ofReal (c - a) := by
          rw [Real.volume_Ioc]
    · calc
        _ = volume (Ioc a c) := Real.volume_Ioc.symm
        _ = volume (Ioo a c) := by rw [Real.volume_Ioc, Real.volume_Ioo]
        _ ≤ volume (Subtype.val '' cell P k) := measure_mono (by
          intro x hx
          refine ⟨⟨x, lt_of_le_of_lt hab hx.1, lt_of_lt_of_le hx.2 hct⟩, ?_, rfl⟩
          exact ⟨hx.1, hx.2.le⟩)
  refine ⟨hmeas, sub_pos.mpr hac, hmass, ?_⟩
  rw [Measure.real, hmass, ENNReal.toReal_ofReal (sub_nonneg.mpr hac.le)]

end PParabolic.FunctionSpaces.TimeIntervalPartition
end
end
