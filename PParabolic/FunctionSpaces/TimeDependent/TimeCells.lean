/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.UniformPartition
import Mathlib.Algebra.Order.Floor.Semiring
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PParabolic.FunctionSpaces.TimeDependent.TimeSliceMeasure
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The literal ceiling index on the source interval `(b,T)`. Fibers are the
left-open, right-closed uniform cells used by the evolution scheme. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Wiener.Evolution

/-- The literal ceiling minus one lies in the uniform cell index range.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_bound {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) - 1 < K := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hcpos : 0 < Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) :=
    Nat.ceil_pos.mpr (div_pos (sub_pos.mpr t.property.1) hh)
  have hcle : Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) ≤ K := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hh).mpr
    rw [mul_comm (K : ℝ), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count hK]
    exact sub_le_sub_right t.property.2.le b
  omega

/-- Source cell index, with an internal grid point assigned to the preceding cell.
The value is literally `Nat.ceil ((t.val-b)/h) - 1`, with `h=(T-b)/K`.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) : Fin K :=
  ⟨Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) - 1,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_bound hbt hK t⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_val {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).val =
      Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) - 1 := rfl

/-- Exact source cell characterization for every interior time.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (k : Fin K) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = k ↔
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hcpos : 0 < Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) :=
    Nat.ceil_pos.mpr (div_pos (sub_pos.mpr t.property.1) hh)
  rw [Fin.ext_iff, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_val]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  constructor
  · intro heq
    have hc : Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) = k.val + 1 := by omega
    have hlo : (k.val : ℝ) < (t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K :=
      Nat.lt_ceil.mp (by omega)
    have hhi : (t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K ≤ ((k.val + 1 : ℕ) : ℝ) :=
      Nat.ceil_le.mp hc.le
    have hlo' := (lt_div_iff₀ hh).mp hlo
    have hhi' := (div_le_iff₀ hh).mp hhi
    push_cast at hhi'
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : k.val < Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) := by
      apply Nat.lt_ceil.mpr
      apply (lt_div_iff₀ hh).mpr
      linarith only [hlo]
    have hhi' : Nat.ceil ((t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) ≤ k.val + 1 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ hh).mpr
      push_cast
      linarith only [hhi]
    omega

/-- The selected cell contains the time, including at internal grid points.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t _).mp rfl

/-- Every source time belongs to exactly one left-open, right-closed cell.
-/
private theorem existsUnique_uniformTime_cell {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ∃! k : Fin K, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
  refine ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t, ?_⟩
  intro k hk
  exact ((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr hk).symm

/-- Literal equality of an index fiber with the original source time slice.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k : Fin K) :
    {t : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = k} =
      PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
  ext t
  exact PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k

/-- The same fiber identity in preimage form.
-/
private theorem uniformCellIndex_preimage_singleton {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k : Fin K) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK ⁻¹' {k} =
      PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber hbt hK k

/-- Every cell fiber is measurable on the original open time interval.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k : Fin K) :
    MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = k} := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber]
  exact PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _

/-- The finite cell index is measurable for the discrete measurable space on `Fin K`.
-/
private theorem measurable_uniformCellIndex {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) : Measurable (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK) :=
  measurable_to_countable' (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK)

/-- All uniform cells, including the first and last, have their exact source mass.
-/
private theorem timeMeasure_uniformCellIndex_fiber {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k : Fin K) :
    PParabolic.FunctionSpaces.Evolution.timeMeasure b T {t : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = k} =
      ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]

/-- The real mass is exactly `(T-b)/K`, with no mesh restriction.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_real_uniformCellIndex_fiber {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k : Fin K) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {t : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = k} =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
  rw [Measure.real, Wiener.Evolution.timeMeasure_uniformCellIndex_fiber,
    ENNReal.toReal_ofReal (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le]

/-- Restricting to an index fiber gives exactly the existing source cell measure.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_restrict_uniformCellIndex_fiber {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (k : Fin K) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict {t : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = k} =
      PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber]
  rfl

/-- The uniform cells cover the whole original carrier, not merely almost every time.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.iUnion_uniformTime_cell {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) :
    (⋃ k : Fin K, PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) = univ := by
  apply Set.eq_univ_of_forall
  intro t
  exact mem_iUnion.mpr ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t⟩

/-- Distinct cells are disjoint even at internal grid nodes.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.pairwiseDisjoint_uniformTime_cell {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) :
    Pairwise (fun j k : Fin K => Disjoint
      (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j.succ))
      (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ))) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro t htj htk
  exact hjk (((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t j).mpr htj).symm.trans
    ((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr htk))

/-- A partition point in the open time interval is assigned to its preceding cell.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_of_eq_uniformTime_succ {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (k : Fin K)
    (ht : t.val = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = k := by
  apply (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr
  rw [ht]
  exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k, le_rfl⟩

/-- At the literal internal grid point `b+j*h`, the zero-based index is `j-1`.
Membership in `Time b T` already excludes both outer endpoints.
-/
private theorem uniformCellIndex_val_of_eq_grid {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (j : ℕ)
    (ht : t.val = b + j * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).val = j - 1 := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_val, ht, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne', Nat.ceil_natCast]

/-- The first cell has no initial endpoint in the original time carrier.
-/
private theorem uniformCellIndex_first_fiber {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) :
    {t : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = ⟨0, hK⟩} =
      {t | t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (⟨0, hK⟩ : Fin K).succ).val} := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber]
  ext t
  change (_ < t.val ∧ t.val ≤ _) ↔ _
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Nat.cast_zero, zero_mul, add_zero]
  exact and_iff_right t.property.1

/-- The last cell retains length `h` although `T` is absent from the carrier.
-/
private theorem uniformCellIndex_last_fiber {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) :
    {t : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t = ⟨K - 1, by omega⟩} =
      {t | (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (⟨K - 1, by omega⟩ : Fin K).castSucc).val < t.val} := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber]
  have hlast : (⟨K - 1, by omega⟩ : Fin K).succ = Fin.last K := by
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_last]
    omega
  rw [hlast, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_last]
  ext t
  change (_ ∧ t.val ≤ T) ↔ _
  exact and_iff_left t.property.2.le

/-- The one-cell partition assigns every interior time to its only cell.
-/
@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_one {b T : ℝ} (hbt : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (by decide : 0 < 1) t = 0 :=
  Fin.eq_zero _

end Wiener.Evolution
end
