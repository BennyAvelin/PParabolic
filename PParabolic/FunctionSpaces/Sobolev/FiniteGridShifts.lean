/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.FiniteGrid
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
namespace Wiener
end Wiener
namespace Wiener.FiniteGrid
end Wiener.FiniteGrid


/-! A common shift box for equal-side cells, with its exact dimensional factor. -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace Wiener.FiniteGrid

/-- All coordinate shifts whose absolute coordinates are at most the cell side. -/
def _root_.PParabolic.FunctionSpaces.FiniteGrid.shiftBox (n : ℕ) (h : ℝ) : Set (PParabolic.Space n) :=
  Set.univ.pi (fun _ => Set.Icc (-h) h)

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteGrid.mem_shiftBox {n : ℕ} (h : ℝ) (z : PParabolic.Space n) :
    z ∈ PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h ↔ ∀ i, -h ≤ z i ∧ z i ≤ h := by
  simp only [PParabolic.FunctionSpaces.FiniteGrid.shiftBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]

theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteGrid.measurableSet_shiftBox (n : ℕ) (h : ℝ) : MeasurableSet (PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h) :=
  (isClosed_set_pi (fun _ _ => isClosed_Icc)).measurableSet

/-- The common shift box has side twice the cell side, including dimension zero. -/
private theorem volume_shiftBox (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    volume (PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h) = ENNReal.ofReal ((2 * h) ^ n) := by
  rw [PParabolic.FunctionSpaces.FiniteGrid.shiftBox, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hh) n).symm

theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteGrid.volume_shiftBox_lt_top (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    volume (PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h) < ⊤ := by
  rw [Wiener.FiniteGrid.volume_shiftBox n hh]
  exact ENNReal.ofReal_lt_top

/-- Every within-cell difference belongs to the same shift box. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteGrid.sub_mem_shiftBox {n : ℕ} (corner : PParabolic.Space n) {h : ℝ} {x y : PParabolic.Space n}
    (hx : x ∈ PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h) (hy : y ∈ PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h) :
    y - x ∈ PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h := by
  rw [PParabolic.Analysis.Internal.FiniteGrid.mem_gridCell] at hx hy
  rw [PParabolic.FunctionSpaces.Internal.FiniteGrid.mem_shiftBox]
  intro i
  have hxi := hx i
  have hyi := hy i
  change -h ≤ y i - x i ∧ y i - x i ≤ h
  constructor <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2]

/-- Euclidean shift length is bounded using the actual coordinate sum. -/
theorem _root_.PParabolic.FunctionSpaces.FiniteGrid.spatialLength_le_of_mem_shiftBox {n : ℕ} {h : ℝ} {z : PParabolic.Space n}
    (hz : z ∈ PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h) : PParabolic.spatialLength z ≤ (n : ℝ) * h := by
  rw [PParabolic.FunctionSpaces.Internal.FiniteGrid.mem_shiftBox] at hz
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  calc
    ‖PParabolic.HilbertVec.ofVec z‖ ≤ ∑ i, ‖z i‖ := PParabolic.FunctionSpaces.Internal.hilbertVec_norm_le_sum _
    _ ≤ ∑ _i : Fin n, h := Finset.sum_le_sum (fun i _ => by
      simpa only [Real.norm_eq_abs] using abs_le.mpr (hz i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]

/-- Normalizing by cell mass leaves exactly the dimensional factor 2^n. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteGrid.normalized_shiftBox_volume (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (h ^ n)⁻¹ * (volume (PParabolic.FunctionSpaces.FiniteGrid.shiftBox n h)).toReal = (2 : ℝ) ^ n := by
  rw [Wiener.FiniteGrid.volume_shiftBox n hh.le, ENNReal.toReal_ofReal (pow_nonneg
    (mul_nonneg (by norm_num) hh.le) _), mul_pow]
  field_simp [ne_of_gt (pow_pos hh n)]

end Wiener.FiniteGrid
