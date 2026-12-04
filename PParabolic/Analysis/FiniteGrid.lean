/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring



/-! Literal open grid cells and finite partitions of a fixed enclosing integral box.
This supplies geometry for finite-cell arguments; it asserts no compact embedding.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener
namespace FiniteGrid

/-- The open coordinate cube of literal side `h`, including all real `h`. -/
def _root_.PParabolic.Analysis.Internal.FiniteGrid.gridCell {n : ℕ} (corner : PParabolic.Space n) (h : ℝ) : Set (PParabolic.Space n) :=
  Set.univ.pi (fun i => Set.Ioo (corner i) (corner i + h))

@[simp] theorem _root_.PParabolic.Analysis.Internal.FiniteGrid.mem_gridCell {n : ℕ} (corner : PParabolic.Space n) (h : ℝ) (x : PParabolic.Space n) :
    x ∈ PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h ↔ ∀ i, corner i < x i ∧ x i < corner i + h := by
  simp only [PParabolic.Analysis.Internal.FiniteGrid.gridCell, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const]

/-- Every literal cell is open, without a side-positivity restriction. -/
private theorem isOpen_gridCell {n : ℕ} (corner : PParabolic.Space n) (h : ℝ) :
    IsOpen (PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

/-- Every literal cell is Lebesgue measurable. -/
private theorem measurableSet_gridCell {n : ℕ} (corner : PParabolic.Space n) (h : ℝ) :
    MeasurableSet (PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h) :=
  (isOpen_gridCell corner h).measurableSet

/-- The full cell mass uses the side length itself. The formula also covers `n = 0`. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteGrid.volume_gridCell {n : ℕ} (corner : PParabolic.Space n) {h : ℝ} (hh : 0 ≤ h) :
    volume (PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h) = ENNReal.ofReal (h ^ n) := by
  rw [PParabolic.Analysis.Internal.FiniteGrid.gridCell, Real.volume_pi_Ioo]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow hh]

/-- A positive-side cell has positive full ambient volume. -/
private theorem volume_gridCell_pos {n : ℕ} (corner : PParabolic.Space n) {h : ℝ} (hh : 0 < h) :
    0 < volume (PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h) := by
  rw [PParabolic.Analysis.Internal.FiniteGrid.volume_gridCell corner hh.le]
  exact ENNReal.ofReal_pos.mpr (pow_pos hh n)

/-- Every nonnegative-side cell has finite full ambient volume. -/
private theorem volume_gridCell_lt_top {n : ℕ} (corner : PParabolic.Space n) {h : ℝ} (hh : 0 ≤ h) :
    volume (PParabolic.Analysis.Internal.FiniteGrid.gridCell corner h) < ⊤ := by
  rw [PParabolic.Analysis.Internal.FiniteGrid.volume_gridCell corner hh]
  exact ENNReal.ofReal_lt_top

/-- The fixed half-open unit partition gives a finite family of open
equal-side axis cells covering any integral-vertex box up to a null set. -/
private theorem exists_finite_grid_cover_box {n N : ℕ} [NeZero n] [NeZero N]
    (B : BoxIntegral.Box (Fin n))
    (hB : BoxIntegral.hasIntegralVertices B) :
    ∃ (ι : Type) (_ : Fintype ι) (corner : ι → PParabolic.Space n),
      Set.Pairwise (↑(Finset.univ : Finset ι))
        (fun i j => Disjoint (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ)))
          (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner j) (1 / (N : ℝ)))) ∧
      (∀ i, PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ)) ⊆ B.Ioo) ∧
      BoxIntegral.Box.Ioo B =ᵐ[volume]
        (⋃ i, PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ))) := by
  classical
  let indices := BoxIntegral.unitPartition.admissibleIndex N B
  let ι := {ν // ν ∈ indices}
  have : Fintype ι := Fintype.ofFinite ι
  let corner : ι → PParabolic.Space n := fun ν =>
    (BoxIntegral.unitPartition.box N ν.1).lower
  let cell (ν : ι) : Set (PParabolic.Space n) :=
    PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner ν) (1 / (N : ℝ))
  let boxCell (ν : ι) : Set (PParabolic.Space n) :=
    (BoxIntegral.unitPartition.box N ν.1 : Set (PParabolic.Space n))
  have hcellEq (ν : ι) :
      cell ν = BoxIntegral.Box.Ioo (BoxIntegral.unitPartition.box N ν.1) := by
    have hIoo :
        (BoxIntegral.Box.Ioo (BoxIntegral.unitPartition.box N ν.1) :
          Set (PParabolic.Space n)) =
          Set.univ.pi (fun i : Fin n => Set.Ioo
            ((BoxIntegral.unitPartition.box N ν.1).lower i)
            ((BoxIntegral.unitPartition.box N ν.1).upper i)) := rfl
    rw [hIoo]
    ext x
    simp only [cell, PParabolic.Analysis.Internal.FiniteGrid.gridCell, corner,
      BoxIntegral.unitPartition.box, add_div]
  have hcellSubset (ν : ι) : cell ν ⊆ boxCell ν := by
    rw [hcellEq]
    exact BoxIntegral.Box.Ioo_subset_coe _
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset ι))
      (fun i j => Disjoint (cell i) (cell j)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hval : i.1 ≠ j.1 := by
      intro heq
      exact hij (Subtype.ext heq)
    have hboxdisj : Disjoint (boxCell i) (boxCell j) :=
      BoxIntegral.unitPartition.disjoint.mp hval
    exact Set.disjoint_left.mp hboxdisj (hcellSubset i hxi) (hcellSubset j hxj)
  have hcellAE (ν : ι) : boxCell ν =ᵐ[volume] cell ν := by
    filter_upwards [BoxIntegral.Box.coe_ae_eq_Icc
        (BoxIntegral.unitPartition.box N ν.1),
      BoxIntegral.Box.Ioo_ae_eq_Icc (BoxIntegral.unitPartition.box N ν.1)]
      with x hbox hIoo
    have hboxIcc : x ∈ boxCell ν ↔
        x ∈ BoxIntegral.Box.Icc (BoxIntegral.unitPartition.box N ν.1) :=
      Iff.of_eq hbox
    have hIooIcc : x ∈ BoxIntegral.Box.Ioo (BoxIntegral.unitPartition.box N ν.1) ↔
        x ∈ BoxIntegral.Box.Icc (BoxIntegral.unitPartition.box N ν.1) :=
      Iff.of_eq hIoo
    have hIooCell : x ∈ BoxIntegral.Box.Ioo
          (BoxIntegral.unitPartition.box N ν.1) ↔ x ∈ cell ν := by
      rw [← hcellEq ν]
    exact propext (hboxIcc.trans (hIooIcc.symm.trans hIooCell))
  have hcellAEall : ∀ᵐ x ∂volume, ∀ ν : ι,
      (x ∈ boxCell ν ↔ x ∈ cell ν) := by
    rw [MeasureTheory.ae_all_iff]
    intro ν
    filter_upwards [hcellAE ν] with x hx
    exact Iff.of_eq hx
  let P := BoxIntegral.unitPartition.prepartition N B
  have hboxUnion : (⋃ ν : ι, boxCell ν) = P.toPrepartition.iUnion := by
    ext x
    simp only [P, indices, boxCell, Set.mem_iUnion,
      BoxIntegral.Prepartition.iUnion_def, Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hxν⟩
      exact ⟨BoxIntegral.unitPartition.box N ν.1,
        (BoxIntegral.unitPartition.mem_prepartition_iff).2 ⟨ν.1, ν.2, rfl⟩,
        hxν⟩
    · rintro ⟨J, hJ, hxJ⟩
      obtain ⟨ν, hν, hEq⟩ :=
        (BoxIntegral.unitPartition.mem_prepartition_iff).1 hJ
      exact ⟨⟨ν, hν⟩, hEq ▸ hxJ⟩
  have hpartition : P.toPrepartition.iUnion = (B : Set (Fin n → ℝ)) := by
    apply Set.Subset.antisymm
    · exact P.toPrepartition.iUnion_subset
    · intro x hx
      obtain ⟨J, hJ, hxJ⟩ :=
        (BoxIntegral.unitPartition.prepartition_isPartition N hB) x hx
      exact Set.mem_iUnion.mpr ⟨J, Set.mem_iUnion.mpr ⟨hJ, hxJ⟩⟩
  have hboxAE :
      (BoxIntegral.Box.Ioo B : Set (Fin n → ℝ)) =ᵐ[volume]
        (B : Set (Fin n → ℝ)) := by
    exact (BoxIntegral.Box.Ioo_ae_eq_Icc B).trans
      (BoxIntegral.Box.coe_ae_eq_Icc B).symm
  have hunionAE : (⋃ ν : ι, boxCell ν) =ᵐ[volume] ⋃ ν : ι, cell ν := by
    filter_upwards [hcellAEall] with x hx
    apply propext
    change (x ∈ (⋃ ν : ι, boxCell ν)) ↔ (x ∈ (⋃ ν : ι, cell ν))
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hν⟩
      exact ⟨ν, (hx ν).1 hν⟩
    · rintro ⟨ν, hν⟩
      exact ⟨ν, (hx ν).2 hν⟩
  refine ⟨ι, inferInstance, corner, hdisj, ?_, ?_⟩
  · intro ν
    rw [show PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner ν) (1 / (N : ℝ)) =
      (BoxIntegral.unitPartition.box N ν.1).Ioo from hcellEq ν]
    exact BoxIntegral.Box.Ioo.monotone (BoxIntegral.unitPartition.mem_admissibleIndex_iff.mp ν.2)
  · have houter : BoxIntegral.Box.Ioo B =ᵐ[volume]
        P.toPrepartition.iUnion := by
      simpa only [hpartition] using hboxAE
    rw [← hboxUnion] at houter
    exact houter.trans hunionAE

/-- A bounded spatial source is enclosed by a symmetric integer-vertex box,
whose open interior is an actual axis cube. -/
private theorem exists_integer_box_enclosing_closure
    {n : ℕ} [NeZero n] {U : Set (PParabolic.Space n)}
    (hUb : Bornology.IsBounded U) :
    ∃ m : ℕ, 0 < m ∧ ∃ B : BoxIntegral.Box (Fin n),
      BoxIntegral.hasIntegralVertices B ∧
      closure U ⊆ BoxIntegral.Box.Ioo B ∧
      BoxIntegral.Box.Ioo B =
        PParabolic.Analysis.Internal.FiniteGrid.gridCell (fun _ => -(m : ℝ)) (2 * (m : ℝ)) := by
  classical
  obtain ⟨R, _hR, hUball⟩ := hUb.closure.subset_ball_lt 0 (0 : PParabolic.Space n)
  let m : ℕ := ⌈R⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hRm : R ≤ (m : ℝ) := by
    dsimp [m]
    exact le_trans (Nat.le_ceil R) (by exact_mod_cast Nat.le_succ (⌈R⌉₊))
  have hUball' : closure U ⊆ Metric.ball (0 : PParabolic.Space n) (m : ℝ) :=
    hUball.trans (Metric.ball_subset_ball hRm)
  let B : BoxIntegral.Box (Fin n) :=
    ⟨fun _ => -(m : ℝ), fun _ => (m : ℝ), fun _ => by
      have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      linarith⟩
  have hvertices : BoxIntegral.hasIntegralVertices B := by
    refine ⟨fun _ => -(m : ℤ), fun _ => (m : ℤ), ?_, ?_⟩
    · intro i
      simp only [B, Int.cast_neg, Int.cast_natCast]
    · intro i
      rfl
  have hclosure : closure U ⊆ BoxIntegral.Box.Ioo B := by
    intro x hx
    have hxnorm : ‖x‖ < (m : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hUball' hx
    have hBopen : (BoxIntegral.Box.Ioo B : Set (Fin n → ℝ)) =
        Set.univ.pi (fun i : Fin n => Set.Ioo (-(m : ℝ)) (m : ℝ)) := rfl
    rw [hBopen]
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const]
    intro i
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    constructor
    · have hlow : -‖x‖ ≤ x i :=
        (neg_le_neg hcoord).trans (neg_abs_le (x i))
      exact lt_of_lt_of_le (neg_lt_neg hxnorm) hlow
    · exact lt_of_le_of_lt ((le_abs_self (x i)).trans hcoord) hxnorm
  have hboxAxis : BoxIntegral.Box.Ioo B =
      PParabolic.Analysis.Internal.FiniteGrid.gridCell (fun _ => -(m : ℝ)) (2 * (m : ℝ)) := by
    ext x
    change (∀ i ∈ (Set.univ : Set (Fin n)), -(m : ℝ) < x i ∧ x i < (m : ℝ)) ↔
      (∀ i ∈ (Set.univ : Set (Fin n)),
        -(m : ℝ) < x i ∧ x i < -(m : ℝ) + 2 * (m : ℝ))
    simp only [two_mul, neg_add_cancel_left]
  exact ⟨m, hm, B, hvertices, hclosure, hboxAxis⟩

/-- One enclosing box is chosen from boundedness before the positive mesh size.
All cell properties concern full cells, not their intersections with the source. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteGrid.exists_enclosing_box_all_meshes {n : ℕ} [NeZero n] {D : Set (PParabolic.Space n)}
    (hD : Bornology.IsBounded D) :
    ∃ B : BoxIntegral.Box (Fin n),
      BoxIntegral.hasIntegralVertices B ∧ closure D ⊆ B.Ioo ∧
      ∀ (N : ℕ), 0 < N →
        ∃ (ι : Type) (_ : Fintype ι) (corner : ι → PParabolic.Space n),
          (∀ i, IsOpen (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ))) ∧
            MeasurableSet (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ)))) ∧
          Set.Pairwise Set.univ (fun i j =>
            Disjoint (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ)))
              (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner j) (1 / (N : ℝ)))) ∧
          (∀ i, PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ)) ⊆ B.Ioo) ∧
          B.Ioo =ᵐ[volume] (⋃ i, PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ))) ∧
          (∀ i, volume (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ))) =
              ENNReal.ofReal ((1 / (N : ℝ)) ^ n) ∧
            0 < volume (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ))) ∧
            volume (PParabolic.Analysis.Internal.FiniteGrid.gridCell (corner i) (1 / (N : ℝ))) < ⊤) := by
  obtain ⟨_m, _hm, B, hB, hclosure, _haxis⟩ :=
    Wiener.FiniteGrid.exists_integer_box_enclosing_closure hD
  refine ⟨B, hB, hclosure, ?_⟩
  intro N hN
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨ι, hι, corner, hdisj, hsubset, hcover⟩ := Wiener.FiniteGrid.exists_finite_grid_cover_box (N := N) B hB
  have hh : 0 < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  refine ⟨ι, hι, corner, ?_, ?_, hsubset, hcover, ?_⟩
  · exact fun i => ⟨Wiener.FiniteGrid.isOpen_gridCell (corner i) _, Wiener.FiniteGrid.measurableSet_gridCell (corner i) _⟩
  · simpa only [Finset.coe_univ] using hdisj
  · exact fun i => ⟨PParabolic.Analysis.Internal.FiniteGrid.volume_gridCell (corner i) hh.le,
      Wiener.FiniteGrid.volume_gridCell_pos (corner i) hh, Wiener.FiniteGrid.volume_gridCell_lt_top (corner i) hh.le⟩

end FiniteGrid
end Wiener

namespace PParabolic.Analysis.Internal.FiniteGrid
open Set
open scoped Topology
/-- A point away from every interior grid cut lies in one open cell of the
uniform partition of the enclosing interval. -/
theorem exists_mem_uniform_subinterval_of_not_cut {N : ℕ} (hN : 0 < N)
    {a b x : ℝ} (hab : a < b) (hx : a < x ∧ x < b)
    (hcut : ∀ q : Fin N, 0 < q.val →
      x ≠ a + (b - a) * (q.val : ℝ) / (N : ℝ)) :
    ∃ m : Fin N,
      a + (b - a) * (m.val : ℝ) / (N : ℝ) < x ∧
        x < a + (b - a) * ((m.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
  let w := b - a
  let NReal : ℝ := N
  let step := w / NReal
  let t := (x - a) / step
  have hw : 0 < w := sub_pos.mpr hab
  have hNReal : 0 < NReal := by
    dsimp [NReal]
    exact_mod_cast hN
  have hstep : 0 < step := div_pos hw hNReal
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg (by linarith [hx.1]) hstep.le
  have htN : t < NReal := by
    have hxw : (x - a) / w < 1 := (div_lt_one hw).2 (by linarith [hx.2])
    calc
      t = ((x - a) / w) * NReal := by
        dsimp [t, step]
        field_simp [ne_of_gt hw, ne_of_gt hNReal]
      _ < 1 * NReal := mul_lt_mul_of_pos_right hxw hNReal
      _ = NReal := by ring
  let mNat := ⌊t⌋₊
  have hmle : (mNat : ℝ) ≤ t := Nat.floor_le ht0
  have htm : t < (mNat : ℝ) + 1 := Nat.lt_floor_add_one t
  have hmLt : mNat < N := by
    have hreal : (mNat : ℝ) < (N : ℝ) := by
      simpa [NReal] using lt_of_le_of_lt hmle htN
    exact_mod_cast hreal
  let m : Fin N := ⟨mNat, hmLt⟩
  have htScale : t * step = x - a := by
    dsimp [t]
    field_simp [ne_of_gt hstep]
  have hlow : a + w * (m.val : ℝ) / NReal ≤ x := by
    have hmul := mul_le_mul_of_nonneg_right hmle hstep.le
    have hmul' : (m.val : ℝ) * step ≤ t * step := by
      simpa [m] using hmul
    have hform : w * (m.val : ℝ) / NReal = (m.val : ℝ) * step := by
      dsimp [step, NReal]
      ring
    rw [hform]
    linarith [htScale]
  have hlowStrict : a + w * (m.val : ℝ) / NReal < x := by
    by_contra hnot
    have heq : a + w * (m.val : ℝ) / NReal = x := le_antisymm hlow (le_of_not_gt hnot)
    by_cases hm0 : m.val = 0
    · simp [hm0] at heq
      rw [heq] at hx
      exact (lt_irrefl x) hx.1
    · have hmpos : 0 < m.val := Nat.pos_of_ne_zero hm0
      exact (hcut m hmpos) (by simpa [m] using heq.symm)
  have hupper : x < a + w * ((m.val + 1 : ℕ) : ℝ) / NReal := by
    have hmul := mul_lt_mul_of_pos_right htm hstep
    have hform : ((m.val : ℝ) + 1) * step =
        w * ((m.val + 1 : ℕ) : ℝ) / NReal := by
      dsimp [step, NReal]
      push_cast
      ring
    have htEq : x = a + t * step := by linarith [htScale]
    calc
      x = a + t * step := htEq
      _ < a + ((m.val : ℝ) + 1) * step := by linarith
      _ = a + w * ((m.val + 1 : ℕ) : ℝ) / NReal := by rw [hform]
  refine ⟨m, ?_, ?_⟩
  · simpa [NReal, w] using hlowStrict
  · simpa [NReal, w] using hupper
end PParabolic.Analysis.Internal.FiniteGrid
