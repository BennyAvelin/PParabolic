/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Analysis.Geometry.DyadicCellIndices
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.BoxOperator
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.Classes

import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.Equation.Weak.RawCoherentAdapters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic cell geometry and finite pasting for locally bounded superparabolic functions.-/

@[expose] public section
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

/-- The lower corner of
one level `k` dyadic cell in the selected working cube.-/
def dyadicCellLo {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) : PParabolic.Space n :=
  fun j => B.outerLo j + (B.outerHi j - B.outerLo j) * (i j).val /
    ((2 ^ k : ℕ) : ℝ)

/-- The upper corner of
one level `k` dyadic cell in the selected working cube.-/
def dyadicCellHi {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) : PParabolic.Space n :=
  fun j => B.outerLo j + (B.outerHi j - B.outerLo j) * ((i j).val + 1) /
    ((2 ^ k : ℕ) : ℝ)

/-- The open spatial
box of one dyadic cell.-/
def dyadicCellDomain {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) : Set (PParabolic.Space n) :=
  PParabolic.Analysis.Comparison.spatialBox
    (dyadicCellLo B k i) (dyadicCellHi B k i)

/-- The open space-time
cylinder of one dyadic cell.-/
def dyadicCellOpen {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Analysis.Comparison.comparisonBox
    (dyadicCellLo B k i) (dyadicCellHi B k i)
    B.bottomTime B.topTime

/-- The closed cylinder
of one dyadic cell, including its top time.-/
def dyadicCellClosed {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Dirichlet.Comparison.closedComparisonBox
    (dyadicCellLo B k i) (dyadicCellHi B k i)
    B.bottomTime B.topTime

/-- The bottom-and-lateral
parabolic face of one dyadic cell, including lateral points at the top.-/
def dyadicCellFace {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Analysis.Comparison.comparisonBoundary
    (dyadicCellLo B k i) (dyadicCellHi B k i)
    B.bottomTime B.topTime

/-- Every coordinate
interval has the level `k` dyadic fraction of its parent side length.-/
theorem dyadic_cell_width {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) (j : Fin n) :
    dyadicCellHi B k i j - dyadicCellLo B k i j =
      (B.outerHi j - B.outerLo j) / ((2 ^ k : ℕ) : ℝ) := by
  simp only [dyadicCellLo, dyadicCellHi]
  push_cast
  ring

/-- Every dyadic cell
has positive width in each coordinate.-/
theorem dyadic_cell_width_pos {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) (j : Fin n) :
    dyadicCellLo B k i j < dyadicCellHi B k i j := by
  rw [← sub_pos, dyadic_cell_width]
  exact div_pos (sub_pos.mpr (B.outerPositiveWidth j)) (by positivity)

/-- A cell's coordinate
interval lies inside its parent interval, with the cell endpoints ordered.-/
theorem dyadic_cell_corner_bounds {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) (j : Fin n) :
    B.outerLo j ≤ dyadicCellLo B k i j ∧
      dyadicCellLo B k i j < dyadicCellHi B k i j ∧
      dyadicCellHi B k i j ≤ B.outerHi j := by
  have hwidth : 0 < B.outerHi j - B.outerLo j :=
    sub_pos.mpr (B.outerPositiveWidth j)
  have hden : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hvalSucc : (i j).val + 1 ≤ 2 ^ k := by omega
  have hhi : ((i j).val : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hvalSucc
  have hhi' : (((i j).val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden).2 hhi
  refine ⟨?_, dyadic_cell_width_pos B k i j, ?_⟩
  · dsimp [dyadicCellLo]
    have hm : 0 ≤ (B.outerHi j - B.outerLo j) *
        ((i j).val : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg hwidth.le (Nat.cast_nonneg _)) hden.le
    linarith
  · dsimp [dyadicCellHi]
    have hm : (B.outerHi j - B.outerLo j) *
        (((i j).val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ≤
          B.outerHi j - B.outerLo j := by
      calc
        _ = (B.outerHi j - B.outerLo j) *
            ((((i j).val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ)) := by ring
        _ ≤ (B.outerHi j - B.outerLo j) * 1 :=
          mul_le_mul_of_nonneg_left hhi' hwidth.le
        _ = B.outerHi j - B.outerLo j := by ring
    linarith

/-- Every open dyadic
cell lies in the selected working spatial box.-/
theorem dyadic_cell_domain_subset_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    dyadicCellDomain B k i ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi := by
  intro x hx j
  have hb := dyadic_cell_corner_bounds B k i j
  exact ⟨lt_of_le_of_lt hb.1 (hx j).1, lt_of_lt_of_le (hx j).2 hb.2.2⟩

/-- The literal closed
cell is contained in the selected working closed cylinder.-/
theorem dyadic_cell_closed_subset_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    dyadicCellClosed B k i ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := by
  rw [dyadicCellClosed, PParabolic.Dirichlet.Comparison.closedComparisonBox,
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed_eq_closedCylinder]
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  exact ⟨closure_mono (dyadic_cell_domain_subset_outer B k i) hx, ht⟩

/-- The actual bottom
and lateral face is contained in the closed cell.-/
theorem dyadic_cell_face_subset_closed {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    dyadicCellFace B k i ⊆ dyadicCellClosed B k i := by
  unfold dyadicCellFace PParabolic.Analysis.Comparison.comparisonBoundary
  rw [dyadicCellClosed, PParabolic.Dirichlet.Comparison.closedComparisonBox]
  rintro ⟨x, t⟩ (h | h)
  · rcases h with ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    have hts : t = B.bottomTime := by simpa using ht
    subst t
    exact ⟨le_rfl, le_of_lt B.timePositive⟩
  · rcases h with ⟨hx, ht⟩
    exact ⟨frontier_subset_closure hx, ht⟩

/-- The closed cell is
the closure of its open space-time cylinder.-/
theorem dyadic_cell_closure_eq_closed {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    closure (dyadicCellOpen B k i) = dyadicCellClosed B k i := by
  rw [dyadicCellOpen, dyadicCellClosed,
    PParabolic.Dirichlet.Comparison.closedComparisonBox]
  exact PParabolic.Equation.Internal.Comparison.comparisonBox_closure
    (dyadicCellLo B k i) (dyadicCellHi B k i) B.timePositive

/-- All cells at one
level have the same spatial side length.-/
theorem dyadic_cell_width_eq {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) (j j' : Fin n) :
    dyadicCellHi B k i j - dyadicCellLo B k i j =
      dyadicCellHi B k i j' - dyadicCellLo B k i j' := by
  obtain ⟨_, _, hside⟩ := B.outer_isCube
  rw [dyadic_cell_width, dyadic_cell_width, hside j, hside j']

/-- The fixed Dirichlet
replacement on a dyadic cell, with the original function as its boundary data.-/
def dyadicCellReplacement {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p
    (dyadicCellLo B k i) (dyadicCellHi B k i)
    (by intro j; exact dyadic_cell_width_pos B k i j)
    B.bottomTime B.topTime B.timePositive v

/-- The canonical cell
replacement is continuous on the closed cell, is homogeneous inside, matches
`v` on the bottom and lateral faces, lies between the common bounds, and is
below `v` before the working top.-/
theorem dyadic_cell_replacement_spec {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    ContinuousOn (dyadicCellReplacement hn p B k i)
        (dyadicCellClosed B k i) ∧
      PParabolic.IsWeakSolution p (dyadicCellOpen B k i)
        (dyadicCellReplacement hn p B k i) ∧
      (∀ y ∈ dyadicCellFace B k i,
        dyadicCellReplacement hn p B k i y = v y) ∧
      (∀ y ∈ dyadicCellOpen B k i,
        dyadicCellReplacement hn p B k i y ≤ v y) ∧
      (∀ y ∈ dyadicCellClosed B k i,
        B.lowerBound ≤ dyadicCellReplacement hn p B k i y ∧
        dyadicCellReplacement hn p B k i y ≤ B.upperBound) := by
  let q := dyadicCellReplacement hn p B k i
  let lo := dyadicCellLo B k i
  let hi := dyadicCellHi B k i
  let C := dyadicCellClosed B k i
  let O := dyadicCellOpen B k i
  let F := dyadicCellFace B k i
  have hFaceOuter : F ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B :=
    (dyadic_cell_face_subset_closed B k i).trans
      (dyadic_cell_closed_subset_outer B k i)
  have hvOuter : ContinuousOn v (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :=
    hvcont.mono B.outerClosed_subset_U
  have hvFace : ContinuousOn v F := hvOuter.mono hFaceOuter
  have hqSpec := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi
    (by intro j; exact dyadic_cell_width_pos B k i j)
    B.bottomTime B.topTime B.timePositive v
    (by simpa [F, dyadicCellFace] using hvFace)
  have hqCont : ContinuousOn q C := by
    simpa [q, C, dyadicCellClosed,
      dyadicCellReplacement, lo, hi] using hqSpec.1
  have hqWeak : PParabolic.IsWeakSolution p O q := by
    simpa [q, O, dyadicCellOpen,
      PParabolic.Analysis.Comparison.comparisonBox,
      dyadicCellReplacement, lo, hi] using hqSpec.2.1
  have hqFace : ∀ y ∈ F, q y = v y := by
    simpa [q, F, dyadicCellFace,
      dyadicCellReplacement, lo, hi] using hqSpec.2.2.1
  have hlowSpec := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi
    (by intro j; exact dyadic_cell_width_pos B k i j)
    B.bottomTime B.topTime B.timePositive (fun _ => B.lowerBound)
    (continuousOn_const)
  have hupperSpec := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi
    (by intro j; exact dyadic_cell_width_pos B k i j)
    B.bottomTime B.topTime B.timePositive (fun _ => B.upperBound)
    (continuousOn_const)
  have hconstLow := PParabolic.Equation.Internal.Comparison.constant_parabolic
    p O B.lowerBound
  have hconstHigh := PParabolic.Equation.Internal.Comparison.constant_parabolic
    p O B.upperBound
  have hlowEq : ∀ y ∈ C,
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi
        (by intro j; exact dyadic_cell_width_pos B k i j)
        B.bottomTime B.topTime B.timePositive (fun _ => B.lowerBound) y = B.lowerBound := by
    intro y hy
    have h := hlowSpec.2.2.2.1 (fun _ => B.lowerBound) continuousOn_const
      hconstLow.2 (by intro x hx; rfl) y
      (by simpa [C, dyadicCellClosed, lo, hi] using hy)
    simpa [C, dyadicCellClosed] using h
  have hhighEq : ∀ y ∈ C,
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi
        (by intro j; exact dyadic_cell_width_pos B k i j)
        B.bottomTime B.topTime B.timePositive (fun _ => B.upperBound) y = B.upperBound := by
    intro y hy
    have h := hupperSpec.2.2.2.1 (fun _ => B.upperBound) continuousOn_const
      hconstHigh.2 (by intro x hx; rfl) y
      (by simpa [C, dyadicCellClosed, lo, hi] using hy)
    simpa [C, dyadicCellClosed] using h
  have hlowData : ∀ y ∈ F, B.lowerBound ≤ v y := by
    intro y hy
    exact (B.bounds_on_outerClosed y (hFaceOuter (by simpa [F] using hy))).1
  have hhighData : ∀ y ∈ F, v y ≤ B.upperBound := by
    intro y hy
    exact (B.bounds_on_outerClosed y (hFaceOuter (by simpa [F] using hy))).2
  have hlowOrder : ∀ y ∈ C,
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi
        (by intro j; exact dyadic_cell_width_pos B k i j)
        B.bottomTime B.topTime B.timePositive (fun _ => B.lowerBound) y ≤ q y := by
    intro y hy
    have h := hlowSpec.2.2.2.2 v
      (by simpa [F, dyadicCellFace] using hvFace)
      (by simpa [F, dyadicCellFace] using hlowData)
      y (by simpa [C, dyadicCellClosed, lo, hi] using hy)
    exact h
  have hhighOrder : ∀ y ∈ C,
      q y ≤ PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi
        (by intro j; exact dyadic_cell_width_pos B k i j)
        B.bottomTime B.topTime B.timePositive (fun _ => B.upperBound) y := by
    intro y hy
    have h := hqSpec.2.2.2.2 (fun _ => B.upperBound) continuousOn_const
      (by simpa [F, dyadicCellFace] using hhighData)
      y (by simpa [C, dyadicCellClosed, lo, hi] using hy)
    exact h
  have hclosedU : C ⊆ U := by
    exact (dyadic_cell_closed_subset_outer B k i).trans B.outerClosed_subset_U
  have hopenClosed : O ⊆ C := by
    simpa [O, C, ← dyadic_cell_closure_eq_closed B k i] using
      (subset_closure : dyadicCellOpen B k i ⊆
        closure (dyadicCellOpen B k i))
  have hqPpara : PParabolic.IsPParabolic p O q :=
    ⟨hqCont.mono hopenClosed, hqWeak⟩
  have hclosedU' :
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi
        B.bottomTime B.topTime) ⊆ U := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure
      lo hi B.timePositive]
    simpa [C, dyadicCellClosed,
      PParabolic.Dirichlet.Comparison.closedComparisonBox,
      PParabolic.Analysis.Comparison.spatialBox, lo, hi] using hclosedU
  have hqContClosure : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi
        B.bottomTime B.topTime)) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure
      lo hi B.timePositive]
    simpa [C, dyadicCellClosed,
      PParabolic.Dirichlet.Comparison.closedComparisonBox,
      PParabolic.Analysis.Comparison.spatialBox, lo, hi] using hqCont
  have hqPpara' : PParabolic.IsPParabolic p O q :=
    ⟨by
      simpa [O, dyadicCellOpen,
        PParabolic.Analysis.Comparison.comparisonBox, lo, hi] using
          (hqContClosure.mono subset_closure), hqWeak⟩
  have hbelowEReal := hv.2.2.2 lo hi B.bottomTime B.topTime
    (by intro j; exact dyadic_cell_width_pos B k i j)
    B.timePositive hclosedU' q hqContClosure hqPpara'
    (by intro y hy; rw [hqFace y hy])
  refine ⟨hqCont, hqWeak, ?_, ?_, ?_⟩
  · intro y hy
    exact hqFace y (by simpa [F] using hy)
  · intro y hy
    have h := hbelowEReal y (by simpa [O, dyadicCellOpen, lo, hi] using hy)
    exact (EReal.coe_le_coe_iff.mp h)
  · intro y hy
    have hl := hlowOrder y (by simpa [C] using hy)
    have hh := hhighOrder y (by simpa [C] using hy)
    rw [hlowEq y (by simpa [C] using hy)] at hl
    rw [hhighEq y (by simpa [C] using hy)] at hh
    exact ⟨hl, hh⟩

/-- The active part of a
cell in the outer closed cylinder; the bottom is excluded so the paste takes
the actual bottom datum from `v`.-/
def dyadicCellActive {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) :
    Set {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B} :=
  {y | y.val.1 ∈ dyadicCellDomain B k i ∧
    y.val.2 ∈ Set.Ioc B.bottomTime B.topTime}

/-- The fixed cell
replacement pasted against `v` off its active portion in the working closed
cylinder.-/
def dyadicCellExtension {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ)
    (i : PParabolic.Analysis.DyadicCellIndex n k) :
    {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B} → ℝ :=
  by
    classical
    exact (dyadicCellActive B k i).piecewise
      (fun y => dyadicCellReplacement hn p B k i y.val)
      (fun y => v y.val)

/-- Pasting a cell
replacement against the original data gives a continuous function on the
working closed cylinder.-/
theorem dyadic_cell_extension_continuous {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    ContinuousOn (dyadicCellExtension hn p B k i) Set.univ := by
  classical
  let A := dyadicCellActive B k i
  let Csub := {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B}
  let q := dyadicCellReplacement hn p B k i
  have htime (y : Csub) : y.val.2 ∈ Set.Icc B.bottomTime B.topTime := by
    have h : y.val ∈
        closure (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
          Set.Icc B.bottomTime B.topTime := by
      simpa only [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed_eq_closedCylinder] using y.property
    exact (Set.mem_prod.mp h).2
  have hAeq : A = Subtype.val ⁻¹'
      (dyadicCellDomain B k i ×ˢ Set.Ioi B.bottomTime) := by
    ext y
    simp only [A, dyadicCellActive, Set.mem_ofPred_eq,
      Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨hx, ht, _⟩
      exact ⟨hx, ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨hx, ht, (htime y).2⟩
  have hAopen : IsOpen A := by
    rw [hAeq]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen
      (dyadicCellLo B k i) (dyadicCellHi B k i)).prod
        isOpen_Ioi |>.preimage continuous_subtype_val
  have hcellClosedClosed : IsClosed (dyadicCellClosed B k i) := by
    rw [dyadicCellClosed,
      PParabolic.Dirichlet.Comparison.closedComparisonBox]
    exact isClosed_closure.prod isClosed_Icc
  have hAinCell : A ⊆ {y : Csub | y.val ∈ dyadicCellClosed B k i} := by
    intro y hy
    change y.val.1 ∈ dyadicCellDomain B k i ∧
      y.val.2 ∈ Set.Ioc B.bottomTime B.topTime at hy
    change y.val ∈ dyadicCellClosed B k i
    rw [dyadicCellClosed,
      PParabolic.Dirichlet.Comparison.closedComparisonBox]
    exact ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2⟩⟩
  have hAclosure : closure A ⊆
      {y : Csub | y.val ∈ dyadicCellClosed B k i} := by
    apply closure_minimal hAinCell
    exact hcellClosedClosed.preimage continuous_subtype_val
  have hqCell : ContinuousOn q (dyadicCellClosed B k i) :=
    (dyadic_cell_replacement_spec hn p B hvcont hv k i).1
  have hqAclosure : ContinuousOn (fun y : Csub => q y.val) (closure A) :=
    hqCell.comp continuous_subtype_val.continuousOn (fun y hy => hAclosure hy)
  have hvOuter : ContinuousOn v (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :=
    hvcont.mono B.outerClosed_subset_U
  have hvCsub : ContinuousOn (fun y : Csub => v y.val) Set.univ :=
    hvOuter.comp continuous_subtype_val.continuousOn (fun y _ => y.property)
  have hfrontierFace : ∀ y ∈ Set.univ ∩ frontier A,
      q y.val = v y.val := by
    rintro y ⟨_, hyfrontier⟩
    have hyclosure := hAclosure (frontier_subset_closure hyfrontier)
    have hnotA : y ∉ A := by
      intro hyA
      have hinter : y ∈ interior A := by simpa [hAopen.interior_eq] using hyA
      have hfront := hyfrontier
      rw [frontier] at hfront
      exact hfront.2 hinter
    have hycell := hyclosure
    rw [dyadicCellClosed,
      PParabolic.Dirichlet.Comparison.closedComparisonBox] at hycell
    rcases Set.mem_prod.mp hycell with ⟨hxclosure, htimeIcc⟩
    have hactiveFalse : ¬ (y.val.1 ∈ dyadicCellDomain B k i ∧
        y.val.2 ∈ Set.Ioc B.bottomTime B.topTime) := by
      intro h
      apply hnotA
      exact h
    have hface : y.val ∈ dyadicCellFace B k i := by
      unfold dyadicCellFace PParabolic.Analysis.Comparison.comparisonBoundary
      by_cases hbottom : y.val.2 = B.bottomTime
      · left
        exact ⟨hxclosure, by simp [hbottom]⟩
      · right
        have htimeGt : B.bottomTime < y.val.2 :=
          lt_of_le_of_ne htimeIcc.1 (Ne.symm hbottom)
        have hfrontier : y.val.1 ∈
            frontier (dyadicCellDomain B k i) := by
          rw [frontier]
          refine ⟨hxclosure, ?_⟩
          intro hxinterior
          apply hactiveFalse
          exact ⟨interior_subset hxinterior,
            ⟨htimeGt, htimeIcc.2⟩⟩
        exact ⟨hfrontier, htimeIcc⟩
    exact (dyadic_cell_replacement_spec hn p B hvcont hv k i).2.2.1
      y.val hface
  change ContinuousOn (A.piecewise (fun y : Csub => q y.val)
    (fun y => v y.val)) Set.univ
  apply ContinuousOn.piecewise
  · exact hfrontierFace
  · simpa using hqAclosure
  · exact hvCsub.mono (by simp)

theorem cell_hi_le_lo_of_gap {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i j : PParabolic.Analysis.DyadicCellIndex n k) (q : Fin n)
    (hgap : (i q).val + 1 ≤ (j q).val) :
    dyadicCellHi B k i q ≤ dyadicCellLo B k j q := by
  have hwidth : 0 ≤ B.outerHi q - B.outerLo q :=
    sub_nonneg.mpr (le_of_lt (B.outerPositiveWidth q))
  have hden : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hgapReal : ((i q).val : ℝ) + 1 ≤ (j q).val := by exact_mod_cast hgap
  have hmul := mul_le_mul_of_nonneg_left hgapReal hwidth
  have hdiv := (div_le_div_iff_of_pos_right hden).2 hmul
  change B.outerLo q + (B.outerHi q - B.outerLo q) * ((i q).val + 1) /
      ((2 ^ k : ℕ) : ℝ) ≤
    B.outerLo q + (B.outerHi q - B.outerLo q) * (j q).val /
      ((2 ^ k : ℕ) : ℝ)
  linarith

private theorem cell_closure_coordinate_bounds {n : ℕ}
    (a b : PParabolic.Space n) (q : Fin n)
    (x : PParabolic.Space n)
    (hx : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b)) :
    a q ≤ x q ∧ x q ≤ b q := by
  have hsub : PParabolic.Analysis.Comparison.spatialBox a b ⊆
      {x | x q ∈ Set.Icc (a q) (b q)} := by
    intro x hx
    exact ⟨(hx q).1.le, (hx q).2.le⟩
  have hclosed : IsClosed {x : PParabolic.Space n |
      x q ∈ Set.Icc (a q) (b q)} :=
    isClosed_Icc.preimage (continuous_apply q)
  have hx' : x ∈ {x : PParabolic.Space n | x q ∈ Set.Icc (a q) (b q)} :=
    closure_minimal hsub hclosed hx
  change x q ∈ Set.Icc (a q) (b q) at hx'
  exact hx'

private theorem cell_closure_disjoint_of_ne {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) {i j : PParabolic.Analysis.DyadicCellIndex n k} (hij : i ≠ j) :
    Disjoint (closure (dyadicCellDomain B k i))
      (dyadicCellDomain B k j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hcoord : ∃ q : Fin n, i q ≠ j q := by
    by_contra h
    apply hij
    funext q
    by_contra hne
    exact (not_exists.mp h q) hne
  rcases hcoord with ⟨q, hq⟩
  have hvalNe : (i q).val ≠ (j q).val := by
    intro hval
    apply hq
    exact Fin.ext hval
  rcases lt_or_gt_of_ne hvalNe with hlt | hgt
  · have hgap : (i q).val + 1 ≤ (j q).val := by omega
    have hle := cell_hi_le_lo_of_gap B k i j q hgap
    have hxBound := cell_closure_coordinate_bounds
      (dyadicCellLo B k i) (dyadicCellHi B k i) q x hxi
    rcases hxBound with ⟨_, hxUpperCell⟩
    have hxLower := (hxj q).1
    change x q ≤ dyadicCellHi B k i q at hxUpperCell
    change dyadicCellLo B k j q < x q at hxLower
    exact (not_lt_of_ge (le_trans hxUpperCell hle)) hxLower
  · have hgap : (j q).val + 1 ≤ (i q).val := by omega
    have hle := cell_hi_le_lo_of_gap B k j i q hgap
    have hxBound := cell_closure_coordinate_bounds
      (dyadicCellLo B k i) (dyadicCellHi B k i) q x hxi
    rcases hxBound with ⟨hxLowerCell, _⟩
    have hxUpper := (hxj q).2
    change dyadicCellLo B k i q ≤ x q at hxLowerCell
    change x q < dyadicCellHi B k j q at hxUpper
    exact (not_lt_of_ge (le_trans hle hxLowerCell)) hxUpper

theorem cell_domains_disjoint_of_ne {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) {i j : PParabolic.Analysis.DyadicCellIndex n k} (hij : i ≠ j) :
    Disjoint (dyadicCellDomain B k i)
      (dyadicCellDomain B k j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact (Set.disjoint_left.mp (cell_closure_disjoint_of_ne B k hij))
    (subset_closure hxi) hxj

private theorem active_subset_cell_closed {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    (y : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B})
    (hy : y ∈ dyadicCellActive B k i) :
    y.val ∈ dyadicCellClosed B k i := by
  change y.val.1 ∈ dyadicCellDomain B k i ∧
    y.val.2 ∈ Set.Ioc B.bottomTime B.topTime at hy
  rw [dyadicCellClosed,
    PParabolic.Dirichlet.Comparison.closedComparisonBox]
  exact ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2⟩⟩

private theorem active_of_cell_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ dyadicCellOpen B k i)
    (hyC : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
    (⟨y, hyC⟩ : {y : PParabolic.Space n × ℝ //
      y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B}) ∈ dyadicCellActive B k i := by
  have h := hy
  simp only [dyadicCellOpen,
    PParabolic.Analysis.Comparison.comparisonBox] at h
  refine ⟨?_, ?_⟩
  · simpa [dyadicCellDomain,
      PParabolic.Analysis.Comparison.spatialBox] using h.1
  · exact ⟨h.2.1, h.2.2.le⟩

private theorem other_cell_inactive_of_cell_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) {i j : PParabolic.Analysis.DyadicCellIndex n k} (hji : j ≠ i)
    {y : PParabolic.Space n × ℝ}
    (hy : y ∈ dyadicCellOpen B k i)
    (hyC : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
    (⟨y, hyC⟩ : {y : PParabolic.Space n × ℝ //
      y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B}) ∉ dyadicCellActive B k j := by
  intro hactive
  have hdomain : y.1 ∈ dyadicCellDomain B k i := by
    have h := hy
    simp only [dyadicCellOpen,
      PParabolic.Analysis.Comparison.comparisonBox] at h
    simpa [dyadicCellDomain,
      PParabolic.Analysis.Comparison.spatialBox] using h.1
  change y.1 ∈ dyadicCellDomain B k j ∧
    y.2 ∈ Set.Ioc B.bottomTime B.topTime at hactive
  exact (Set.disjoint_left.mp
    (cell_domains_disjoint_of_ne B k (Ne.symm hji))) hdomain hactive.1

private theorem cell_face_inactive_all {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ dyadicCellFace B k i)
    (hyC : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
    ∀ j : PParabolic.Analysis.DyadicCellIndex n k,
      (⟨y, hyC⟩ : {y : PParabolic.Space n × ℝ //
        y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B}) ∉ dyadicCellActive B k j := by
  have hface := hy
  unfold dyadicCellFace PParabolic.Analysis.Comparison.comparisonBoundary at hface
  rcases hface with hbottom | hlateral
  · have hts : y.2 = B.bottomTime := (Set.mem_prod.mp hbottom).2
    intro j hactive
    change y.1 ∈ dyadicCellDomain B k j ∧
      y.2 ∈ Set.Ioc B.bottomTime B.topTime at hactive
    exact (not_lt_of_ge (le_of_eq hts)) hactive.2.1
  · have hxFrontier : y.1 ∈
        frontier (dyadicCellDomain B k i) := (Set.mem_prod.mp hlateral).1
    have hxClosure : y.1 ∈ closure (dyadicCellDomain B k i) :=
      frontier_subset_closure hxFrontier
    intro j hactive
    change y.1 ∈ dyadicCellDomain B k j ∧
      y.2 ∈ Set.Ioc B.bottomTime B.topTime at hactive
    by_cases hji : j = i
    · subst j
      have hxNot : y.1 ∉ dyadicCellDomain B k i := by
        intro hx
        have hopen := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen
          (dyadicCellLo B k i) (dyadicCellHi B k i)
        rw [frontier] at hxFrontier
        change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
          (dyadicCellLo B k i) (dyadicCellHi B k i) at hx
        have hinter : y.1 ∈ interior (PParabolic.Analysis.Comparison.spatialBox
          (dyadicCellLo B k i) (dyadicCellHi B k i)) := by
          rw [hopen.interior_eq]
          exact hx
        exact hxFrontier.2 hinter
      exact hxNot hactive.1
    · exact (Set.disjoint_left.mp
        (cell_closure_disjoint_of_ne B k (Ne.symm hji)))
          hxClosure hactive.1

private theorem dyadic_cell_extension_bounds {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    (y : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B}) :
    B.lowerBound ≤ dyadicCellExtension hn p B k i y ∧
      dyadicCellExtension hn p B k i y ≤ B.upperBound := by
  by_cases hy : y ∈ dyadicCellActive B k i
  · have h := (dyadic_cell_replacement_spec hn p B hvcont hv k i).2.2.2.2
      y.val (active_subset_cell_closed B k i y hy)
    simpa [dyadicCellExtension, hy] using h
  · have h := B.bounds_on_outerClosed y.val y.property
    simpa [dyadicCellExtension, hy] using h

/-- The continuous grid
paste on the working closed cylinder, formed as the finite minimum of the
cell extensions.-/
noncomputable def dyadicGridPasteOn {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ) :
    {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B} → ℝ := by
  classical
  exact fun y => Finset.univ.inf' (PParabolic.Analysis.dyadic_index_univ_nonempty n k)
    (fun i => dyadicCellExtension hn p B k i y)

/-- The ambient scalar
fill whose restriction to the working closed cylinder is the continuous grid
paste.-/
noncomputable def dyadicGridPaste {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (k : ℕ) :
    PParabolic.Space n × ℝ → ℝ := by
  classical
  exact fun y => if hy : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B then
    dyadicGridPasteOn hn p B k ⟨y, hy⟩ else v y

/-- The finite grid
paste is continuous on the selected working closed cylinder.-/
theorem dyadic_grid_paste_on_continuous {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))) (k : ℕ) :
    ContinuousOn (dyadicGridPasteOn hn p B k) Set.univ := by
  classical
  unfold dyadicGridPasteOn
  exact ContinuousOn.finset_inf'_apply (PParabolic.Analysis.dyadic_index_univ_nonempty n k)
    (fun i hi => dyadic_cell_extension_continuous hn p B hvcont hv k i)

/-- The ambient paste is
continuous on the selected working closed cylinder.-/
theorem dyadic_grid_paste_continuous {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))) (k : ℕ) :
    ContinuousOn (dyadicGridPaste hn p B k)
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) := by
  apply (continuousOn_iff_continuous_domRestrict).2
  have hcont := continuousOn_univ.mp
    (dyadic_grid_paste_on_continuous hn p B hvcont hv k)
  have heq : (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B).domRestrict
      (dyadicGridPaste hn p B k) =
      dyadicGridPasteOn hn p B k := by
    funext y
    simp [Set.domRestrict, dyadicGridPaste]
  rw [heq]
  exact hcont

/-- The one finite grid
paste obeys the same numerical bounds as the input on the closed cylinder.-/
theorem dyadic_grid_paste_on_bounds {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))) (k : ℕ)
    (y : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B}) :
    B.lowerBound ≤ dyadicGridPasteOn hn p B k y ∧
      dyadicGridPasteOn hn p B k y ≤ B.upperBound := by
  classical
  unfold dyadicGridPasteOn
  have hne := PParabolic.Analysis.dyadic_index_univ_nonempty n k
  constructor
  · apply (Finset.le_inf'_iff hne
      (fun i => dyadicCellExtension hn p B k i y)).2
    intro i hi
    exact (dyadic_cell_extension_bounds hn p B hvcont hv k i y).1
  · obtain ⟨i, hi⟩ := hne
    exact (Finset.inf'_le
      (fun j => dyadicCellExtension hn p B k j y) hi).trans
      (dyadic_cell_extension_bounds hn p B hvcont hv k i y).2

/-- On an open grid
cell, the paste is exactly that cell's fixed Dirichlet replacement.-/
theorem dyadic_grid_paste_on_eq_cell {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ dyadicCellOpen B k i)
    (hyC : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
    dyadicGridPasteOn hn p B k ⟨y, hyC⟩ =
      dyadicCellReplacement hn p B k i y := by
  classical
  unfold dyadicGridPasteOn
  have hactive := active_of_cell_open B k i hy hyC
  have hqle :=
    (dyadic_cell_replacement_spec hn p B hvcont hv k i).2.2.2.1 y hy
  apply le_antisymm
  · calc
      Finset.univ.inf' (PParabolic.Analysis.dyadic_index_univ_nonempty n k)
          (fun j => dyadicCellExtension hn p B k j ⟨y, hyC⟩) ≤
        dyadicCellExtension hn p B k i ⟨y, hyC⟩ :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ = dyadicCellReplacement hn p B k i y := by
        simp [dyadicCellExtension, hactive]
  · apply (Finset.le_inf'_iff (PParabolic.Analysis.dyadic_index_univ_nonempty n k)
      (fun j => dyadicCellExtension hn p B k j ⟨y, hyC⟩)).2
    intro j hj
    by_cases hji : j = i
    · subst j
      simp [dyadicCellExtension, hactive]
    · have hnot := other_cell_inactive_of_cell_open B k hji hy hyC
      simpa [dyadicCellExtension, hnot] using hqle

/-- On every actual
bottom-and-lateral grid face, including a shared face at the terminal time,
the grid paste equals the original data.-/
theorem dyadic_grid_paste_on_eq_face {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (_hvcont : ContinuousOn v U)
    (_hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ dyadicCellFace B k i)
    (hyC : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
    dyadicGridPasteOn hn p B k ⟨y, hyC⟩ = v y := by
  classical
  unfold dyadicGridPasteOn
  have hnot := cell_face_inactive_all B k i hy hyC
  apply Finset.inf'_eq_of_forall (PParabolic.Analysis.dyadic_index_univ_nonempty n k)
    (fun j => dyadicCellExtension hn p B k j ⟨y, hyC⟩)
  intro j hj
  simp [dyadicCellExtension, hnot j]

/-- One common sequence
of continuous grid pastes, with the same numerical bounds, canonical Dirichlet cell
identities, exact parabolic-face values, and comparison below the working top.-/
structure DyadicFillFamily {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))) where
  /-- The one sequence of fills shared by every later dyadic consumer. -/
  fill : ℕ → PParabolic.Space n × ℝ → ℝ
  /-- Every fill is continuous on the full working closed cylinder. -/
  continuous : ∀ k, ContinuousOn (fill k) (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)
  /-- Every fill obeys the same lower numerical bound on the closed cylinder. -/
  lower_bound : ∀ k y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B →
    B.lowerBound ≤ fill k y
  /-- Every fill obeys the same upper numerical bound on the closed cylinder. -/
  upper_bound : ∀ k y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B →
    fill k y ≤ B.upperBound
  /-- Each level has one common coordinate side length across all its cells. -/
  cell_width_eq : ∀ k (i : PParabolic.Analysis.DyadicCellIndex n k) (j j' : Fin n),
    dyadicCellHi B k i j - dyadicCellLo B k i j =
      dyadicCellHi B k i j' - dyadicCellLo B k i j'
  /-- On each open cell below the top, the grid paste is the chosen Dirichlet
  replacement with `v` as the actual bottom-and-lateral data.
  -/
  cell_eq : ∀ k (i : PParabolic.Analysis.DyadicCellIndex n k) y,
    y ∈ dyadicCellOpen B k i →
    fill k y = dyadicCellReplacement hn p B k i y
  /-- On the bottom and every lateral grid face, including shared faces and lateral
  points at the top, the paste equals the original data.
  -/
  face_eq : ∀ k (i : PParabolic.Analysis.DyadicCellIndex n k) y,
    y ∈ dyadicCellFace B k i → fill k y = v y
  /-- Each fill lies below the input at every working point strictly before the
  terminal time.
  -/
  le_input : ∀ k y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B →
    y.2 < B.topTime → fill k y ≤ v y

/-- Every open dyadic
space-time cell belongs to the selected working closed cylinder.-/
theorem dyadic_cell_open_subset_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ dyadicCellOpen B k i) :
    y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := by
  have h := hy
  simp only [dyadicCellOpen,
    PParabolic.Analysis.Comparison.comparisonBox] at h
  rw [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed_eq_closedCylinder]
  refine ⟨subset_closure
      ((dyadic_cell_domain_subset_outer B k i) h.1), ?_⟩
  exact ⟨h.2.1.le, h.2.2.le⟩

/-- One fixed sequence
of continuous dyadic fills on the working cylinder, with canonical Dirichlet values
on every open cell, the original values on all bottom and lateral grid faces,
the shared bounds, and order below the input before the common top time.-/
noncomputable def dyadicFillFamily {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))) :
    DyadicFillFamily hn p B hv := by
  refine
    { fill := dyadicGridPaste hn p B
      continuous := ?_
      lower_bound := ?_
      upper_bound := ?_
      cell_width_eq := ?_
      cell_eq := ?_
      face_eq := ?_
      le_input := ?_ }
  · intro k
    exact dyadic_grid_paste_continuous hn p B hvcont hv k
  · intro k y hy
    simpa [dyadicGridPaste, hy] using
      (dyadic_grid_paste_on_bounds hn p B hvcont hv k
        ⟨y, hy⟩).1
  · intro k y hy
    simpa [dyadicGridPaste, hy] using
      (dyadic_grid_paste_on_bounds hn p B hvcont hv k
        ⟨y, hy⟩).2
  · intro k i j j'
    exact dyadic_cell_width_eq B k i j j'
  · intro k i y hy
    have hyC := dyadic_cell_open_subset_outer B k i hy
    simpa [dyadicGridPaste, hyC] using
      dyadic_grid_paste_on_eq_cell hn p B hvcont hv k i hy hyC
  · intro k i y hy
    have hclosed : y ∈ dyadicCellClosed B k i :=
      dyadic_cell_face_subset_closed B k i hy
    have hyC : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B :=
      dyadic_cell_closed_subset_outer B k i hclosed
    simpa [dyadicGridPaste, hyC] using
      dyadic_grid_paste_on_eq_face hn p B hvcont hv k i hy hyC
  · intro k y hyC htop
    have hne := PParabolic.Analysis.dyadic_index_univ_nonempty n k
    obtain ⟨i, hi⟩ := hne
    have hle : ∀ j : PParabolic.Analysis.DyadicCellIndex n k,
        dyadicCellExtension hn p B k j ⟨y, hyC⟩ ≤ v y := by
      intro j
      by_cases hactive :
          (⟨y, hyC⟩ : {x : PParabolic.Space n × ℝ //
            x ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B}) ∈
              dyadicCellActive B k j
      · have hactiveS := hactive
        change y.1 ∈ dyadicCellDomain B k j ∧
          y.2 ∈ Set.Ioc B.bottomTime B.topTime at hactive
        have hopen : y ∈ dyadicCellOpen B k j := by
          have htime : y.2 ∈ Set.Ioo B.bottomTime B.topTime :=
            ⟨hactive.2.1, htop⟩
          change y.1 ∈
              PParabolic.Analysis.Comparison.spatialBox
                (dyadicCellLo B k j) (dyadicCellHi B k j) ∧
            y.2 ∈ Set.Ioo B.bottomTime B.topTime
          exact ⟨by simpa [dyadicCellDomain] using hactive.1,
            htime⟩
        have hq :=
          (dyadic_cell_replacement_spec hn p B hvcont hv k j).2.2.2.1
            y hopen
        have hext : dyadicCellExtension hn p B k j
            ⟨y, hyC⟩ = dyadicCellReplacement hn p B k j y := by
          classical
          unfold dyadicCellExtension
          rw [Set.piecewise_eq_of_mem (dyadicCellActive B k j)
            (fun x => dyadicCellReplacement hn p B k j x.val)
            (fun x => v x.val) hactiveS]
        rw [hext]
        exact hq
      · simp [dyadicCellExtension, hactive]
    have hmin : dyadicGridPasteOn hn p B k ⟨y, hyC⟩ ≤
        dyadicCellExtension hn p B k i ⟨y, hyC⟩ :=
      Finset.inf'_le _ hi
    have hgrid : dyadicGridPaste hn p B k y =
        dyadicGridPasteOn hn p B k ⟨y, hyC⟩ := by
      simp [dyadicGridPaste, hyC]
    rw [hgrid]
    exact hmin.trans (hle i)

end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
