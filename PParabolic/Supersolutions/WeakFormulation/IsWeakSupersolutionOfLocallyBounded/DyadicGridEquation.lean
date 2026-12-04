/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Analysis.Geometry.DyadicCellIndices
import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicCells
public import PParabolic.Supersolutions.Classes
import PParabolic.Analysis.FiniteGrid
import PParabolic.Capacity.Variational.OuterEnergyApproximation
import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicComparison
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.StripReplacement
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weak supersolution equations across the interfaces of a dyadic grid.-/

public section
set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

/-- The selected fill is a
weak supersolution on each open dyadic cell before the finite grid interfaces
are glued.-/
theorem fill_weak_on_cell {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z)
    (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    PParabolic.IsWeakSupersolution p
      (dyadicCellOpen B k i)
      ((dyadicFillFamily hn p B hvcont hv).fill k) := by
  let F := dyadicFillFamily hn p B hvcont hv
  let q := dyadicCellReplacement hn p B k i
  let C := dyadicCellOpen B k i
  have hq : PParabolic.IsWeakSolution p C q :=
    (dyadic_cell_replacement_spec hn p B hvcont hv k i).2.1
  rcases hq with ⟨hboch, G, hG, hEq⟩
  have hqSuper : PParabolic.IsWeakSupersolution p C q := by
    refine ⟨hboch, G, hG, ?_⟩
    intro φ hφ
    exact (hEq φ).symm.le
  have hCopen : IsOpen C := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox
      (dyadicCellLo B k i)
      (dyadicCellHi B k i) ×ˢ
      Ioo B.bottomTime B.topTime)
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo
  have hEq : F.fill k =ᵐ[volume.restrict C] q := by
    apply (ae_restrict_iff' hCopen.measurableSet).2
    filter_upwards with y hy
    exact F.cell_eq k i y hy
  exact (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.1 p q (F.fill k)
    hqSuper hEq.symm

private abbrev GridCut (n k : ℕ) :=
  {q : Fin n × Fin (2 ^ k) // 0 < q.2.val}

private def gridCutCoordinate {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (k : ℕ) (c : GridCut n k) : ℝ :=
  B.outerLo c.1.1 + (B.outerHi c.1.1 - B.outerLo c.1.1) *
    (c.1.2.val : ℝ) / ((2 ^ k : ℕ) : ℝ)

private def gridCutPlane {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (k : ℕ) (c : GridCut n k) :
    Set (PParabolic.Space n × ℝ) :=
  {y | y.1 c.1.1 = gridCutCoordinate B k c}

private def gridCutUnion {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (k : ℕ)
    (E : Finset (GridCut n k)) : Set (PParabolic.Space n × ℝ) :=
  ⋃ c ∈ E, gridCutPlane B k c

private def gridCutDomain {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (k : ℕ)
    (E : Finset (GridCut n k)) : Set (PParabolic.Space n × ℝ) :=
  outerOpen B \ gridCutUnion B k E

private theorem grid_cut_plane_closed {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (k : ℕ) (c : GridCut n k) :
    IsClosed (gridCutPlane B k c) := by
  exact isClosed_eq ((continuous_apply c.1.1).comp continuous_fst) continuous_const

private theorem grid_cut_union_closed {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (k : ℕ)
    (E : Finset (GridCut n k)) : IsClosed (gridCutUnion B k E) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [gridCutUnion]
  | @insert c E hc ih =>
      rw [gridCutUnion, Finset.set_biUnion_insert]
      exact (grid_cut_plane_closed B k c).union ih

private theorem grid_cut_domain_open {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (k : ℕ)
    (E : Finset (GridCut n k)) : IsOpen (gridCutDomain B k E) :=
  (outerOpen_isOpen B).sdiff (grid_cut_union_closed B k E)

private theorem grid_cut_domain_mem_iff {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z y : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (E : Finset (GridCut n k)) :
    y ∈ gridCutDomain B k E ↔
      y ∈ outerOpen B ∧
        ∀ c ∈ E, y.1 c.1.1 ≠ gridCutCoordinate B k c := by
  simp [gridCutDomain, gridCutUnion, gridCutPlane]

private theorem grid_value_mono {N m q : ℕ} {a b : ℝ}
    (hab : a < b) (hmq : m ≤ q) :
    a + (b - a) * (m : ℝ) / (N : ℝ) ≤
      a + (b - a) * (q : ℝ) / (N : ℝ) := by
  have hcast : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
  have hmul : (b - a) * (m : ℝ) ≤ (b - a) * (q : ℝ) :=
    mul_le_mul_of_nonneg_left hcast (sub_nonneg.mpr hab.le)
  have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg N)
  linarith

private theorem grid_cut_not_mem_cell {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z y : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (idx : PParabolic.Analysis.DyadicCellIndex n k)
    (hy : y ∈ dyadicCellOpen B k idx)
    (c : GridCut n k) : y ∉ gridCutPlane B k c := by
  intro hplane
  have hysp : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
      (dyadicCellLo B k idx)
      (dyadicCellHi B k idx) := by
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
        (dyadicCellLo B k idx)
        (dyadicCellHi B k idx) ∧ _ at hy
    exact hy.1
  have hcell := hysp c.1.1
  change y.1 c.1.1 = gridCutCoordinate B k c at hplane
  rcases hcell with ⟨hlo, hhi⟩
  by_cases hqle : c.1.2.val ≤ (idx c.1.1).val
  · have hcutLow : gridCutCoordinate B k c ≤
        dyadicCellLo B k idx c.1.1 := by
      simpa [gridCutCoordinate, dyadicCellLo] using
        grid_value_mono (N := 2 ^ k) (B.outerPositiveWidth c.1.1) hqle
    exact (not_lt_of_ge hcutLow) (hplane ▸ hlo)
  · have hcellle : (idx c.1.1).val + 1 ≤ c.1.2.val := by omega
    have hcutHigh : dyadicCellHi B k idx c.1.1 ≤
        gridCutCoordinate B k c := by
      simpa [gridCutCoordinate, dyadicCellHi] using
        grid_value_mono (N := 2 ^ k) (B.outerPositiveWidth c.1.1) hcellle
    exact (not_lt_of_ge hcutHigh) (hplane ▸ hhi)

/-- Every point of the outer open box away from the internal dyadic cuts belongs to an
open dyadic cell.
-/
theorem grid_cell_exists_away_from_cuts {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z y : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (hy : y ∈ outerOpen B)
    (hcut : ∀ j : Fin n, ∀ q : Fin (2 ^ k), 0 < q.val →
      y.1 j ≠ B.outerLo j + (B.outerHi j - B.outerLo j) *
        (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ)) :
    ∃ idx : PParabolic.Analysis.DyadicCellIndex n k,
      y ∈ dyadicCellOpen B k idx := by
  classical
  have hN : 0 < 2 ^ k := by positivity
  have hy' := hy
  change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
    y.2 ∈ Set.Ioo B.bottomTime B.topTime at hy'
  have hcoord : ∀ j : Fin n, ∃ m : Fin (2 ^ k),
      B.outerLo j + (B.outerHi j - B.outerLo j) * (m.val : ℝ) /
          ((2 ^ k : ℕ) : ℝ) < y.1 j ∧
        y.1 j < B.outerLo j + (B.outerHi j - B.outerLo j) *
          ((m.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    intro j
    exact PParabolic.Analysis.Internal.FiniteGrid.exists_mem_uniform_subinterval_of_not_cut hN (B.outerPositiveWidth j)
      (hy'.1 j) (hcut j)
  let idx : PParabolic.Analysis.DyadicCellIndex n k :=
    fun j => Classical.choose (hcoord j)
  have hidx (j : Fin n) := Classical.choose_spec (hcoord j)
  refine ⟨idx, ?_⟩
  change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
      (dyadicCellLo B k idx)
      (dyadicCellHi B k idx) ∧
    y.2 ∈ Set.Ioo B.bottomTime B.topTime
  constructor
  · intro j
    simpa [idx, dyadicCellLo,
      dyadicCellHi] using hidx j
  · exact hy'.2

private theorem grid_cell_subset_domain_univ {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z y : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (idx : PParabolic.Analysis.DyadicCellIndex n k)
    (hy : y ∈ dyadicCellOpen B k idx) :
    y ∈ gridCutDomain B k Finset.univ := by
  classical
  apply (grid_cut_domain_mem_iff B k Finset.univ).mpr
  refine ⟨?_, ?_⟩
  · have hy' := hy
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
        (dyadicCellLo B k idx)
        (dyadicCellHi B k idx) ∧
      y.2 ∈ Set.Ioo B.bottomTime B.topTime at hy'
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
      y.2 ∈ Set.Ioo B.bottomTime B.topTime
    exact ⟨dyadic_cell_domain_subset_outer B k idx hy'.1,
      hy'.2⟩
  · intro c hc
    exact grid_cut_not_mem_cell B k idx hy c

private theorem grid_domain_univ_cell_cover {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) :
    gridCutDomain B k Finset.univ ⊆
      ⋃ idx : PParabolic.Analysis.DyadicCellIndex n k,
        dyadicCellOpen B k idx := by
  classical
  intro y hy
  have hdom := (grid_cut_domain_mem_iff B k Finset.univ).mp hy
  have hcut : ∀ j : Fin n, ∀ q : Fin (2 ^ k), 0 < q.val →
      y.1 j ≠ B.outerLo j + (B.outerHi j - B.outerLo j) *
        (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    intro j q hq
    let c : GridCut n k := ⟨(j, q), hq⟩
    intro heq
    exact hdom.2 c (Finset.mem_univ c) heq
  obtain ⟨idx, hidx⟩ := grid_cell_exists_away_from_cuts B k hdom.1 hcut
  exact mem_iUnion.mpr ⟨idx, hidx⟩

private theorem grid_cut_domain_left_subset {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (E : Finset (GridCut n k)) (c : GridCut n k) :
    gridCutDomain B k (E.erase c) ∩
        {y | y.1 c.1.1 < gridCutCoordinate B k c} ⊆
      gridCutDomain B k E := by
  intro y hy
  have hy' := hy.1
  have hdom := (grid_cut_domain_mem_iff B k (E.erase c)).mp hy'
  apply (grid_cut_domain_mem_iff B k E).mpr
  refine ⟨hdom.1, ?_⟩
  intro d hd hplane
  by_cases hdc : d = c
  · subst d
    exact (ne_of_lt hy.2) hplane
  · exact hdom.2 d (Finset.mem_erase.mpr ⟨hdc, hd⟩) hplane

private theorem grid_cut_domain_right_subset {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (E : Finset (GridCut n k)) (c : GridCut n k) :
    gridCutDomain B k (E.erase c) ∩
        {y | gridCutCoordinate B k c < y.1 c.1.1} ⊆
      gridCutDomain B k E := by
  intro y hy
  have hy' := hy.1
  have hdom := (grid_cut_domain_mem_iff B k (E.erase c)).mp hy'
  apply (grid_cut_domain_mem_iff B k E).mpr
  refine ⟨hdom.1, ?_⟩
  intro d hd hplane
  by_cases hdc : d = c
  · subst d
    exact (ne_of_gt hy.2) hplane
  · exact hdom.2 d (Finset.mem_erase.mpr ⟨hdc, hd⟩) hplane

private theorem weak_across_plane {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (i : Fin n) (r M : ℝ)
    (huC : ContinuousOn u U)
    (hu : PParabolic.IsSuperparabolic p U (fun y => (u y : EReal)))
    (hubound : ∀ y ∈ U, |u y| ≤ M)
    (hleft : PParabolic.IsWeakSupersolution p (U ∩ {y | y.1 i < r}) u)
    (hright : PParabolic.IsWeakSupersolution p (U ∩ {y | r < y.1 i}) u) :
    PParabolic.IsWeakSupersolution p U u := by
  classical
  let hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ K : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ K := by
    intro z hz
    exact ⟨univ, Filter.univ_mem, M, fun y hy => hubound y hy.2⟩
  let Frame (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :=
    localBoxFrame hn U hU u hloc z hz
  let PlanePoint := {z : PParabolic.Space n × ℝ // z ∈ U ∧ z.1 i = r}
  let κ := Bool ⊕ PlanePoint
  let C : κ → Set (PParabolic.Space n × ℝ) := fun q =>
    match q with
    | Sum.inl left => if left then U ∩ {y | y.1 i < r} else U ∩ {y | r < y.1 i}
    | Sum.inr z => outerOpen (Frame z.1 z.2.1)
  have hcoordOpen : IsOpen {y : PParabolic.Space n × ℝ | y.1 i < r} :=
    isOpen_lt ((continuous_apply i).comp continuous_fst) continuous_const
  have hcoordRightOpen : IsOpen {y : PParabolic.Space n × ℝ | r < y.1 i} :=
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
  have hCopen : ∀ q, IsOpen (C q) := by
    intro q
    cases q with
    | inl left =>
        simp only [C]
        split
        · exact hU.inter hcoordOpen
        · exact hU.inter hcoordRightOpen
    | inr z =>
        exact outerOpen_isOpen (Frame z.1 z.2.1)
  have hCsubset : ∀ q, C q ⊆ U := by
    intro q y hy
    cases q with
    | inl left =>
        simp only [C] at hy
        split at hy <;> exact hy.1
    | inr z =>
        have h := (Frame z.1 z.2.1).outerClosed_subset_U
        exact h (subset_closure hy)
  have hcover : U ⊆ ⋃ q, C q := by
    intro y hy
    rcases lt_trichotomy (y.1 i) r with hlt | heq | hgt
    · exact mem_iUnion.mpr ⟨Sum.inl true, by simp [C, hy, hlt]⟩
    · let z : PlanePoint := ⟨y, hy, heq⟩
      have hzOuter : y ∈ outerOpen (Frame y hy) :=
        (Frame y hy).innerClosed_subset_outerOpen
          (subset_closure (Frame y hy).point_mem_inner)
      exact mem_iUnion.mpr ⟨Sum.inr z, hzOuter⟩
    · exact mem_iUnion.mpr ⟨Sum.inl false, by simp [C, hy, hgt]⟩
  let hpatch : ∀ q, PParabolic.IsWeakSupersolution p (C q) u := by
    intro q
    cases q with
    | inl left =>
        simp only [C]
        split
        · exact hleft
        · exact hright
    | inr z =>
        let B := Frame z.1 z.2.1
        have hBsub : outerOpen B ⊆ U := by
          intro y hy
          exact B.outerClosed_subset_U (subset_closure hy)
        have hBleftOpen : IsOpen (outerOpen B ∩
            {y | y.1 i < r}) := (outerOpen_isOpen B).inter hcoordOpen
        have hBrightOpen : IsOpen (outerOpen B ∩
            {y | r < y.1 i}) := (outerOpen_isOpen B).inter hcoordRightOpen
        have hleftSubset : outerOpen B ∩ {y | y.1 i < r} ⊆
            U ∩ {y | y.1 i < r} := fun _ h => ⟨hBsub h.1, h.2⟩
        have hrightSubset : outerOpen B ∩ {y | r < y.1 i} ⊆
            U ∩ {y | r < y.1 i} := fun _ h => ⟨hBsub h.1, h.2⟩
        have hleftB : PParabolic.IsWeakSupersolution p
            (outerOpen B ∩ {y | y.1 i < r}) u :=
          PParabolic.IsWeakSupersolution.restrict_open p
            (U ∩ {y | y.1 i < r})
            (outerOpen B ∩ {y | y.1 i < r})
            (hU.inter hcoordOpen) hBleftOpen hleftSubset u hleft
        have hrightB : PParabolic.IsWeakSupersolution p
            (outerOpen B ∩ {y | r < y.1 i}) u :=
          PParabolic.IsWeakSupersolution.restrict_open p
            (U ∩ {y | r < y.1 i})
            (outerOpen B ∩ {y | r < y.1 i})
            (hU.inter hcoordRightOpen) hBrightOpen hrightSubset u hright
        have hzOuter : z.1 ∈ outerOpen B :=
          B.innerClosed_subset_outerOpen (subset_closure B.point_mem_inner)
        have hplane : B.outerLo i < r ∧ r < B.outerHi i := by
          have hzB := hzOuter
          change z.1.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
            z.1.2 ∈ Set.Ioo B.bottomTime B.topTime at hzB
          have hzi : z.1.1 i = r := z.2.2
          have hcoord := hzB.1 i
          change B.outerLo i < z.1.1 i ∧ z.1.1 i < B.outerHi i at hcoord
          rw [hzi] at hcoord
          exact ⟨hcoord.1, hcoord.2⟩
        have huCB : ContinuousOn u (outerClosed B) :=
          huC.mono B.outerClosed_subset_U
        have hBweak : PParabolic.IsWeakSupersolution p
            (outerOpen B) u :=
          isWeakSupersolution_of_weak_off_coordinate_plane hn p B i r hplane
            huCB hu hleftB hrightB
        exact hBweak
  let G : κ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun q =>
    Classical.choose (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p (C q) (hCopen q) u |>.mp (hpatch q))
  have hG : ∀ q, PParabolic.IsWeakSupersolutionWith p (C q) u (G q) := by
    intro q
    exact Classical.choose_spec (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p (C q) (hCopen q) u |>.mp (hpatch q))
  exact (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.2.2.2.2.2.2.1
    p u hU (fun _ hz => ⟨univ, Filter.univ_mem, M, fun y hy => hubound y hy.2⟩)
    C hCopen hCsubset hcover G hG


private theorem weak_on_grid_complement {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z)
    (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) (M : ℝ)
    (hbound : ∀ y ∈ outerOpen B,
      |(dyadicFillFamily hn p B hvcont hv).fill k y| ≤ M) :
  PParabolic.IsWeakSupersolution p (gridCutDomain B k Finset.univ)
      ((dyadicFillFamily hn p B hvcont hv).fill k) := by
  classical
  let F := dyadicFillFamily hn p B hvcont hv
  let V := gridCutDomain B k Finset.univ
  let C : PParabolic.Analysis.DyadicCellIndex n k → Set (PParabolic.Space n × ℝ) :=
    fun idx => dyadicCellOpen B k idx
  have hVopen : IsOpen V := grid_cut_domain_open B k Finset.univ
  have hVsubsetO : V ⊆ outerOpen B := by
    intro y hy
    exact (grid_cut_domain_mem_iff B k Finset.univ).mp hy |>.1
  have hCU : ∀ idx, C idx ⊆ V := by
    intro idx y hy
    exact grid_cell_subset_domain_univ B k idx hy
  have hcover : V ⊆ ⋃ idx, C idx := grid_domain_univ_cell_cover B k
  have hCopen : ∀ idx, IsOpen (C idx) := by
    intro idx
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox
        (dyadicCellLo B k idx)
        (dyadicCellHi B k idx) ×ˢ
        Set.Ioo B.bottomTime B.topTime)
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo
  have hweak : ∀ idx, PParabolic.IsWeakSupersolution p (C idx) (F.fill k) := by
    intro idx
    exact fill_weak_on_cell hn p B hvcont hv k idx
  let G : PParabolic.Analysis.DyadicCellIndex n k →
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun idx =>
    Classical.choose (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p (C idx) (hCopen idx) (F.fill k) |>.mp (hweak idx))
  have hG : ∀ idx, PParabolic.IsWeakSupersolutionWith p (C idx) (F.fill k) (G idx) := by
    intro idx
    exact Classical.choose_spec (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p (C idx) (hCopen idx) (F.fill k) |>.mp (hweak idx))
  exact (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.2.2.2.2.2.2.1
    p (F.fill k) hVopen
    (fun _ _ => ⟨univ, Filter.univ_mem, M, fun y hy' =>
      hbound y (hVsubsetO hy'.2)⟩)
    C hCopen hCU hcover G hG

private theorem fill_weak_on_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z)
    (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) :
    PParabolic.IsWeakSupersolution p (outerOpen B)
      ((dyadicFillFamily hn p B hvcont hv).fill k) := by
  classical
  let F := dyadicFillFamily hn p B hvcont hv
  let O := outerOpen B
  let M := max |B.lowerBound| |B.upperBound|
  have hMlo : |B.lowerBound| ≤ M := le_max_left _ _
  have hMhi : |B.upperBound| ≤ M := le_max_right _ _
  have hbound : ∀ y ∈ O, |F.fill k y| ≤ M := by
    intro y hy
    have hyC : y ∈ outerClosed B := subset_closure hy
    have hlo := F.lower_bound k y hyC
    have hhi := F.upper_bound k y hyC
    have hlo' : -M ≤ B.lowerBound := (abs_le.mp hMlo).1
    have hhi' : B.upperBound ≤ M := (abs_le.mp hMhi).2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hbase : PParabolic.IsWeakSupersolution p
      (gridCutDomain B k Finset.univ) (F.fill k) :=
    weak_on_grid_complement hn p B hvcont hv k M hbound
  have hOopen : IsOpen O := outerOpen_isOpen B
  have hOclosed : O ⊆ outerClosed B := subset_closure
  have hcont : ContinuousOn (F.fill k) O := (F.continuous k).mono hOclosed
  have hsuper : PParabolic.IsSuperparabolic p O (fun y => (F.fill k y : EReal)) := by
    exact (dyadic_fills_superparabolic_and_monotone hn p B hvcont hv).1 k
  let allCuts : Finset (GridCut n k) := Finset.univ
  have hfinish : ∀ E : Finset (GridCut n k),
      PParabolic.IsWeakSupersolution p (gridCutDomain B k E) (F.fill k) →
      PParabolic.IsWeakSupersolution p O (F.fill k) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
        intro hE
        simpa [gridCutDomain, gridCutUnion] using hE
    | @insert c E hc ih =>
        intro hE
        let V := gridCutDomain B k E
        let r := gridCutCoordinate B k c
        have hVopen : IsOpen V := grid_cut_domain_open B k E
        have hVsubO : V ⊆ O := by
          intro y hy
          exact (grid_cut_domain_mem_iff B k E).mp hy |>.1
        have hcontV : ContinuousOn (F.fill k) V := hcont.mono hVsubO
        have hsuperV : PParabolic.IsSuperparabolic p V
            (fun y => (F.fill k y : EReal)) :=
          PParabolic.GeneralReference.superparabolic_real_restrict hVsubO hsuper
        have hboundV : ∀ y ∈ V, |F.fill k y| ≤ M := fun y hy =>
          hbound y (hVsubO hy)
        have hleftSubset : V ∩ {y | y.1 c.1.1 < r} ⊆
            gridCutDomain B k (insert c E) := by
          simpa [V, r, Finset.erase_insert, hc] using
            grid_cut_domain_left_subset B k (insert c E) c
        have hrightSubset : V ∩ {y | r < y.1 c.1.1} ⊆
            gridCutDomain B k (insert c E) := by
          simpa [V, r, Finset.erase_insert, hc] using
            grid_cut_domain_right_subset B k (insert c E) c
        have hcoordLeftOpen : IsOpen {y : PParabolic.Space n × ℝ |
            y.1 c.1.1 < r} :=
          isOpen_lt ((continuous_apply c.1.1).comp continuous_fst) continuous_const
        have hcoordRightOpen : IsOpen {y : PParabolic.Space n × ℝ |
            r < y.1 c.1.1} :=
          isOpen_lt continuous_const ((continuous_apply c.1.1).comp continuous_fst)
        have hprevOpen : IsOpen (gridCutDomain B k (insert c E)) :=
          grid_cut_domain_open B k (insert c E)
        have hleft : PParabolic.IsWeakSupersolution p
            (V ∩ {y | y.1 c.1.1 < r}) (F.fill k) :=
          PParabolic.IsWeakSupersolution.restrict_open p
            (gridCutDomain B k (insert c E)) (V ∩ {y | y.1 c.1.1 < r})
            hprevOpen (hVopen.inter hcoordLeftOpen) hleftSubset (F.fill k) hE
        have hright : PParabolic.IsWeakSupersolution p
            (V ∩ {y | r < y.1 c.1.1}) (F.fill k) :=
          PParabolic.IsWeakSupersolution.restrict_open p
            (gridCutDomain B k (insert c E)) (V ∩ {y | r < y.1 c.1.1})
            hprevOpen (hVopen.inter hcoordRightOpen) hrightSubset (F.fill k) hE
        have hglued : PParabolic.IsWeakSupersolution p V (F.fill k) :=
          weak_across_plane hn p hVopen (F.fill k) c.1.1 r M
            hcontV hsuperV hboundV hleft hright
        exact ih hglued
  exact hfinish allCuts hbase

/-- For each level, the
same dyadic fill is a weak supersolution on the full working box; the
existentially selected gradient is one coherent field for that whole fill.-/
theorem isWeakSupersolutionWith_of_dyadic_fills {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z)
    (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))) :
    let F := dyadicFillFamily hn p B hvcont hv
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∀ k, PParabolic.IsWeakSupersolutionWith p (outerOpen B)
        (F.fill k) (G k) := by
  classical
  dsimp only
  let F := dyadicFillFamily hn p B hvcont hv
  let O := outerOpen B
  have hOopen : IsOpen O := outerOpen_isOpen B
  have hweak : ∀ k, PParabolic.IsWeakSupersolution p O (F.fill k) := by
    intro k
    exact fill_weak_on_outer hn p B hvcont hv k
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k =>
    Classical.choose (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p O hOopen (F.fill k) |>.mp (hweak k))
  refine ⟨G, ?_⟩
  intro k
  exact Classical.choose_spec (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
    p O hOopen (F.fill k) |>.mp (hweak k))

end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
