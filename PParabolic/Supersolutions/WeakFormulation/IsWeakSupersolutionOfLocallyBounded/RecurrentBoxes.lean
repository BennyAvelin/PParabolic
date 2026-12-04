/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Encodable.Basic

import PParabolic.Equation.Weak.RawCoherentAdapters
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.MetricSpace.Thickening
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rational replacement boxes, their recurrent enumeration, and collars.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

open Set
open scoped Topology
open PParabolic.Analysis.Comparison

/-- The rational endpoint and lower-time data for a replacement box strictly inside a
fixed outer frame. Its top is always the frame’s common real `topTime`.
-/
structure RationalSubbox {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) where
  /-- rational lower spatial endpoints. -/
  spatialLo : Fin n → ℚ
  /-- rational upper spatial endpoints. -/
  spatialHi : Fin n → ℚ
  /-- rational replacement bottom time. -/
  bottom : ℚ
  /-- lower endpoints lie inside the outer box. -/
  spatialLo_inside : ∀ i, B.outerLo i < (spatialLo i : ℝ)
  /-- upper endpoints lie inside the outer box. -/
  spatialHi_inside : ∀ i, (spatialHi i : ℝ) < B.outerHi i
  /-- every coordinate interval has positive width. -/
  spatial_positive : ∀ i, (spatialLo i : ℝ) < (spatialHi i : ℝ)
  /-- the rational lower time is above the bottom. -/
  bottom_above_outer : B.bottomTime < (bottom : ℝ)
  /-- the rational lower time is below the common top. -/
  bottom_below_top : (bottom : ℝ) < B.topTime

/-- A fixed sequence of admissible rational replacement boxes. The recurrence field is
cofinal in the index: each admissible box appears after every prescribed index.
-/
structure RecurrentRationalBoxes {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) where
  /-- the one obstacle-independent box sequence. -/
  boxes : ℕ → RationalSubbox B
  /-- the admissible rational boxes are countable. -/
  countable : Countable (RationalSubbox B)
  /-- each admissible box recurs after every index. -/
  cofinal : ∀ Q N, ∃ k, N ≤ k ∧ boxes k = Q

/-- Every fixed outer frame admits at least one rational replacement box. -/
theorem rationalSubbox_nonempty {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) : Nonempty (RationalSubbox B) := by
  classical
  let mid : Fin n → ℚ := fun i => Classical.choose (exists_rat_btwn (B.outerPositiveWidth i))
  have hmid (i : Fin n) : B.outerLo i < (mid i : ℝ) ∧ (mid i : ℝ) < B.outerHi i :=
    Classical.choose_spec (exists_rat_btwn (B.outerPositiveWidth i))
  let lo : Fin n → ℚ := fun i => Classical.choose (exists_rat_btwn (hmid i).1)
  let hi : Fin n → ℚ := fun i => Classical.choose (exists_rat_btwn (hmid i).2)
  have hlo (i : Fin n) : B.outerLo i < (lo i : ℝ) ∧ (lo i : ℝ) < (mid i : ℝ) :=
    Classical.choose_spec (exists_rat_btwn (hmid i).1)
  have hhi (i : Fin n) : (mid i : ℝ) < (hi i : ℝ) ∧ (hi i : ℝ) < B.outerHi i :=
    Classical.choose_spec (exists_rat_btwn (hmid i).2)
  let s : ℚ := Classical.choose (exists_rat_btwn B.timePositive)
  have hs : B.bottomTime < (s : ℝ) ∧ (s : ℝ) < B.topTime :=
    Classical.choose_spec (exists_rat_btwn B.timePositive)
  exact ⟨⟨lo, hi, s, fun i => (hlo i).1, fun i => (hhi i).2,
    fun i => ((hlo i).2).trans (hhi i).1, hs.1, hs.2⟩⟩

/-- The rational subbox type for any fixed outer frame is countable. -/
theorem rationalSubbox_countable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) : Countable (RationalSubbox B) := by
  classical
  let endpoints : RationalSubbox B → (Fin n → ℚ) × (Fin n → ℚ) × ℚ :=
    fun Q => (Q.spatialLo, Q.spatialHi, Q.bottom)
  have hendpoints : Function.Injective endpoints := by
    intro Q R h
    cases Q with
    | mk qLo qHi qBottom qLoInside qHiInside qPositive qBottomAfter qBottomBefore =>
      cases R with
      | mk rLo rHi rBottom rLoInside rHiInside rPositive rBottomAfter rBottomBefore =>
        dsimp [endpoints] at h
        have hlo : qLo = rLo := congrArg Prod.fst h
        have hrest : (qHi, qBottom) = (rHi, rBottom) := congrArg Prod.snd h
        have hhi : qHi = rHi := congrArg Prod.fst hrest
        have hbottom : qBottom = rBottom := congrArg Prod.snd hrest
        cases hlo
        cases hhi
        cases hbottom
        rfl
  exact hendpoints.countable

/-- The countable rational replacement-box type is given an encoding for enumeration. -/
@[instance_reducible]
noncomputable def rationalSubboxEncodable {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) :
    Encodable (RationalSubbox B) := by
  letI c_d3_recurrent_box_countable : Countable (RationalSubbox B) :=
    rationalSubbox_countable B
  exact Encodable.ofCountable (RationalSubbox B)

/-- Decode the rational box code at the right coordinate of a pairing index, using one
valid box at malformed codes.
-/
noncomputable def rationalSubboxSequence {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) :
    ℕ → RationalSubbox B := by
  let e := rationalSubboxEncodable B
  let defaultBox := Classical.choice (rationalSubbox_nonempty B)
  exact fun k => (e.decode (Nat.unpair k).2).getD defaultBox


/-- For a fixed outer working frame, select once an obstacle-independent sequence of
rational spatial coordinate boxes and rational lower times, all strictly interior
to the frame and sharing its fixed real top. The type is countable, all widths are
positive, and every admissible box recurs after every index.
-/
noncomputable def recurrentRationalBoxes {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) :
    RecurrentRationalBoxes B := by
  let e := rationalSubboxEncodable B
  refine ⟨rationalSubboxSequence B,
    rationalSubbox_countable B, ?_⟩
  intro Q N
  refine ⟨Nat.pair N (e.encode Q), Nat.left_le_pair N (e.encode Q), ?_⟩
  change (e.decode (Nat.unpair (Nat.pair N (e.encode Q))).2).getD
    (Classical.choice (rationalSubbox_nonempty B)) = Q
  rw [Nat.unpair_pair]
  simp [e.encodek]


/-- (manuscript, “Superparabolic functions”): The open replacement box cut off at a
time strictly before the fixed frame top.
-/
def CollarReplacementBox {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (τ : ℝ) : Set (PParabolic.Space n × ℝ) :=
  comparisonBox (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ))
    (Q.bottom : ℝ) τ

/-- (manuscript, “Superparabolic functions”): The bottom and lateral faces of one
recurrent replacement, through the specified proper truncation time.
-/
def CollarReplacementFace {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (τ : ℝ) : Set (PParabolic.Space n × ℝ) :=
  comparisonBoundary (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ))
    (Q.bottom : ℝ) τ



private theorem closed_spatialBox_intro {n : ℕ} (a b x : PParabolic.Space n)
    (hab : ∀ i, a i < b i) (hx : ∀ i, a i ≤ x i ∧ x i ≤ b i) :
    x ∈ closure (spatialBox a b) := by
  rw [PParabolic.Analysis.Comparison.spatialBox_eq_pi, closure_pi_set]
  simp only [Set.mem_pi, mem_univ, true_implies]
  intro i
  rw [closure_Ioo (ne_of_lt (hab i))]
  exact hx i

private theorem spatialBox_isOpen {n : ℕ} (a b : PParabolic.Space n) : IsOpen (spatialBox a b) :=
  PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b

private theorem testBoundary_isCompact {n : ℕ} (a b : PParabolic.Space n)
    (s t : ℝ) (hst : s < t) : IsCompact (comparisonBoundary a b s t) := by
  have hbox : IsCompact (closure (comparisonBox a b s t)) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).prod
      (isCompact_Icc (a := s) (b := t))
  have hclosed : IsClosed (comparisonBoundary a b s t) := by
    change IsClosed ((closure (spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪
      (frontier (spatialBox a b) ×ˢ Icc s t))
    exact (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have hsub : comparisonBoundary a b s t ⊆ closure (comparisonBox a b s t) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    change (closure (spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪
      (frontier (spatialBox a b) ×ˢ Icc s t) ⊆
        closure (spatialBox a b) ×ˢ Icc s t
    apply union_subset
    · exact Set.prod_mono Subset.rfl (by
        intro y hy
        simp only [mem_singleton_iff] at hy
        subst y
        exact ⟨le_rfl, hst.le⟩)
    · exact Set.prod_mono frontier_subset_closure Subset.rfl
  exact hbox.of_isClosed_subset hclosed hsub

private theorem replacementFace_thickening {n : ℕ}
    (a b qLo qHi : PParabolic.Space n) (s qBottom τ t δ : ℝ)
    (hab : ∀ i, a i < b i) (_hst : s < t)
    (hLo : ∀ i, a i < qLo i ∧ qLo i - a i < δ)
    (hHi : ∀ i, qHi i < b i ∧ b i - qHi i < δ)
    (hBottom : s < qBottom ∧ qBottom - s < δ)
    (_hTrunc : qBottom ≤ τ) (hτ : τ < t)
    (y : PParabolic.Space n × ℝ)
    (hy : y ∈ comparisonBoundary qLo qHi qBottom τ) :
    y ∈ Metric.thickening δ (comparisonBoundary a b s t) := by
  rw [Metric.mem_thickening_iff]
  change y ∈ (closure (spatialBox qLo qHi) ×ˢ ({qBottom} : Set ℝ)) ∪
    (frontier (spatialBox qLo qHi) ×ˢ Icc qBottom τ) at hy
  rcases hy with hy | hy
  · let y₀ : PParabolic.Space n × ℝ := (y.1, s)
    change y.1 ∈ closure (spatialBox qLo qHi) ∧ y.2 = qBottom at hy
    have hysp : y.1 ∈ closure (spatialBox a b) := by
      have hsub : spatialBox qLo qHi ⊆ closure (spatialBox a b) := by
        intro x hx
        apply subset_closure
        intro i
        exact ⟨(hLo i).1.trans (hx i).1, (hx i).2.trans (hHi i).1⟩
      exact closure_minimal hsub isClosed_closure hy.1
    have hy₀ : y₀ ∈ comparisonBoundary a b s t := by
      change y₀ ∈ (closure (spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪ _
      exact Or.inl ⟨hysp, by simp [y₀]⟩
    have htime : dist y.2 s < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by rw [hy.2]; linarith [hBottom.1])]
      rw [hy.2]
      exact hBottom.2
    have hdist : dist y y₀ < δ := by
      rw [Prod.dist_eq]
      simpa [y₀] using htime
    exact ⟨y₀, hy₀, hdist⟩
  · change y.1 ∈ frontier (spatialBox qLo qHi) ∧ y.2 ∈ Icc qBottom τ at hy
    rcases hy with ⟨hyfront, hytime⟩
    change y.1 ∈ closure (spatialBox qLo qHi) \ interior (spatialBox qLo qHi) at hyfront
    rcases hyfront with ⟨hyclosure, hynotInterior⟩
    have hOpenQ := spatialBox_isOpen qLo qHi
    have hynot : y.1 ∉ spatialBox qLo qHi := by
      intro h
      exact hynotInterior (by rw [hOpenQ.interior_eq]; exact h)
    obtain ⟨i, hcoord⟩ : ∃ i, ¬ (qLo i < y.1 i ∧ y.1 i < qHi i) := by
      by_contra h
      push Not at h
      exact hynot h
    have hclosedQ := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds qLo qHi hyclosure
    rcases not_and_or.mp hcoord with hlo | hhi
    · have hEq : y.1 i = qLo i := le_antisymm (not_lt.mp hlo) (hclosedQ i).1
      let x : PParabolic.Space n := Function.update y.1 i (a i)
      have hxclosed : ∀ j, a j ≤ x j ∧ x j ≤ b j := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa [x] using (show a i ≤ a i ∧ a i ≤ b i from ⟨le_rfl, (hab i).le⟩)
        · have hxj : x j = y.1 j := by simp [x, hji]
          rw [hxj]
          exact ⟨(hLo j).1.le.trans (hclosedQ j).1,
            (hclosedQ j).2.trans (hHi j).1.le⟩
      have hxfront : x ∈ frontier (spatialBox a b) := by
        have hxclosure := closed_spatialBox_intro a b x hab hxclosed
        have hxnot : x ∉ spatialBox a b := by
          intro hx
          have hi := (hx i).1
          simp [x] at hi
        rw [frontier, (spatialBox_isOpen a b).interior_eq]
        exact ⟨hxclosure, hxnot⟩
      let y₀ : PParabolic.Space n × ℝ := (x, y.2)
      have hy₀ : y₀ ∈ comparisonBoundary a b s t := by
        change y₀ ∈ (closure (spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪
          (frontier (spatialBox a b) ×ˢ Icc s t)
        exact Or.inr ⟨hxfront, ⟨le_trans hBottom.1.le hytime.1,
          le_trans hytime.2 hτ.le⟩⟩
      have hnormAt : ‖(y.1 - x) i‖ = qLo i - a i := by
        rw [Real.norm_eq_abs, Pi.sub_apply]
        simp only [x, Function.update_self]
        rw [hEq, abs_of_nonneg (sub_nonneg.mpr (hLo i).1.le)]
      have hnorm : ‖y.1 - x‖ ≤ qLo i - a i := by
        apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hLo i).1.le)).2
        intro j
        by_cases hji : j = i
        · subst j
          rw [hnormAt]
        · have hxj : x j = y.1 j := by simp [x, hji]
          change ‖y.1 j - x j‖ ≤ qLo i - a i
          rw [hxj]
          simp only [sub_self, norm_zero]
          exact sub_nonneg.mpr (hLo i).1.le
      have hspace : dist y.1 x < δ := by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt hnorm (hLo i).2
      have hdist : dist y y₀ < δ := by
        rw [Prod.dist_eq]
        simpa [y₀] using hspace
      exact ⟨y₀, hy₀, hdist⟩
    · have hEq : y.1 i = qHi i := le_antisymm (hclosedQ i).2 (not_lt.mp hhi)
      let x : PParabolic.Space n := Function.update y.1 i (b i)
      have hxclosed : ∀ j, a j ≤ x j ∧ x j ≤ b j := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa [x] using (show a i ≤ b i ∧ b i ≤ b i from ⟨(hab i).le, le_rfl⟩)
        · have hxj : x j = y.1 j := by simp [x, hji]
          rw [hxj]
          exact ⟨(hLo j).1.le.trans (hclosedQ j).1,
            (hclosedQ j).2.trans (hHi j).1.le⟩
      have hxfront : x ∈ frontier (spatialBox a b) := by
        have hxclosure := closed_spatialBox_intro a b x hab hxclosed
        have hxnot : x ∉ spatialBox a b := by
          intro hx
          have hi := (hx i).2
          simp [x] at hi
        rw [frontier, (spatialBox_isOpen a b).interior_eq]
        exact ⟨hxclosure, hxnot⟩
      let y₀ : PParabolic.Space n × ℝ := (x, y.2)
      have hy₀ : y₀ ∈ comparisonBoundary a b s t := by
        change y₀ ∈ (closure (spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪
          (frontier (spatialBox a b) ×ˢ Icc s t)
        exact Or.inr ⟨hxfront, ⟨le_trans hBottom.1.le hytime.1,
          le_trans hytime.2 hτ.le⟩⟩
      have hnormAt : ‖(y.1 - x) i‖ = b i - qHi i := by
        rw [Real.norm_eq_abs, Pi.sub_apply]
        simp only [x, Function.update_self]
        rw [hEq, abs_of_nonpos (sub_nonpos.mpr (hHi i).1.le)]
        ring
      have hnorm : ‖y.1 - x‖ ≤ b i - qHi i := by
        apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hHi i).1.le)).2
        intro j
        by_cases hji : j = i
        · subst j
          rw [hnormAt]
        · have hxj : x j = y.1 j := by simp [x, hji]
          change ‖y.1 j - x j‖ ≤ b i - qHi i
          rw [hxj]
          simp only [sub_self, norm_zero]
          exact sub_nonneg.mpr (hHi i).1.le
      have hspace : dist y.1 x < δ := by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt hnorm (hHi i).2
      have hdist : dist y y₀ < δ := by
        rw [Prod.dist_eq]
        simpa [y₀] using hspace
      exact ⟨y₀, hy₀, hdist⟩

private theorem replacementFace_testClosure {n : ℕ}
    (a b qLo qHi : PParabolic.Space n) (s qBottom τ t : ℝ)
    (hLo : ∀ i, a i < qLo i) (hHi : ∀ i, qHi i < b i)
    (hBottom : s < qBottom) (hTrunc : qBottom ≤ τ) (hτ : τ < t)
    (y : PParabolic.Space n × ℝ)
    (hy : y ∈ comparisonBoundary qLo qHi qBottom τ) :
    y ∈ closure (comparisonBox a b s t) := by
  have hst : s < t := (hBottom.trans_le hTrunc).trans hτ
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
  have hclosureSubset : closure (spatialBox qLo qHi) ⊆ spatialBox a b := by
    intro x hx
    have hcoords := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds qLo qHi hx
    intro i
    exact ⟨(hLo i).trans_le (hcoords i).1, (hcoords i).2.trans_lt (hHi i)⟩
  change y ∈ (closure (spatialBox qLo qHi) ×ˢ ({qBottom} : Set ℝ)) ∪
    (frontier (spatialBox qLo qHi) ×ˢ Icc qBottom τ) at hy
  rcases hy with hy | hy
  · change y.1 ∈ closure (spatialBox qLo qHi) ∧ y.2 = qBottom at hy
    refine ⟨subset_closure (hclosureSubset hy.1), ?_⟩
    rw [hy.2]
    exact ⟨hBottom.le, hTrunc.trans hτ.le⟩
  · change y.1 ∈ frontier (spatialBox qLo qHi) ∧ y.2 ∈ Icc qBottom τ at hy
    rcases hy with ⟨hyfront, hytime⟩
    exact ⟨subset_closure (hclosureSubset (frontier_subset_closure hyfront)),
      ⟨le_trans hBottom.le hytime.1, le_trans hytime.2 hτ.le⟩⟩


private theorem selectForNeighborhood {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (Nhood : Set (PParabolic.Space n × ℝ)) (hNopen : IsOpen Nhood)
    (_hNcompact : IsCompact (closure Nhood))
    (hNouter : closure Nhood ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
    (x : PParabolic.Space n × ℝ) (hx : x ∈ Nhood) :
    ∃ (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (τ : ℝ)
      (Wsmall Wlarge : Set (PParabolic.Space n × ℝ)),
      IsOpen Wsmall ∧ IsOpen Wlarge ∧ x ∈ Wsmall ∧
      Wsmall ⊆ CollarReplacementBox Q τ ∧
      CollarReplacementBox Q τ ⊆ Wlarge ∧ Wlarge ⊆ Nhood ∧
      τ < B.topTime ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ S.boxes k = Q := by
  have hxOuter : x ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := hNouter (subset_closure hx)
  change (∀ i, B.outerLo i < x.1 i ∧ x.1 i < B.outerHi i) ∧
    B.bottomTime < x.2 ∧ x.2 < B.topTime at hxOuter
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hNopen.mem_nhds hx)
  let qLo : Fin n → ℚ := fun i => Classical.choose (exists_rat_btwn (show
    max (B.outerLo i) (x.1 i - ε / 4) < x.1 i by
      rw [max_lt_iff]
      exact ⟨(hxOuter.1 i).1, by linarith [hε]⟩))
  let qHi : Fin n → ℚ := fun i => Classical.choose (exists_rat_btwn (show
    x.1 i < min (B.outerHi i) (x.1 i + ε / 4) by
      rw [lt_min_iff]
      exact ⟨(hxOuter.1 i).2, by linarith [hε]⟩))
  let qBottom : ℚ := Classical.choose (exists_rat_btwn (show
    max B.bottomTime (x.2 - ε / 4) < x.2 by
      rw [max_lt_iff]
      exact ⟨hxOuter.2.1, by linarith [hε]⟩))
  have hqLo (i : Fin n) : max (B.outerLo i) (x.1 i - ε / 4) < (qLo i : ℝ) ∧
      (qLo i : ℝ) < x.1 i :=
    Classical.choose_spec (exists_rat_btwn (show
      max (B.outerLo i) (x.1 i - ε / 4) < x.1 i by
        rw [max_lt_iff]
        exact ⟨(hxOuter.1 i).1, by linarith [hε]⟩))
  have hqHi (i : Fin n) : x.1 i < (qHi i : ℝ) ∧
      (qHi i : ℝ) < min (B.outerHi i) (x.1 i + ε / 4) :=
    Classical.choose_spec (exists_rat_btwn (show
      x.1 i < min (B.outerHi i) (x.1 i + ε / 4) by
        rw [lt_min_iff]
        exact ⟨(hxOuter.1 i).2, by linarith [hε]⟩))
  have hqBottom : max B.bottomTime (x.2 - ε / 4) < (qBottom : ℝ) ∧
      (qBottom : ℝ) < x.2 :=
    Classical.choose_spec (exists_rat_btwn (show
      max B.bottomTime (x.2 - ε / 4) < x.2 by
        rw [max_lt_iff]
        exact ⟨hxOuter.2.1, by linarith [hε]⟩))
  let τ : ℝ := x.2 + min (ε / 4) ((B.topTime - x.2) / 2)
  have hτpos : 0 < min (ε / 4) ((B.topTime - x.2) / 2) := by
    apply lt_min
    · positivity
    · linarith [hxOuter.2.2]
  have hxτ : x.2 < τ := by dsimp [τ]; linarith
  have hτtop : τ < B.topTime := by
    dsimp [τ]
    have hmin : min (ε / 4) ((B.topTime - x.2) / 2) < B.topTime - x.2 :=
      min_lt_of_right_lt (by linarith [hxOuter.2.2])
    linarith
  have hτeps : τ ≤ x.2 + ε / 4 := by
    dsimp [τ]
    linarith [min_le_left (ε / 4) ((B.topTime - x.2) / 2)]
  let Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B := {
    spatialLo := qLo
    spatialHi := qHi
    bottom := qBottom
    spatialLo_inside := fun i => by
      exact lt_of_le_of_lt (le_max_left (B.outerLo i) (x.1 i - ε / 4)) (hqLo i).1
    spatialHi_inside := fun i => by
      exact lt_of_lt_of_le (hqHi i).2 (min_le_left (B.outerHi i) (x.1 i + ε / 4))
    spatial_positive := fun i => (hqLo i).2.trans (hqHi i).1
    bottom_above_outer := lt_of_le_of_lt
      (le_max_left B.bottomTime (x.2 - ε / 4)) hqBottom.1
    bottom_below_top := by
      have hqt : (qBottom : ℝ) < x.2 := hqBottom.2
      exact hqt.trans hxOuter.2.2
  }
  let Wlarge : Set (PParabolic.Space n × ℝ) := Metric.ball x (ε / 2)
  let Wsmall : Set (PParabolic.Space n × ℝ) := comparisonBox
    (fun i => (((qLo i : ℝ) + x.1 i) / 2))
    (fun i => ((x.1 i + (qHi i : ℝ)) / 2))
    (((qBottom : ℝ) + x.2) / 2) ((x.2 + τ) / 2)
  have hWlargeOpen : IsOpen Wlarge := by
    exact Metric.isOpen_ball
  have hWsmallOpen : IsOpen Wsmall := by
    change IsOpen (spatialBox _ _ ×ˢ Ioo _ _)
    exact (spatialBox_isOpen _ _).prod isOpen_Ioo
  have hxSmall : x ∈ Wsmall := by
    change (∀ i, ((qLo i : ℝ) + x.1 i) / 2 < x.1 i ∧
      x.1 i < (x.1 i + (qHi i : ℝ)) / 2) ∧
      ((qBottom : ℝ) + x.2) / 2 < x.2 ∧ x.2 < (x.2 + τ) / 2
    constructor
    · intro i
      exact ⟨by linarith [hqLo i], by linarith [hqHi i]⟩
    · exact ⟨by linarith [hqBottom.2], by linarith [hxτ]⟩
  have hsmallSub : Wsmall ⊆ CollarReplacementBox Q τ := by
    intro y hy
    change (∀ i, (qLo i : ℝ) < y.1 i ∧ y.1 i < (qHi i : ℝ)) ∧
      (qBottom : ℝ) < y.2 ∧ y.2 < τ
    change (∀ i, ((qLo i : ℝ) + x.1 i) / 2 < y.1 i ∧
      y.1 i < (x.1 i + (qHi i : ℝ)) / 2) ∧
      ((qBottom : ℝ) + x.2) / 2 < y.2 ∧ y.2 < (x.2 + τ) / 2 at hy
    refine ⟨?_, ?_⟩
    · intro i
      have hi := hy.1 i
      constructor
      · exact (by linarith [hqLo i, hi.1] : (qLo i : ℝ) < y.1 i)
      · exact (by linarith [hqHi i, hi.2] : y.1 i < (qHi i : ℝ))
    · constructor
      · linarith [hqBottom.2, hy.2.1]
      · linarith [hxτ, hy.2.2]
  have hlargeBox : CollarReplacementBox Q τ ⊆ Wlarge := by
    intro y hy
    change (∀ i, (qLo i : ℝ) < y.1 i ∧ y.1 i < (qHi i : ℝ)) ∧
      (qBottom : ℝ) < y.2 ∧ y.2 < τ at hy
    have hspace : dist y.1 x.1 ≤ ε / 4 := by
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 4)).2
      intro i
      have hi := hy.1 i
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
      exact ⟨by
        have hlow : x.1 i - ε / 4 < (qLo i : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) (hqLo i).1
        linarith,
        by
        have hhigh : (qHi i : ℝ) < x.1 i + ε / 4 :=
          lt_of_lt_of_le (hqHi i).2 (min_le_right _ _)
        linarith⟩
    have htime : dist y.2 x.2 ≤ ε / 4 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by
        have hlow : x.2 - ε / 4 < (qBottom : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hqBottom.1
        linarith [hy.2.1],
        by linarith [hy.2.2, hτeps]⟩
    have hdist : dist y x ≤ ε / 4 := by
      rw [Prod.dist_eq]
      exact max_le hspace htime
    have hyballHalf : y ∈ Metric.ball x (ε / 2) := by
      change dist y x < ε / 2
      exact lt_of_le_of_lt hdist (by linarith [hε])
    exact hyballHalf
  have hlargeSub : Wlarge ⊆ Nhood := by
    exact (Metric.ball_subset_ball (by linarith [hε])).trans hball
  refine ⟨Q, τ, Wsmall, Wlarge, hWsmallOpen, hWlargeOpen, hxSmall,
    hsmallSub, hlargeBox, hlargeSub, hτtop, ?_⟩
  intro N
  obtain ⟨k, hNk, hk⟩ := S.cofinal Q N
  exact ⟨k, hNk, hk⟩


private theorem selectForCollar {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (a b : PParabolic.Space n) (s t : ℝ)
    (hab : ∀ i, a i < b i) (hst : s < t)
    (hspaceInterior : ∀ i, B.outerLo i < a i ∧ b i < B.outerHi i)
    (htimeInterior : B.bottomTime < s ∧ t < B.topTime)
    (C : Set (PParabolic.Space n × ℝ)) (hCopen : IsOpen C)
    (hbdry : comparisonBoundary a b s t ⊆ C)
    (x : PParabolic.Space n × ℝ) (hx : x ∈ comparisonBox a b s t)
    (_hxoff : x ∉ C) (τ : ℝ) (hxτ : x.2 < τ) (hτt : τ < t) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ x ∈ CollarReplacementBox (S.boxes k) τ ∧
      CollarReplacementFace (S.boxes k) τ ⊆ closure (comparisonBox a b s t) ∧
      CollarReplacementFace (S.boxes k) τ ⊆ C := by
  have hxCoords : ∀ i, a i < x.1 i ∧ x.1 i < b i := hx.1
  have hxTime : s < x.2 ∧ x.2 < t := hx.2
  have hboundaryCompact := testBoundary_isCompact a b s t hst
  obtain ⟨δ, hδ, hδC⟩ := hboundaryCompact.exists_thickening_subset_open hCopen hbdry
  let qLo : Fin n → ℚ := fun i => Classical.choose (exists_rat_btwn (show
    a i < a i + min (δ / 4) ((x.1 i - a i) / 2) by
      have hposδ : 0 < δ / 4 := by positivity
      have hposx : 0 < (x.1 i - a i) / 2 := by linarith [(hxCoords i).1]
      have hpos : 0 < min (δ / 4) ((x.1 i - a i) / 2) := lt_min hposδ hposx
      linarith))
  let qHi : Fin n → ℚ := fun i => Classical.choose (exists_rat_btwn (show
    b i - min (δ / 4) ((b i - x.1 i) / 2) < b i by
      have hposδ : 0 < δ / 4 := by positivity
      have hposx : 0 < (b i - x.1 i) / 2 := by linarith [(hxCoords i).2]
      have hpos : 0 < min (δ / 4) ((b i - x.1 i) / 2) := lt_min hposδ hposx
      linarith))
  let qBottom : ℚ := Classical.choose (exists_rat_btwn (show
    s < s + min (δ / 4) ((x.2 - s) / 2) by
      have hposδ : 0 < δ / 4 := by positivity
      have hposx : 0 < (x.2 - s) / 2 := by linarith [hxTime.1]
      have hpos : 0 < min (δ / 4) ((x.2 - s) / 2) := lt_min hposδ hposx
      linarith))
  have hqLo (i : Fin n) : a i < (qLo i : ℝ) ∧
      (qLo i : ℝ) < a i + min (δ / 4) ((x.1 i - a i) / 2) :=
    Classical.choose_spec (exists_rat_btwn (show
      a i < a i + min (δ / 4) ((x.1 i - a i) / 2) by
        have hposδ : 0 < δ / 4 := by positivity
        have hposx : 0 < (x.1 i - a i) / 2 := by linarith [(hxCoords i).1]
        have hpos : 0 < min (δ / 4) ((x.1 i - a i) / 2) := lt_min hposδ hposx
        linarith))
  have hqHi (i : Fin n) : b i - min (δ / 4) ((b i - x.1 i) / 2) < (qHi i : ℝ) ∧
      (qHi i : ℝ) < b i :=
    Classical.choose_spec (exists_rat_btwn (show
      b i - min (δ / 4) ((b i - x.1 i) / 2) < b i by
        have hposδ : 0 < δ / 4 := by positivity
        have hposx : 0 < (b i - x.1 i) / 2 := by linarith [(hxCoords i).2]
        have hpos : 0 < min (δ / 4) ((b i - x.1 i) / 2) := lt_min hposδ hposx
        linarith))
  have hqBottom : s < (qBottom : ℝ) ∧
      (qBottom : ℝ) < s + min (δ / 4) ((x.2 - s) / 2) :=
    Classical.choose_spec (exists_rat_btwn (show
      s < s + min (δ / 4) ((x.2 - s) / 2) by
        have hposδ : 0 < δ / 4 := by positivity
        have hposx : 0 < (x.2 - s) / 2 := by linarith [hxTime.1]
        have hpos : 0 < min (δ / 4) ((x.2 - s) / 2) := lt_min hposδ hposx
        linarith))
  have hqLoPoint (i : Fin n) : (qLo i : ℝ) < x.1 i := by
    have hmin : min (δ / 4) ((x.1 i - a i) / 2) < x.1 i - a i := by
      exact min_lt_of_right_lt (by linarith [(hxCoords i).1])
    linarith [hqLo i]
  have hqHiPoint (i : Fin n) : x.1 i < (qHi i : ℝ) := by
    have hmin : min (δ / 4) ((b i - x.1 i) / 2) < b i - x.1 i := by
      exact min_lt_of_right_lt (by linarith [(hxCoords i).2])
    linarith [hqHi i]
  let Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B := {
    spatialLo := qLo
    spatialHi := qHi
    bottom := qBottom
    spatialLo_inside := fun i => (hspaceInterior i).1.trans (hqLo i).1
    spatialHi_inside := fun i => (hqHi i).2.trans (hspaceInterior i).2
    spatial_positive := fun i => (hqLoPoint i).trans (hqHiPoint i)
    bottom_above_outer := by exact htimeInterior.1.trans hqBottom.1
    bottom_below_top := by
      have hqbelow : (qBottom : ℝ) < x.2 := by
        have hmin : min (δ / 4) ((x.2 - s) / 2) < x.2 - s := by
          exact min_lt_of_right_lt (by linarith [hxTime.1])
        linarith [hqBottom]
      exact hqbelow.trans (hxTime.2.trans htimeInterior.2)
  }
  let qLoR : PParabolic.Space n := fun i => (qLo i : ℝ)
  let qHiR : PParabolic.Space n := fun i => (qHi i : ℝ)
  have hqBottomPoint : (qBottom : ℝ) < x.2 := by
    have hmin : min (δ / 4) ((x.2 - s) / 2) < x.2 - s := by
      exact min_lt_of_right_lt (by linarith [hxTime.1])
    linarith [hqBottom.2]
  have hfaceClosure : CollarReplacementFace Q τ ⊆ closure (comparisonBox a b s t) := by
    intro y hy
    change y ∈ comparisonBoundary qLoR qHiR (qBottom : ℝ) τ at hy
    exact replacementFace_testClosure a b qLoR qHiR s (qBottom : ℝ) τ t
      (fun i => (hqLo i).1) (fun i => (hqHi i).2) hqBottom.1
      (le_of_lt (hqBottomPoint.trans hxτ))
      hτt y hy
  have hfaceThick : CollarReplacementFace Q τ ⊆
      Metric.thickening δ (comparisonBoundary a b s t) := by
    intro y hy
    change y ∈ comparisonBoundary qLoR qHiR (qBottom : ℝ) τ at hy
    apply replacementFace_thickening a b qLoR qHiR s (qBottom : ℝ) τ t δ hab hst
    · intro i
      refine ⟨(hqLo i).1, ?_⟩
      have hmin : min (δ / 4) ((x.1 i - a i) / 2) < δ := by
        calc
          min (δ / 4) ((x.1 i - a i) / 2) ≤ δ / 4 := min_le_left _ _
          _ < δ := by linarith [hδ]
      linarith [hqLo i]
    · intro i
      refine ⟨(hqHi i).2, ?_⟩
      have hmin : min (δ / 4) ((b i - x.1 i) / 2) < δ := by
        calc
          min (δ / 4) ((b i - x.1 i) / 2) ≤ δ / 4 := min_le_left _ _
          _ < δ := by linarith [hδ]
      linarith [hqHi i]
    · refine ⟨hqBottom.1, ?_⟩
      have hmin : min (δ / 4) ((x.2 - s) / 2) < δ := by
        calc
          min (δ / 4) ((x.2 - s) / 2) ≤ δ / 4 := min_le_left _ _
          _ < δ := by linarith [hδ]
      linarith [hqBottom]
    · have hqbelow : (qBottom : ℝ) < x.2 := by
        have hmin : min (δ / 4) ((x.2 - s) / 2) < x.2 - s := by
          exact min_lt_of_right_lt (by linarith [hxTime.1])
        linarith [hqBottom]
      exact le_of_lt (hqbelow.trans hxτ)
    · exact hτt
    · exact hy
  have hface : CollarReplacementFace Q τ ⊆ C := hfaceThick.trans hδC
  have hxQ : x ∈ CollarReplacementBox Q τ := by
    change (∀ i, (qLo i : ℝ) < x.1 i ∧ x.1 i < (qHi i : ℝ)) ∧
      (qBottom : ℝ) < x.2 ∧ x.2 < τ
    exact ⟨fun i => ⟨hqLoPoint i, hqHiPoint i⟩,
      ⟨by
        have hqbelow : (qBottom : ℝ) < x.2 := by
          have hmin : min (δ / 4) ((x.2 - s) / 2) < x.2 - s := by
            exact min_lt_of_right_lt (by linarith [hxTime.1])
          linarith [hqBottom]
        exact hqbelow, hxτ⟩⟩
  obtain ⟨k, hNk, hk⟩ := S.cofinal Q N
  refine ⟨k, hNk, ?_, ?_, ?_⟩
  · simpa only [hk] using hxQ
  · simpa only [hk] using hfaceClosure
  · simpa only [hk] using hface


/-- (manuscript, “Superparabolic functions”): Every compactly contained local
box admits arbitrarily late recurrent replacement collars with the required
boundary control.
-/
theorem exists_recurrent_replacement_collar {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B) :
    (∀ (a b : PParabolic.Space n) (s t : ℝ),
      (∀ i, a i < b i) → s < t →
      (∀ i, B.outerLo i < a i ∧ b i < B.outerHi i) →
      B.bottomTime < s ∧ t < B.topTime →
      ∀ (C : Set (PParabolic.Space n × ℝ)), IsOpen C →
      comparisonBoundary a b s t ⊆ C →
      ∀ (x : PParabolic.Space n × ℝ), x ∈ comparisonBox a b s t → x ∉ C →
      ∀ τ : ℝ, x.2 < τ → τ < t →
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
        x ∈ CollarReplacementBox (S.boxes k) τ ∧
        CollarReplacementFace (S.boxes k) τ ⊆ closure (comparisonBox a b s t) ∧
        CollarReplacementFace (S.boxes k) τ ⊆ C) ∧
    (∀ (Nhood : Set (PParabolic.Space n × ℝ)), IsOpen Nhood →
      IsCompact (closure Nhood) → closure Nhood ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B →
      ∀ x : PParabolic.Space n × ℝ, x ∈ Nhood →
      ∃ (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (τ : ℝ)
        (Wsmall Wlarge : Set (PParabolic.Space n × ℝ)),
        IsOpen Wsmall ∧ IsOpen Wlarge ∧ x ∈ Wsmall ∧
        Wsmall ⊆ CollarReplacementBox Q τ ∧
        CollarReplacementBox Q τ ⊆ Wlarge ∧ Wlarge ⊆ Nhood ∧
        τ < B.topTime ∧
        ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ S.boxes k = Q) := by
  constructor
  · intro a b s t hab hst hspace htime C hCopen hbdry x hx hxoff τ hxτ hτt N
    obtain ⟨k, hNk, hxQ, hfaceClosure, hface⟩ :=
      selectForCollar S a b s t hab hst hspace htime C hCopen hbdry
        x hx hxoff τ hxτ hτt N
    exact ⟨k, hNk, hxQ, hfaceClosure, hface⟩
  · intro Nhood hNopen hNcompact hNouter x hx
    exact selectForNeighborhood S Nhood hNopen hNcompact hNouter x hx


end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
