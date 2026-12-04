/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.ReplacementIteration
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.RecurrentBoxes
import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.MinorantAndCollar
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Supersolutions.Comparison.ClosedTopPasting
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Equation.Weak.RawEnergyAdapters
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Regularity.Continuity.FixedTopFull
import PParabolic.Regularity.Continuity.General.RegularityAssembly
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison and continuity of the iterate limit

Proof-specific estimates and assembly for the recurrent obstacle replacement
limit in the locally bounded supersolution argument. The leaf also proves
interior continuity and off-obstacle homogeneity of the iterate limit.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Internal.TierD

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_spatial_closure_inside {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) :
    closure (Analysis.Comparison.spatialBox
      (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ))) ⊆
        Analysis.Comparison.spatialBox B.outerLo B.outerHi := by
  intro x hx i
  let lo : PParabolic.Space n := fun j => (Q.spatialLo j : ℝ)
  let hi : PParabolic.Space n := fun j => (Q.spatialHi j : ℝ)
  have hcoord : x i ∈ Icc (lo i) (hi i) := by
    have hsub : Analysis.Comparison.spatialBox lo hi ⊆
        {y : PParabolic.Space n | y i ∈ Icc (lo i) (hi i)} := by
      intro y hy
      exact ⟨(hy i).1.le, (hy i).2.le⟩
    have hclosed : IsClosed {y : PParabolic.Space n | y i ∈ Icc (lo i) (hi i)} :=
      isClosed_Icc.preimage (continuous_apply i)
    exact closure_minimal hsub hclosed hx
  exact ⟨lt_of_lt_of_le (Q.spatialLo_inside i) hcoord.1,
    lt_of_le_of_lt hcoord.2 (Q.spatialHi_inside i)⟩

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_truncation_closure_inside {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) {τ : ℝ}
    (hsτ : (Q.bottom : ℝ) < τ) (hτT : τ < B.topTime) :
    closure (Analysis.Comparison.comparisonBox
      (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ))
      (Q.bottom : ℝ) τ) ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure _ _ hsτ]
  change closure (Analysis.Comparison.spatialBox
      (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ))) ×ˢ
        Icc (Q.bottom : ℝ) τ ⊆
      Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ Ioo B.bottomTime B.topTime
  intro y hy
  change y.1 ∈ closure (Analysis.Comparison.spatialBox
      (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ))) ∧
    y.2 ∈ Icc (Q.bottom : ℝ) τ at hy
  change y.1 ∈ Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
    y.2 ∈ Ioo B.bottomTime B.topTime
  exact ⟨PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_spatial_closure_inside B Q hy.1,
    lt_of_lt_of_le Q.bottom_above_outer hy.2.1,
    lt_of_le_of_lt hy.2.2 hτT⟩

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_boundary_subset_truncated_closure {n : ℕ}
    (lo hi : PParabolic.Space n) {s τ : ℝ} (hsτ : s < τ) :
    Analysis.Comparison.comparisonBoundary lo hi s τ ⊆
      closure (Analysis.Comparison.comparisonBox lo hi s τ) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hsτ]
  change (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {s} ∪
      frontier (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s τ) ⊆
    closure (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s τ
  apply union_subset
  · exact Set.prod_mono Subset.rfl (by
      intro t ht
      simp only [mem_singleton_iff] at ht
      subst t
      exact ⟨le_rfl, hsτ.le⟩)
  · exact Set.prod_mono frontier_subset_closure Subset.rfl

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_boundary_subset_full_boundary {n : ℕ}
    (lo hi : PParabolic.Space n) {s τ T : ℝ} (hτT : τ < T) :
    Analysis.Comparison.comparisonBoundary lo hi s τ ⊆
      Analysis.Comparison.comparisonBoundary lo hi s T := by
  change (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {s} ∪
      frontier (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s τ) ⊆
    (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {s} ∪
      frontier (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T)
  intro y hy
  rcases hy with hy | hy
  · exact Or.inl hy
  · exact Or.inr (Set.prod_mono Subset.rfl (Icc_subset_Icc_right hτT.le) hy)

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_iterates {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B))
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S ψ hψ)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsSuperparabolic p (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
      (fun y => (w y : EReal)))
    (hψw : ∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B, ψ y ≤ w y) :
    ∀ k y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B →
      ψ y ≤ I.iterates k y ∧ I.iterates k y ≤ w y := by
  classical
  let lo : ℕ → PParabolic.Space n := fun k i => (S.boxes k).spatialLo i
  let hi : ℕ → PParabolic.Space n := fun k i => (S.boxes k).spatialHi i
  let s : ℕ → ℝ := fun k => (S.boxes k).bottom
  have hclosedInside (k : ℕ) {τ : ℝ}
      (hsτ : s k < τ) (hτT : τ < B.topTime) :
      closure (Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) τ) ⊆
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
    exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_truncation_closure_inside B (S.boxes k) hsτ hτT
  have hbound : ∀ k y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B →
      ψ y ≤ I.iterates k y ∧ I.iterates k y ≤ w y := by
    intro k
    induction k with
    | zero =>
        intro y hy
        rw [I.iterates_zero]
        exact ⟨le_rfl, hψw y (subset_closure hy)⟩
    | succ k ih =>
        intro y hy
        have hprev := ih y hy
        have hrec := I.iterates_succ k y
        by_cases hactive : y.1 ∈ Analysis.Comparison.spatialBox (lo k) (hi k) ∧
            y.2 ∈ Ioc (s k) B.topTime
        · have htimeTop : y.2 < B.topTime := hy.2.2
          have htimeBottom : s k < y.2 := hactive.2.1
          obtain ⟨τ, hτleft, hτright⟩ := exists_between htimeTop
          have hsτ : s k < τ := lt_trans htimeBottom hτleft
          have hτT : τ < B.topTime := hτright
          let Q := S.boxes k
          have hclosure : closure (Analysis.Comparison.comparisonBox (lo k) (hi k)
              (s k) τ) ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := hclosedInside k hsτ hτT
          have hboundaryClosed :
              Analysis.Comparison.comparisonBoundary (lo k) (hi k) (s k) τ ⊆
                closure (Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) τ) :=
            PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_boundary_subset_truncated_closure (lo k) (hi k) hsτ
          have hboundaryFull :
              Analysis.Comparison.comparisonBoundary (lo k) (hi k) (s k) τ ⊆
                Analysis.Comparison.comparisonBoundary (lo k) (hi k) (s k) B.topTime :=
            PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_boundary_subset_full_boundary (lo k) (hi k) hτT
          have htruncSubset :
              Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) τ ⊆
                Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) B.topTime := by
            intro z hz
            change (∀ i, lo k i < z.1 i ∧ z.1 i < hi k i) ∧
              s k < z.2 ∧ z.2 < τ at hz
            change (∀ i, lo k i < z.1 i ∧ z.1 i < hi k i) ∧
              s k < z.2 ∧ z.2 < B.topTime
            exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hτT⟩
          have hweak :=
            (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.1 p
              (I.replacement k) htruncSubset (I.replacement_weak k)
          have hqContinuous : ContinuousOn (I.replacement k)
              (Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) τ) := by
            apply (I.replacement_continuous k).mono
            intro z hz
            change z.1 ∈ closure (Analysis.Comparison.spatialBox (lo k) (hi k)) ∧
              z.2 ∈ Icc (s k) B.topTime
            change (∀ i, lo k i < z.1 i ∧ z.1 i < hi k i) ∧
              s k < z.2 ∧ z.2 < τ at hz
            exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le.trans hτT.le⟩
          have hqP : PParabolic.IsPParabolic p
              (Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) τ)
              (I.replacement k) := ⟨hqContinuous, hweak⟩
          have hqClosureContinuous : ContinuousOn (I.replacement k)
              (closure (Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) τ)) := by
            rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure
              (lo k) (hi k) hsτ]
            apply (I.replacement_continuous k).mono
            exact Set.prod_mono Subset.rfl (Icc_subset_Icc_right hτT.le)
          have hboundaryOrder : ∀ z ∈
              Analysis.Comparison.comparisonBoundary (lo k) (hi k) (s k) τ,
              (I.replacement k z : EReal) ≤ (w z : EReal) := by
            intro z hz
            have hzFull := hboundaryFull hz
            have hzOuter : z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
              hclosure (hboundaryClosed hz)
            have hzOrder := ih z hzOuter
            rw [I.replacement_boundary k z hzFull]
            exact EReal.coe_le_coe_iff.mpr hzOrder.2
          have hyTruncated : y ∈
              Analysis.Comparison.comparisonBox (lo k) (hi k) (s k) τ := by
            change (∀ i, lo k i < y.1 i ∧ y.1 i < hi k i) ∧
              s k < y.2 ∧ y.2 < τ
            exact ⟨hactive.1, htimeBottom, hτleft⟩
          have hqOrder := hw.2.2.2 (lo k) (hi k) (s k) τ
            (S.boxes k).spatial_positive hsτ hclosure (I.replacement k)
            hqClosureContinuous hqP hboundaryOrder y hyTruncated
          have hqy : (I.replacement k y : EReal) ≤ (w y : EReal) := hqOrder
          have hqyReal : I.replacement k y ≤ w y := EReal.coe_le_coe_iff.mp hqy
          rw [I.iterates_succ, PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hactive]
          exact ⟨hprev.1.trans (le_max_left _ _), max_le hprev.2 hqyReal⟩
        · rw [I.iterates_succ, PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_neg hactive]
          exact hprev
  exact hbound

/-- For the very same fixed
replacement iteration, the obstacle and its real supremum remain below a
comparison-superparabolic majorant at every point strictly before the common
top. The induction compares each active replacement only on an intermediate
truncation whose full parabolic boundary, including top corners, lies in the
open outer working box.-/
theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.iterate_limit_bounds_below_top {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B))
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S ψ hψ)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsSuperparabolic p (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
      (fun y => (w y : EReal)))
    (hψw : ∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B, ψ y ≤ w y) :
    (∀ k y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B →
      ψ y ≤ I.iterates k y ∧ I.iterates k y ≤ w y) ∧
    (∀ y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B →
      ψ y ≤ I.limit y ∧ I.limit y ≤ w y) := by
  have hiter := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.below_top_iterates hn p B S ψ hψ I w hw hψw
  refine ⟨hiter, ?_⟩
  intro y hy
  have hbounded : BddAbove (Set.range fun k => I.iterates k y) :=
    ⟨w y, by
      rintro x ⟨k, rfl⟩
      exact (hiter k y hy).2⟩
  have hlow : ψ y ≤ I.limit y := by
    rw [I.limit_is_supremum]
    calc
      ψ y = I.iterates 0 y := by rw [I.iterates_zero]
      _ ≤ sSup (Set.range fun k => I.iterates k y) :=
        le_csSup hbounded ⟨0, rfl⟩
  have hup : I.limit y ≤ w y := by
    rw [I.limit_is_supremum]
    exact csSup_le (Set.range_nonempty _) (by
      rintro x ⟨k, rfl⟩
      exact (hiter k y hy).2)
  exact ⟨hlow, hup⟩

end PParabolic.Internal.TierD

open MeasureTheory Set
open scoped Topology

namespace PParabolic.Internal.TierD

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds {n : ℕ}
    (a b x : PParabolic.Space n) (hab : ∀ i, a i < b i)
    (hx : ∀ i, a i ≤ x i ∧ x i ≤ b i) :
    x ∈ closure (Analysis.Comparison.spatialBox a b) := by
  rw [Analysis.Comparison.spatialBox_eq_pi, closure_pi_set]
  simp only [Set.mem_pi, mem_univ, true_implies]
  intro i
  rw [closure_Ioo (ne_of_lt (hab i))]
  exact hx i

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_frontier_nonempty {n : ℕ} (hn : 1 ≤ n)
    (a b : PParabolic.Space n) (hab : ∀ i, a i < b i) :
    ∃ x, x ∈ frontier (Analysis.Comparison.spatialBox a b) := by
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  let x : PParabolic.Space n := fun i => if i = i₀ then a i else (a i + b i) / 2
  have hxBounds : ∀ i, a i ≤ x i ∧ x i ≤ b i := by
    intro i
    by_cases hi : i = i₀
    · subst i
      simp only [x, if_pos rfl]
      exact ⟨le_rfl, (hab i₀).le⟩
    · simp only [x, if_neg hi]
      constructor <;> linarith [hab i]
  have hxClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds a b x hab hxBounds
  have hxNot : x ∉ Analysis.Comparison.spatialBox a b := by
    intro hx
    have hlt : a i₀ < a i₀ := by simpa [x] using (hx i₀).1
    exact (lt_irrefl _ hlt)
  have hopen := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b
  refine ⟨x, ?_⟩
  rw [hopen.frontier_eq]
  exact ⟨hxClosed, hxNot⟩

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_boundary_compact {n : ℕ}
    (a b : PParabolic.Space n) (s t : ℝ) (hst : s < t) :
    IsCompact (Analysis.Comparison.comparisonBoundary a b s t) := by
  have hbox : IsCompact (closure (Analysis.Comparison.comparisonBox a b s t)) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).prod
      (isCompact_Icc (a := s) (b := t))
  have hclosed : IsClosed (Analysis.Comparison.comparisonBoundary a b s t) := by
    change IsClosed ((closure (Analysis.Comparison.spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪
      (frontier (Analysis.Comparison.spatialBox a b) ×ˢ Icc s t))
    exact (isClosed_closure.prod isClosed_singleton).union
      (isClosed_frontier.prod isClosed_Icc)
  have hsubset : Analysis.Comparison.comparisonBoundary a b s t ⊆
      closure (Analysis.Comparison.comparisonBox a b s t) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    change (closure (Analysis.Comparison.spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪
      (frontier (Analysis.Comparison.spatialBox a b) ×ˢ Icc s t) ⊆
        closure (Analysis.Comparison.spatialBox a b) ×ˢ Icc s t
    apply union_subset
    · exact Set.prod_mono Subset.rfl (by
        intro r hr
        simp only [mem_singleton_iff] at hr
        subst r
        exact ⟨le_rfl, hst.le⟩)
    · exact Set.prod_mono frontier_subset_closure Subset.rfl
  exact hbox.of_isClosed_subset hclosed hsubset

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_test_margins {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (a b : PParabolic.Space n) (s t : ℝ)
    (hab : ∀ i, a i < b i) (hst : s < t)
    (hframe : closure (Analysis.Comparison.comparisonBox a b s t) ⊆
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) :
    (∀ i, B.outerLo i < a i ∧ b i < B.outerHi i) ∧
      B.bottomTime < s ∧ t < B.topTime := by
  let mid : PParabolic.Space n := fun i => (a i + b i) / 2
  have hmid : ∀ i, a i ≤ mid i ∧ mid i ≤ b i := by
    intro i
    dsimp [mid]
    constructor <;> linarith [hab i]
  have hmidClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds a b mid hab hmid
  have hbottom : (mid, s) ∈ closure (Analysis.Comparison.comparisonBox a b s t) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact ⟨hmidClosed, ⟨le_rfl, hst.le⟩⟩
  have htop : (mid, t) ∈ closure (Analysis.Comparison.comparisonBox a b s t) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact ⟨hmidClosed, ⟨hst.le, le_rfl⟩⟩
  have hbottomOuter := hframe hbottom
  have htopOuter := hframe htop
  change (mid ∈ Analysis.Comparison.spatialBox B.outerLo B.outerHi) ∧
    s ∈ Ioo B.bottomTime B.topTime at hbottomOuter
  change (mid ∈ Analysis.Comparison.spatialBox B.outerLo B.outerHi) ∧
    t ∈ Ioo B.bottomTime B.topTime at htopOuter
  refine ⟨?_, hbottomOuter.2.1, htopOuter.2.2⟩
  intro i
  let low : PParabolic.Space n := fun j => if j = i then a i else mid j
  let high : PParabolic.Space n := fun j => if j = i then b i else mid j
  have hlowBounds : ∀ j, a j ≤ low j ∧ low j ≤ b j := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [low, if_pos rfl]
      exact ⟨le_rfl, (hab i).le⟩
    · simp only [low, if_neg hji]
      exact hmid j
  have hhighBounds : ∀ j, a j ≤ high j ∧ high j ≤ b j := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [high, if_pos rfl]
      exact ⟨(hab i).le, le_rfl⟩
    · simp only [high, if_neg hji]
      exact hmid j
  have hlowClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds a b low hab hlowBounds
  have hhighClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds a b high hab hhighBounds
  have hlowOuter : (low, (s + t) / 2) ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
    apply hframe
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    refine ⟨hlowClosed, ?_⟩
    constructor <;> linarith [hst]
  have hhighOuter : (high, (s + t) / 2) ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
    apply hframe
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    refine ⟨hhighClosed, ?_⟩
    constructor <;> linarith [hst]
  change (∀ j, B.outerLo j < low j ∧ low j < B.outerHi j) ∧ _ at hlowOuter
  change (∀ j, B.outerLo j < high j ∧ high j < B.outerHi j) ∧ _ at hhighOuter
  have hlo := (hlowOuter.1 i).1
  have hhi := (hhighOuter.1 i).2
  simpa only [low, high, if_pos rfl] using And.intro hlo hhi

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_face_closed_cylinder {n : ℕ} (hn : 1 ≤ n)
    (a b lo hi : PParabolic.Space n) (s t sb τ : ℝ)
    (hlohi : ∀ i, lo i < hi i)
    (hst : s < t) (hsτ : sb < τ)
    (hface : Analysis.Comparison.comparisonBoundary lo hi sb τ ⊆
      closure (Analysis.Comparison.comparisonBox a b s t)) :
    closure (Analysis.Comparison.comparisonBox lo hi sb τ) ⊆
      closure (Analysis.Comparison.comparisonBox a b s t) := by
  let mid : PParabolic.Space n := fun i => (lo i + hi i) / 2
  have hmidBounds : ∀ i, lo i ≤ mid i ∧ mid i ≤ hi i := by
    intro i
    dsimp [mid]
    constructor <;> linarith [hlohi i]
  have hmidClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds lo hi mid hlohi hmidBounds
  have hmidBottom : (mid, sb) ∈ Analysis.Comparison.comparisonBoundary lo hi sb τ := by
    change (mid, sb) ∈ (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb}) ∪ _
    exact Or.inl ⟨hmidClosed, by simp⟩
  have hbottom := hface hmidBottom
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst] at hbottom
  have hsb : s ≤ sb := hbottom.2.1
  obtain ⟨xfront, hxfront⟩ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_frontier_nonempty hn lo hi hlohi
  have htopFace : (xfront, τ) ∈ Analysis.Comparison.comparisonBoundary lo hi sb τ := by
    change (xfront, τ) ∈ (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb}) ∪ _
    exact Or.inr ⟨hxfront, ⟨hsτ.le, le_rfl⟩⟩
  have htop := hface htopFace
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst] at htop
  have hτ : τ ≤ t := htop.2.2
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hsτ]
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
  intro y hy
  change y.1 ∈ closure (Analysis.Comparison.spatialBox lo hi) ∧
    y.2 ∈ Icc sb τ at hy
  change y.1 ∈ closure (Analysis.Comparison.spatialBox a b) ∧ y.2 ∈ Icc s t
  have hspatial : closure (Analysis.Comparison.spatialBox lo hi) ⊆
      closure (Analysis.Comparison.spatialBox a b) := by
    intro x hx
    have hbottomFace : (x, sb) ∈ Analysis.Comparison.comparisonBoundary lo hi sb τ := by
      change (x, sb) ∈ (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb}) ∪ _
      exact Or.inl ⟨hx, by simp⟩
    have hmem := hface hbottomFace
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst] at hmem
    exact hmem.1
  exact ⟨hspatial hy.1, Icc_subset_Icc hsb hτ hy.2⟩

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_comparison_box_open {n : ℕ}
    (a b : PParabolic.Space n) (s t : ℝ) :
    IsOpen (Analysis.Comparison.comparisonBox a b s t) := by
  change IsOpen (Analysis.Comparison.spatialBox a b ×ˢ Ioo s t)
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioo

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_comparison_epsilon {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B))
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S ψ hψ)
    (a b : PParabolic.Space n) (s t ε : ℝ)
    (hab : ∀ i, a i < b i) (hst : s < t) (hε : 0 < ε)
    (hframe : closure (Analysis.Comparison.comparisonBox a b s t) ⊆
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hC : ContinuousOn h (closure (Analysis.Comparison.comparisonBox a b s t)))
    (hpara : PParabolic.IsPParabolic p
      (Analysis.Comparison.comparisonBox a b s t) h)
    (hbd : ∀ z ∈ Analysis.Comparison.comparisonBoundary a b s t,
      (h z : EReal) ≤ (I.limit z : EReal)) :
    ∀ z ∈ Analysis.Comparison.comparisonBox a b s t, h z ≤ I.limit z + ε := by
  classical
  let K : Set (PParabolic.Space n × ℝ) :=
    closure (Analysis.Comparison.comparisonBox a b s t)
  let boundary := Analysis.Comparison.comparisonBoundary a b s t
  have hKOuter : K ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := by
    intro z hz
    exact subset_closure (hframe hz)
  have hboundaryK : boundary ⊆ K := by
    dsimp [boundary, K]
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    change (closure (Analysis.Comparison.spatialBox a b) ×ˢ ({s} : Set ℝ)) ∪
      (frontier (Analysis.Comparison.spatialBox a b) ×ˢ Icc s t) ⊆
        closure (Analysis.Comparison.spatialBox a b) ×ˢ Icc s t
    apply union_subset
    · exact Set.prod_mono Subset.rfl (by
        intro r hr
        simp only [mem_singleton_iff] at hr
        subst r
        exact ⟨le_rfl, hst.le⟩)
    · exact Set.prod_mono frontier_subset_closure Subset.rfl
  have hboundaryCompact := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_boundary_compact a b s t hst
  have hiterContinuous (k : ℕ) : ContinuousOn (I.iterates k) K :=
    (I.iterates_continuous k).mono hKOuter
  let gap : ℕ → Set K := fun k =>
    {z | h z.1 - ε < I.iterates k z.1}
  have hgapOpen (k : ℕ) : IsOpen (gap k) := by
    have hhc : Continuous (fun z : K => h z.1) := by
      change Continuous (K.domRestrict h)
      exact (continuousOn_iff_continuous_domRestrict.mp hC)
    have hic : Continuous (fun z : K => I.iterates k z.1) := by
      change Continuous (K.domRestrict (I.iterates k))
      exact (continuousOn_iff_continuous_domRestrict.mp (hiterContinuous k))
    change IsOpen {z : K | h z.1 - ε < I.iterates k z.1}
    exact isOpen_lt (hhc.sub continuous_const) hic
  have hgapAmbient (k : ℕ) :
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        Subtype.val ⁻¹' V = gap k :=
    isOpen_induced_iff.mp (hgapOpen k)
  let V : ℕ → Set (PParabolic.Space n × ℝ) := fun k => Classical.choose (hgapAmbient k)
  have hVopen (k : ℕ) : IsOpen (V k) := (Classical.choose_spec (hgapAmbient k)).1
  have hVeq (k : ℕ) : Subtype.val ⁻¹' V k = gap k :=
    (Classical.choose_spec (hgapAmbient k)).2
  have hgapExists (z : PParabolic.Space n × ℝ) (hz : z ∈ boundary) :
      ∃ k, h z - ε < I.iterates k z := by
    by_contra hnone
    have hsup : sSup (Set.range fun k => I.iterates k z) ≤ h z - ε :=
      csSup_le (Set.range_nonempty _) (by
        rintro r ⟨k, rfl⟩
        exact le_of_not_gt (fun hlt => hnone ⟨k, hlt⟩))
    have hbdReal : h z ≤ I.limit z := EReal.coe_le_coe_iff.mp (hbd z hz)
    rw [I.limit_is_supremum z] at hbdReal
    linarith
  have hcover : boundary ⊆ ⋃ k, V k := by
    intro z hz
    obtain ⟨k, hk⟩ := hgapExists z hz
    have hzK := hboundaryK hz
    have hzGap : (⟨z, hzK⟩ : K) ∈ gap k := hk
    have hzV : (⟨z, hzK⟩ : K) ∈ Subtype.val ⁻¹' V k := by
      rw [hVeq k]
      exact hzGap
    exact mem_iUnion.mpr ⟨k, by simpa using hzV⟩
  obtain ⟨F, hF⟩ := hboundaryCompact.elim_finite_subcover V hVopen hcover
  let N : ℕ := F.sup (fun k : ℕ => k)
  have hboundaryGap : ∀ z ∈ boundary, h z - ε < I.iterates N z := by
    intro z hz
    obtain ⟨k, hkF, hzV⟩ := mem_iUnion₂.mp (hF hz)
    have hzK := hboundaryK hz
    have hzGap : (⟨z, hzK⟩ : K) ∈ gap k := by
      have hmem : (⟨z, hzK⟩ : K) ∈ Subtype.val ⁻¹' V k := by
        simpa using hzV
      rw [hVeq k] at hmem
      exact hmem
    have hkN : k ≤ N := by
      dsimp [N]
      exact Finset.le_sup (f := fun j : ℕ => j) hkF
    exact lt_of_lt_of_le hzGap (I.iterates_pointwise_mono z hkN)
  let C := V N
  have hCopen : IsOpen C := hVopen N
  have hboundaryC : boundary ⊆ C := by
    intro z hz
    have hzK := hboundaryK hz
    have hzGap : (⟨z, hzK⟩ : K) ∈ gap N := hboundaryGap z hz
    have hzV : (⟨z, hzK⟩ : K) ∈ Subtype.val ⁻¹' V N := by
      rw [hVeq N]
      exact hzGap
    simpa [C] using hzV
  have hstrictOnC : ∀ z, z ∈ C → z ∈ K → h z - ε < I.iterates N z := by
    intro z hzC hzK
    have hzGap : (⟨z, hzK⟩ : K) ∈ gap N := by
      have hzV : (⟨z, hzK⟩ : K) ∈ Subtype.val ⁻¹' C := by
        simpa [C] using hzC
      rw [hVeq N] at hzV
      exact hzV
    exact hzGap
  have hmargins := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_test_margins B a b s t hab hst hframe
  intro x hx
  have hxK : x ∈ K := subset_closure hx
  by_cases hxC : x ∈ C
  · have hxGap := hstrictOnC x hxC hxK
    have hxOuter := hKOuter hxK
    have hiterUpper (k : ℕ) : I.iterates k x ≤ I.upperBound :=
      (I.iterates_bounds k x hxOuter).2
    have hbdd : BddAbove (Set.range fun k => I.iterates k x) :=
      ⟨I.upperBound, by rintro r ⟨k, rfl⟩; exact hiterUpper k⟩
    have hNle : I.iterates N x ≤ I.limit x := by
      rw [I.limit_is_supremum x]
      exact le_csSup hbdd ⟨N, rfl⟩
    linarith
  · rcases hx with ⟨hxspace, hxtime⟩
    obtain ⟨τ, hxτ, hτt⟩ := exists_between hxtime.2
    obtain ⟨k, hNk, hxQ, hfaceK, hfaceC⟩ :=
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.exists_recurrent_replacement_collar B S).1 a b s t hab hst hmargins.1
        ⟨hmargins.2.1, hmargins.2.2⟩ C hCopen hboundaryC x
        ⟨hxspace, hxtime.1, hxtime.2⟩ hxC τ hxτ hτt N
    let lo : PParabolic.Space n := fun i => ((S.boxes k).spatialLo i : ℝ)
    let hi : PParabolic.Space n := fun i => ((S.boxes k).spatialHi i : ℝ)
    let sb : ℝ := (S.boxes k).bottom
    let D := Analysis.Comparison.spatialBox lo hi
    let q := I.replacement k
    have hsbτ : sb < τ := by
      change x ∈ Analysis.Comparison.comparisonBox lo hi sb τ at hxQ
      exact lt_trans hxQ.2.1 hxτ
    have hτT : τ < B.topTime := lt_trans hτt hmargins.2.2
    have hqClosed : closure (Analysis.Comparison.comparisonBox lo hi sb τ) ⊆ K := by
      exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_face_closed_cylinder hn a b lo hi s t sb τ
        (fun i => (S.boxes k).spatial_positive i) hst hsbτ hfaceK
    have hDsubset : D ⊆ closure (Analysis.Comparison.spatialBox a b) := by
      intro y hy
      have hyFace : (y, sb) ∈ Analysis.Comparison.comparisonBoundary lo hi sb τ := by
        change (y, sb) ∈ (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb}) ∪ _
        exact Or.inl ⟨subset_closure hy, by simp⟩
      have hyK := hfaceK hyFace
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst] at hyK
      exact hyK.1
    have hclosedSpatialSubset : closure D ⊆ closure (Analysis.Comparison.spatialBox a b) := by
      intro y hy
      have hyFace : (y, sb) ∈ Analysis.Comparison.comparisonBoundary lo hi sb τ := by
        change (y, sb) ∈ (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb}) ∪ _
        exact Or.inl ⟨hy, by simp⟩
      have hyK := hfaceK hyFace
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst] at hyK
      exact hyK.1
    have hDopen := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
    have hspatialBounded : Bornology.IsBounded (closure (Analysis.Comparison.spatialBox a b)) :=
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).isBounded
    have hDbounded : Bornology.IsBounded D := hspatialBounded.subset hDsubset
    have hclosedCylinder :
        closure (Analysis.Comparison.comparisonBox lo hi sb τ) =
          closure D ×ˢ Icc sb τ :=
      PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hsbτ
    have hsmallClosed : closure D ×ˢ Icc sb τ ⊆ K := by
      simpa only [← hclosedCylinder] using hqClosed
    have hhC : ContinuousOn h (closure D ×ˢ Icc sb τ) := hC.mono hsmallClosed
    have hqC : ContinuousOn q (closure D ×ˢ Icc sb τ) := by
      apply (I.replacement_continuous k).mono
      intro y hy
      exact ⟨hy.1, ⟨hy.2.1, le_trans hy.2.2 hτT.le⟩⟩
    have hqSolution : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder D sb B.topTime) q := by
      change PParabolic.IsWeakSolution p
        (Analysis.Comparison.comparisonBox lo hi sb B.topTime) q
      exact I.replacement_weak k
    have hqSuper : PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder D sb B.topTime) q :=
      PParabolic.IsWeakSolution.isWeakSupersolution p _ _ hqSolution
    obtain ⟨G, hqRaw⟩ :=
      PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw hqSuper
    have hqRawShift : PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder D sb B.topTime) (fun y => q y + ε) G :=
      PParabolic.IsWeakSupersolutionWith.add_const hqRaw ε
    have hqSuperFull : PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder D sb B.topTime) (fun y => q y + ε) :=
      ⟨hqRawShift.1.localBochnerSobolev, ⟨G, hqRawShift.1.coherent, hqRawShift.2⟩⟩
    have hqShortSubset : Analysis.Comparison.comparisonBox lo hi sb τ ⊆
        PParabolic.spaceTimeCylinder D sb B.topTime := by
      intro y hy
      change y.1 ∈ D ∧ sb < y.2 ∧ y.2 < τ at hy
      change y.1 ∈ D ∧ sb < y.2 ∧ y.2 < B.topTime
      exact ⟨hy.1, hy.2.1, lt_trans hy.2.2 hτT⟩
    have hqSuperShort : PParabolic.IsWeakSupersolution p
        (Analysis.Comparison.comparisonBox lo hi sb τ) (fun y => q y + ε) :=
      PParabolic.IsWeakSupersolution.restrict_open p
        (PParabolic.spaceTimeCylinder D sb B.topTime)
        (Analysis.Comparison.comparisonBox lo hi sb τ)
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_comparison_box_open lo hi sb B.topTime)
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_comparison_box_open lo hi sb τ)
        hqShortSubset (fun y => q y + ε) hqSuperFull
    have hhSubFull : PParabolic.IsWeakSubsolution p
        (Analysis.Comparison.comparisonBox a b s t) h :=
      PParabolic.IsWeakSolution.isWeakSubsolution hpara.2
    have hhShortSubset : Analysis.Comparison.comparisonBox lo hi sb τ ⊆
        Analysis.Comparison.comparisonBox a b s t := by
      intro y hy
      have hyK : y ∈ K := hqClosed (subset_closure hy)
      have hyspace : y.1 ∈ Analysis.Comparison.spatialBox a b := by
        have hloBound : ∀ i, a i ≤ lo i := by
          intro i
          let x : PParabolic.Space n := fun j => if j = i then lo i else (lo j + hi j) / 2
          have hxBounds : ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by
            intro j
            by_cases hji : j = i
            · subst j
              simp only [x, if_pos rfl]
              exact ⟨le_rfl, (S.boxes k).spatial_positive i |>.le⟩
            · simp only [x, if_neg hji]
              constructor <;> linarith [(S.boxes k).spatial_positive j]
          have hxClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds lo hi x
            (S.boxes k).spatial_positive hxBounds
          have hxTest := hclosedSpatialSubset hxClosed
          simpa [x] using
            (PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds
              a b hxTest i).1
        have hhiBound : ∀ i, hi i ≤ b i := by
          intro i
          let x : PParabolic.Space n := fun j => if j = i then hi i else (lo j + hi j) / 2
          have hxBounds : ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by
            intro j
            by_cases hji : j = i
            · subst j
              simp only [x, if_pos rfl]
              exact ⟨(S.boxes k).spatial_positive i |>.le, le_rfl⟩
            · simp only [x, if_neg hji]
              constructor <;> linarith [(S.boxes k).spatial_positive j]
          have hxClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds lo hi x
            (S.boxes k).spatial_positive hxBounds
          have hxTest := hclosedSpatialSubset hxClosed
          simpa [x] using
            (PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds
              a b hxTest i).2
        change ∀ i, a i < y.1 i ∧ y.1 i < b i
        intro i
        have hinside := hy.1 i
        exact ⟨lt_of_le_of_lt (hloBound i) hinside.1,
          lt_of_lt_of_le hinside.2 (hhiBound i)⟩
      have hytime : s < y.2 ∧ y.2 < t := by
        let mid : PParabolic.Space n := fun i => (lo i + hi i) / 2
        have hmidBounds : ∀ i, lo i ≤ mid i ∧ mid i ≤ hi i := by
          intro i
          dsimp [mid]
          constructor <;> linarith [(S.boxes k).spatial_positive i]
        have hmidClosed := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_closed_spatialBox_of_bounds lo hi mid
          (S.boxes k).spatial_positive hmidBounds
        have hbottomFace : (mid, sb) ∈ Analysis.Comparison.comparisonBoundary lo hi sb τ := by
          change (mid, sb) ∈ (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb}) ∪ _
          exact Or.inl ⟨hmidClosed, by simp⟩
        have hbottom := hfaceK hbottomFace
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst] at hbottom
        exact ⟨lt_of_le_of_lt hbottom.2.1 hy.2.1, lt_trans hy.2.2 hτt⟩
      exact ⟨hyspace, hytime.1, hytime.2⟩
    have hhSubShort : PParabolic.IsWeakSubsolution p
        (Analysis.Comparison.comparisonBox lo hi sb τ) h :=
      PParabolic.IsWeakSubsolution.Internal.mono_source hhSubFull hhShortSubset
    have hfaceOrder : ∀ y ∈ Analysis.Comparison.comparisonBoundary lo hi sb τ,
        h y ≤ q y + ε := by
      intro y hy
      have hyC := hfaceC hy
      have hyK := hfaceK hy
      have hgap := hstrictOnC y hyC hyK
      have hyParts :
          y ∈ closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb} ∨
            y ∈ frontier (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc sb τ := by
        simpa [Analysis.Comparison.comparisonBoundary] using hy
      have hyFull : y ∈ Analysis.Comparison.comparisonBoundary lo hi sb B.topTime := by
        have hyFullParts :
            y ∈ closure (Analysis.Comparison.spatialBox lo hi) ×ˢ {sb} ∨
              y ∈ frontier (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc sb B.topTime := by
          rcases hyParts with hybottom | hylateral
          · exact Or.inl hybottom
          · exact Or.inr (Set.prod_mono Subset.rfl (Icc_subset_Icc_right hτT.le) hylateral)
        simpa [Analysis.Comparison.comparisonBoundary] using hyFullParts
      have hboundaryEq := I.replacement_boundary k y hyFull
      have hmono : I.iterates N y ≤ q y := by
        calc
          I.iterates N y ≤ I.iterates k y := I.iterates_pointwise_mono y hNk
          _ = q y := by simpa [q] using hboundaryEq.symm
      linarith
    have horder :=
      PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order
        p D hDopen hDbounded sb τ hsbτ h (fun y => q y + ε)
        hhC (by simpa using hqC.add_const ε)
        hhSubShort hqSuperShort hfaceOrder
    have hxQ' : x ∈ Analysis.Comparison.comparisonBox lo hi sb τ := by
      exact hxQ
    have hxClosed : x ∈ closure D ×ˢ Icc sb τ := by
      rw [← hclosedCylinder]
      exact subset_closure hxQ'
    have hxOrder := horder x hxClosed
    have hxActive : x.1 ∈ Analysis.Comparison.spatialBox lo hi ∧ x.2 ∈ Ioc sb B.topTime := by
      exact ⟨hxQ'.1, ⟨hxQ'.2.1, (lt_trans hxQ'.2.2 hτT).le⟩⟩
    have hqLeNext : q x ≤ I.iterates (k + 1) x := by
      have hpaste : PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi sb B.topTime
          (I.iterates k) q x = max (I.iterates k x) (q x) := by
        simp [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, hxActive, q]
      rw [I.iterates_succ k x, hpaste]
      exact le_max_right _ _
    have hxOuter : x ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := hKOuter hxK
    have hupper (j : ℕ) : I.iterates j x ≤ I.upperBound :=
      (I.iterates_bounds j x hxOuter).2
    have hbdd : BddAbove (Set.range fun j => I.iterates j x) :=
      ⟨I.upperBound, by rintro r ⟨j, rfl⟩; exact hupper j⟩
    have hnextLe : I.iterates (k + 1) x ≤ I.limit x := by
      rw [I.limit_is_supremum x]
      exact le_csSup hbdd ⟨k + 1, rfl⟩
    linarith

/-- (manuscript, “Superparabolic functions”): The same bounded increasing obstacle
limit is superparabolic on the open outer working box. The proof establishes
literal comparison on every compactly contained testing box by one common late
boundary collar and a recurrent replacement truncated strictly before the testing
top.
-/
theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isSuperparabolic_of_iterate_limit {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B))
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S ψ hψ) :
    PParabolic.IsSuperparabolic p (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
      (fun z => (I.limit z : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowerSemicontinuousOn_iff]
    intro z hz r hr
    cases r with
    | bot => exact Filter.Eventually.of_forall (fun _ => EReal.bot_lt_coe _)
    | coe r =>
        have hreal : r < I.limit z := EReal.coe_lt_coe_iff.mp hr
        filter_upwards [I.limit_lowerSemicontinuous z hz r hreal] with y hy
        exact EReal.coe_lt_coe_iff.mpr hy
    | top => simp at hr
  · intro z hz
    exact EReal.coe_ne_bot _
  · intro z hz
    apply subset_closure
    exact ⟨hz, EReal.coe_ne_top _⟩
  · intro a b s t hab hst hframe h hC hpara hbd x hx
    by_contra hnot
    have hnotReal : ¬ h x ≤ I.limit x := by
      intro hle
      exact hnot (EReal.coe_le_coe_iff.mpr hle)
    have hpositive : 0 < h x - I.limit x := sub_pos.mpr (lt_of_not_ge hnotReal)
    let ε := (h x - I.limit x) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hnear := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_comparison_epsilon hn p B S ψ hψ I
      a b s t ε hab hst hε hframe h hC hpara hbd x hx
    dsimp [ε] at hnear
    linarith

end PParabolic.Internal.TierD

open Set MeasureTheory Filter
open scoped Topology

namespace PParabolic.Internal.TierD

/-- Select successive occurrences of the same rational subbox in a recurrent
sequence, starting at or after `N`.-/
noncomputable def _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (N : ℕ) : ℕ → ℕ
  | 0 => Classical.choose (S.cofinal Q N)
  | j + 1 => Classical.choose (S.cofinal Q (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices S Q N j + 1))

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrent_indices_spec {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (N : ℕ) (j : ℕ) :
    N + j ≤ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices S Q N j ∧
      S.boxes (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices S Q N j) = Q := by
  induction j with
  | zero =>
      simpa only [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices, Nat.add_zero] using
        (Classical.choose_spec (S.cofinal Q N))
  | succ j ih =>
      have hs := Classical.choose_spec
        (S.cofinal Q (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices S Q N j + 1))
      constructor
      · exact (Nat.add_le_add_right ih.1 1).trans hs.1
      · simpa only [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices] using hs.2

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrent_indices_strict {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (N : ℕ) :
    StrictMono (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices S Q N) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hs := Classical.choose_spec
    (S.cofinal Q (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices S Q N j + 1))
  exact lt_of_lt_of_le (Nat.lt_succ_self _) hs.1

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.truncated_boundary_subset {n : ℕ}
    (a b : PParabolic.Space n) (s τ T : ℝ) (hτT : τ < T) :
    PParabolic.Analysis.Comparison.comparisonBoundary a b s τ ⊆
      PParabolic.Analysis.Comparison.comparisonBoundary a b s T := by
  change (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {s} ∪
      frontier (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s τ) ⊆
    (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {s} ∪
      frontier (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s T)
  apply union_subset
  · exact subset_union_left
  · exact (Set.prod_mono Subset.rfl (Icc_subset_Icc le_rfl hτT.le)).trans subset_union_right

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.small_compact_neighborhood {α : Type*} [PseudoMetricSpace α]
    [ProperSpace α] {O : Set α} (hO : IsOpen O) {x : α} (hx : x ∈ O) :
    ∃ V : Set α, IsOpen V ∧ IsCompact (closure V) ∧ x ∈ V ∧ closure V ⊆ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let V : Set α := Metric.ball x (ρ / 2)
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hVc : IsCompact (closure V) :=
    (isCompact_closedBall x (ρ / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hVcl : closure V ⊆ O := by
    intro y hy
    apply hball
    rw [Metric.mem_ball]
    have hdist := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)
    exact hdist.trans_lt (by linarith only [hρ])
  exact ⟨V, hVopen, hVc, Metric.mem_ball_self (half_pos hρ), hVcl⟩

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_eq_of_ae_eq_on_open
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [Measure.IsOpenPosMeasure μ] {V : Set X}
    (hV : IsOpen V) {f g : X → ℝ}
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hfg : f =ᵐ[μ.restrict V] g) : ∀ x ∈ V, f x = g x := by
  have hEq := Measure.eqOn_open_of_ae_eq hfg hV hf hg
  exact fun x hx => hEq hx

/-- One fixed recurrent rational replacement and proper truncation inside an open
region of eventual weak subsolutions. The repeated actual replacements have a
common local modulus, a locally uniform subsequence converging to the iteration's
monotone limit, and that limit is a weak solution on the same truncation.-/
public theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSolution_on_noncontact_neighborhood {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B))
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S ψ hψ)
    (Nhood : Set (PParabolic.Space n × ℝ)) (hNhood : IsOpen Nhood)
    (hNhoodOuter : Nhood ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ Nhood)
    (hlate : ∃ N : ℕ, ∀ k, N ≤ k →
      PParabolic.IsWeakSubsolution p Nhood (I.iterates k)) :
    ∃ (Q : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RationalSubbox B) (τ : ℝ)
      (k φ : ℕ → ℕ),
      τ < B.topTime ∧
      IsOpen (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ) ∧
      z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ ∧
      closure (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ) ⊆ Nhood ∧
      StrictMono k ∧ (∀ j, S.boxes (k j) = Q) ∧
      (∀ N : ℕ, ∃ j, N ≤ k j) ∧
      (∀ j y, y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ →
        I.iterates (k j + 1) y = I.replacement (k j) y) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
        K ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ j x y, x ∈ K → y ∈ K → dist x y < δ →
            |I.replacement (k j) x - I.replacement (k j) y| < ε) ∧
      StrictMono φ ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
        K ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ →
        TendstoUniformlyOn (fun j => I.replacement (k (φ j))) I.limit atTop K) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ) I.limit := by
  classical
  obtain ⟨N, hlateN⟩ := hlate
  obtain ⟨Nsmall, hsmallOpen, hsmallCompact, hzsmall, hsmallN⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.small_compact_neighborhood hNhood hz
  have hsmallOuter : closure Nsmall ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
    hsmallN.trans hNhoodOuter
  obtain ⟨Q, τ, Wsmall, Wlarge, hWsmall, hWlarge, hzWsmall,
      hWsmallBox, hWboxLarge, hWlargeSmall, hτTop, hcofinal⟩ :=
    (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.exists_recurrent_replacement_collar B S).2 Nsmall hsmallOpen hsmallCompact hsmallOuter z hzsmall
  let lo : PParabolic.Space n := fun i => (Q.spatialLo i : ℝ)
  let hi : PParabolic.Space n := fun i => (Q.spatialHi i : ℝ)
  let s : ℝ := (Q.bottom : ℝ)
  let D := PParabolic.Analysis.Comparison.spatialBox lo hi
  let W := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ
  have hWdef : W = PParabolic.Analysis.Comparison.comparisonBox lo hi s τ := rfl
  have hWopen : IsOpen W := by
    rw [hWdef]
    change IsOpen (D ×ˢ Ioo s τ)
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hzW : z ∈ W := hWsmallBox hzWsmall
  have hWsubsetSmall : W ⊆ Nsmall := hWboxLarge.trans hWlargeSmall
  have hWclosedN : closure W ⊆ Nhood := (closure_mono hWsubsetSmall).trans hsmallN
  have hWclosedOuter : closure W ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
    hWclosedN.trans hNhoodOuter
  have hst : s < τ := by
    have hzBox := hzW
    rw [hWdef] at hzBox
    exact hzBox.2.1.trans hzBox.2.2
  have hWclosure : closure W = closure D ×ˢ Icc s τ := by
    rw [hWdef]
    exact PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst
  have hDopen : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hDbounded : Bornology.IsBounded D :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset
      subset_closure
  have hclosedOuter : closure D ×ˢ Icc s τ ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := by
    rw [← hWclosure]
    exact fun y hy => subset_closure (hWclosedOuter hy)
  have hWcylinder : W = PParabolic.spaceTimeCylinder D s τ := by
    rw [hWdef]
    ext ⟨x, t⟩
    simp [D, PParabolic.Analysis.Comparison.comparisonBox,
      PParabolic.Analysis.Comparison.spatialBox,
      PParabolic.spaceTimeCylinder, lo, hi, s]
  have hUopen : IsOpen W := hWopen
  have htoFull : W ⊆ PParabolic.Analysis.Comparison.comparisonBox lo hi s B.topTime := by
    intro y hy
    rw [hWdef] at hy
    change y.1 ∈ D ∧ y.2 ∈ Ioo s τ at hy
    change y.1 ∈ D ∧ y.2 ∈ Ioo s B.topTime
    exact ⟨hy.1, ⟨hy.2.1, hy.2.2.trans hτTop⟩⟩
  let k := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrentIndices S Q N
  have hkSpec (j : ℕ) : N + j ≤ k j ∧ S.boxes (k j) = Q :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrent_indices_spec S Q N j
  have hkStrict : StrictMono k := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.recurrent_indices_strict S Q N
  have hkCofinal : ∀ L : ℕ, ∃ j, L ≤ k j := by
    intro L
    refine ⟨L, ?_⟩
    exact le_trans (Nat.le_add_left L N) (hkSpec L).1
  let q : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => I.replacement (k j)
  have hqWeak (j : ℕ) : PParabolic.IsWeakSolution p W (q j) := by
    have hFull : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s B.topTime) (q j) := by
      simpa only [q, hkSpec j |>.2, lo, hi, s] using I.replacement_weak (k j)
    have hsmall : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ) (q j) :=
      ((PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.1) p (q j) htoFull hFull
    simpa only [hWdef] using hsmall
  have hqContinuous (j : ℕ) : ContinuousOn (q j) (closure D ×ˢ Icc s τ) := by
    have hFull : ContinuousOn (q j) (closure D ×ˢ Icc s B.topTime) := by
      simpa only [q, hkSpec j |>.2, lo, hi, s] using I.replacement_continuous (k j)
    refine hFull.mono ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, ⟨ht.1, ht.2.trans hτTop.le⟩⟩
  have hqBound (j : ℕ) (y : PParabolic.Space n × ℝ) (hy : y ∈ W) :
      |q j y| ≤ max |I.lowerBound| |I.upperBound| := by
    have hy' : y ∈ closure W := subset_closure hy
    have hyClosed : y ∈ closure D ×ˢ Icc s B.topTime := by
      rw [hWclosure] at hy'
      exact ⟨hy'.1, ⟨hy'.2.1, hy'.2.2.trans hτTop.le⟩⟩
    have hbounds : I.lowerBound ≤ q j y ∧ q j y ≤ I.upperBound := by
      have hyClosed' : y ∈ closure
          (PParabolic.Analysis.Comparison.spatialBox
            (fun i => ((S.boxes (k j)).spatialLo i : ℝ))
            (fun i => ((S.boxes (k j)).spatialHi i : ℝ))) ×ˢ
            Icc ((S.boxes (k j)).bottom : ℝ) B.topTime := by
        simpa only [hkSpec j |>.2, lo, hi, s] using hyClosed
      simpa only [q] using I.replacement_bounds (k j) y hyClosed'
    apply abs_le.mpr
    constructor
    · have hM : |I.lowerBound| ≤ max |I.lowerBound| |I.upperBound| := le_max_left _ _
      linarith [neg_abs_le I.lowerBound]
    · have hM : |I.upperBound| ≤ max |I.lowerBound| |I.upperBound| := le_max_right _ _
      linarith [le_abs_self I.upperBound]
  have hM : 0 ≤ max |I.lowerBound| |I.upperBound| :=
    le_trans (abs_nonneg I.lowerBound) (le_max_left _ _)
  have hregularity : PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_fixedTopIntervals_general
      hn p (PParabolic.Regularity.Internal.Resolutivity.Regularity.fixedTopIntervals_full_range hn p)
  have hcommon :
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ W →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ j x y, x ∈ K → y ∈ K → dist x y < δ → |q j x - q j y| < ε := by
    intro K hK hKW ε hε
    obtain ⟨δ, hδ, hmodulus⟩ := hregularity.2.1 W hUopen K hK hKW
      (max |I.lowerBound| |I.upperBound|) hM ε hε
    refine ⟨δ, hδ, ?_⟩
    intro j x y hx hy hxy
    obtain ⟨v, hvAE, hvP, hvmod⟩ := hmodulus (q j) (hqWeak j) (by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with y hy
      exact hqBound j y hy)
    have hqContW : ContinuousOn (q j) W := by
      apply (hqContinuous j).mono
      intro y hy
      rw [← hWclosure]
      exact subset_closure hy
    have hvEq : ∀ z ∈ W, v z = q j z :=
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_eq_of_ae_eq_on_open hUopen hvP.1 hqContW hvAE
    have h := hvmod x hx y hy hxy
    simpa only [hvEq x (hKW hx), hvEq y (hKW hy)] using h
  have hboundOnCompact : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ W →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ y ∂volume.restrict K, |q j y| ≤ M := by
    intro K hK hKW
    refine ⟨max |I.lowerBound| |I.upperBound|, hM, ?_⟩
    intro j
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hqBound j y (hKW hy)
  obtain ⟨vseq, f, φ, hseq, hφ, hf, huniform⟩ :=
    hregularity.2.2.1 W hUopen q hqWeak hboundOnCompact
  have hvEq (j : ℕ) : ∀ y ∈ W, vseq j y = q j y := by
    have hqContW : ContinuousOn (q j) W := by
      apply (hqContinuous j).mono
      intro y hy
      rw [← hWclosure]
      exact subset_closure hy
    exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_eq_of_ae_eq_on_open hUopen (hseq j).2.1
      hqContW (hseq j).1
  have hUniformQ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (hKW : K ⊆ W) :
      TendstoUniformlyOn (fun j => q (φ j)) f atTop K := by
    have h := huniform K hK hKW
    exact h.congr (Eventually.of_forall fun j y hy => hvEq (φ j) y (hKW hy))
  have hWsubsetN : W ⊆ Nhood := hWsubsetSmall.trans subset_closure |>.trans hsmallN
  have hnext (j : ℕ) (y : PParabolic.Space n × ℝ) (hy : y ∈ W) :
      I.iterates (k j + 1) y = q j y := by
    let kj := k j
    have hkjN : N ≤ kj := le_trans (Nat.le_add_right N j) (hkSpec j).1
    have hOldWeakW : PParabolic.IsWeakSubsolution p W (I.iterates kj) :=
      ((PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.1) p (I.iterates kj) hWsubsetN (hlateN kj hkjN)
    have hOldWeak : PParabolic.IsWeakSubsolution p
        (PParabolic.spaceTimeCylinder D s τ) (I.iterates kj) := by
      simpa only [hWcylinder] using hOldWeakW
    have hQWeak := hqWeak j
    have hQWeakCylinder : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder D s τ) (q j) := by
      simpa only [hWcylinder] using hQWeak
    have hQSuper : PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder D s τ) (q j) := by
      rcases hQWeakCylinder with ⟨hEnergy, G, hG, heq⟩
      refine ⟨hEnergy, G, hG, ?_⟩
      intro ψ hψ
      rw [heq ψ]
    have hOldC : ContinuousOn (I.iterates kj) (closure D ×ˢ Icc s τ) :=
      (I.iterates_continuous kj).mono hclosedOuter
    have hQCont : ContinuousOn (q j) (closure D ×ˢ Icc s τ) := hqContinuous j
    have hBoundary : ∀ x ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s τ,
        I.iterates kj x ≤ I.replacement kj x := by
      intro x hx
      have hxT := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.truncated_boundary_subset lo hi s τ B.topTime hτTop hx
      have hxQ : x ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime := by
        simpa only [lo, hi, s] using hxT
      have hxIdx : x ∈ PParabolic.Analysis.Comparison.comparisonBoundary
          (fun i => ((S.boxes kj).spatialLo i : ℝ))
          (fun i => ((S.boxes kj).spatialHi i : ℝ))
          ((S.boxes kj).bottom : ℝ) B.topTime := by
        dsimp only [kj]
        simpa only [hkSpec j |>.2] using hxQ
      have hface := I.replacement_boundary kj x hxIdx
      rw [hface]
    have hOrder :=
      PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order
        p D hDopen hDbounded s τ hst (I.iterates kj) (q j)
        hOldC hQCont hOldWeak hQSuper hBoundary
    have hyC : y ∈ closure D ×ˢ Icc s τ := by
      have hcl : y ∈ closure W := subset_closure hy
      rw [hWclosure] at hcl
      exact hcl
    have hactive : y.1 ∈ D ∧ y.2 ∈ Ioc s B.topTime := by
      rw [hWdef] at hy
      exact ⟨hy.1, ⟨hy.2.1, (hy.2.2.trans hτTop).le⟩⟩
    rw [I.iterates_succ kj y]
    rw [hkSpec j |>.2]
    simp only [D, lo, hi, s, PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hactive]
    have hOrder' := hOrder y hyC
    simpa only [q, kj] using max_eq_right hOrder'
  have hIndexTendsto : Tendsto (fun j => k j + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => j)
      (g := fun j => k j + 1) ?_ tendsto_id
    intro j
    exact le_trans (Nat.le_add_left j N)
      ((hkSpec j).1.trans (Nat.le_succ (k j)))
  have hAllIterSup (y : PParabolic.Space n × ℝ) (hy : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
      Tendsto (fun j => I.iterates j y) atTop (𝓝 (I.limit y)) := by
    have hmono : Monotone (fun j => I.iterates j y) := I.iterates_pointwise_mono y
    have hbounded : BddAbove (Set.range fun j => I.iterates j y) := by
      refine ⟨I.upperBound, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (I.iterates_bounds j y hy).2
    rw [I.limit_is_supremum]
    exact tendsto_atTop_ciSup hmono hbounded
  have hflimit : ∀ y ∈ W, f y = I.limit y := by
    intro y hy
    have hycl : y ∈ closure W := subset_closure hy
    have hyOuter : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B :=
      subset_closure (hWclosedOuter hycl)
    have hsubseq := (hAllIterSup y hyOuter).comp hIndexTendsto
    have hsubseqφ := hsubseq.comp hφ.tendsto_atTop
    have hiterEq : ∀ j, I.iterates (k (φ j) + 1) y = q (φ j) y :=
      fun j => hnext (φ j) y hy
    have hsubseqQ : Tendsto (fun j => q (φ j) y) atTop (𝓝 (I.limit y)) :=
      Filter.Tendsto.congr' (Eventually.of_forall fun j => hiterEq j) hsubseqφ
    have hUniformPoint := (hUniformQ {y} isCompact_singleton
      (singleton_subset_iff.mpr hy)).tendsto_at (x := y) (by simp)
    exact tendsto_nhds_unique hUniformPoint hsubseqQ
  have hUniformLimit (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (hKW : K ⊆ W) :
      TendstoUniformlyOn (fun j => q (φ j)) I.limit atTop K :=
    (hUniformQ K hK hKW).congr_right fun y hy => hflimit y (hKW hy)
  have hweakLimit : PParabolic.IsWeakSolution p W I.limit := by
    have hEq : f =ᵐ[volume.restrict W] I.limit := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with y hy
      exact hflimit y hy
    exact ((PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.2.2.1) p f I.limit hf.2 hEq
  refine ⟨Q, τ, k, φ, hτTop, hWopen, hzW, hWclosedN, hkStrict,
    (fun j => (hkSpec j).2), hkCofinal, hnext, hcommon, hφ, hUniformLimit, hweakLimit⟩

end PParabolic.Internal.TierD

open Set Filter
open scoped Topology

namespace PParabolic.Internal.TierD

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuity_small_compact_neighborhood {α : Type*}
    [PseudoMetricSpace α] [ProperSpace α] {O : Set α} (hO : IsOpen O)
    {x : α} (hx : x ∈ O) :
    ∃ V : Set α, IsOpen V ∧ IsCompact (closure V) ∧ x ∈ V ∧ closure V ⊆ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let V : Set α := Metric.ball x (ρ / 2)
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hVc : IsCompact (closure V) :=
    (isCompact_closedBall x (ρ / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hVcl : closure V ⊆ O := by
    intro y hy
    apply hball
    rw [Metric.mem_ball]
    have hdist := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)
    exact hdist.trans_lt (by linarith only [hρ])
  exact ⟨V, hVopen, hVc, Metric.mem_ball_self (half_pos hρ), hVcl⟩

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.flat_limit_continuousAt {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    {ψ : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ}
    {z : PParabolic.Space n × ℝ} {ε : ℝ}
    (F : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.FlattenedObstacle B ψ z ε) :
    ContinuousAt
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B F.modified)
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B F.modified)).limit z := by
  let ψF := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B F.modified
  let hψF := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B F.modified
  let IF := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S ψF hψF
  have hsub (k : ℕ) : PParabolic.IsWeakSubsolution p F.neighborhood (IF.iterates k) := by
    change PParabolic.IsWeakSubsolution p F.neighborhood
      ((PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S ψF hψF).iterates k)
    exact (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.weak_subsolutions_of_flattened_obstacle_iterates hn p B S ψ F).1 k
  have hlate : ∃ N : ℕ, ∀ k, N ≤ k →
      PParabolic.IsWeakSubsolution p F.neighborhood (IF.iterates k) :=
    ⟨0, fun k _ => hsub k⟩
  have hNhoodOuter : F.neighborhood ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
    intro y hy
    exact F.neighborhood_closure_subset_outer (subset_closure hy)
  obtain ⟨Q, τ, k, φ, hτTop, hWopen, hzW, hWclosed, hStrict,
      hQ, hcofinal, hnext, hmodulus, hStrictφ, hUniform, hweak⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSolution_on_noncontact_neighborhood hn p B S ψF hψF IF F.neighborhood
      F.neighborhood_isOpen hNhoodOuter z F.point_mem_neighborhood hlate
  let W := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ
  obtain ⟨V, hVopen, hVcompact, hzV, hVclosure⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuity_small_compact_neighborhood hWopen hzW
  let K : Set (PParabolic.Space n × ℝ) := closure V
  have hKcompact : IsCompact K := hVcompact
  have hKV : K ⊆ W := hVclosure
  have hReplacementContinuous (j : ℕ) :
      ContinuousOn (IF.replacement (k (φ j))) K := by
    have hFull := IF.replacement_continuous (k (φ j))
    rw [hQ (φ j)] at hFull
    apply hFull.mono
    intro y hy
    rcases y with ⟨x, t⟩
    change x ∈ closure (Analysis.Comparison.spatialBox
        (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ))) ∧
      t ∈ Icc (Q.bottom : ℝ) B.topTime
    have hyW : (x, t) ∈ W := hKV hy
    change x ∈ Analysis.Comparison.spatialBox
        (fun i => (Q.spatialLo i : ℝ)) (fun i => (Q.spatialHi i : ℝ)) ∧
      t ∈ Ioo (Q.bottom : ℝ) τ at hyW
    refine ⟨subset_closure hyW.1, ?_⟩
    exact ⟨le_of_lt hyW.2.1, (hyW.2.2.trans hτTop).le⟩
  have hFrequentlyContinuous :
      ∃ᶠ j in atTop, ContinuousOn (IF.replacement (k (φ j))) K :=
    Filter.Frequently.of_forall hReplacementContinuous
  have hLimitContinuousOn : ContinuousOn IF.limit K :=
    (hUniform K hKcompact hKV).continuousOn hFrequentlyContinuous
  have hKnhds : K ∈ 𝓝 z :=
    Filter.mem_of_superset (hVopen.mem_nhds hzV) (subset_closure)
  exact hLimitContinuousOn.continuousAt hKnhds

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuity_noncontact_late {n : ℕ}
    (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
    (hgap : ψ z < I.limit z) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
      IsCompact (closure V) ∧ closure V ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∧
      ∃ N : ℕ, ∀ k, N ≤ k → ∀ y ∈ V, ψ y < I.iterates k y := by
  let O := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B
  have hOopen : IsOpen O := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B
  have hψO : ContinuousOn ψ O := hψ.mono subset_closure
  let c : ℝ := (ψ z + I.limit z) / 2
  have hzψ : ψ z < c := by
    dsimp [c]
    linarith
  have hzI : c < I.limit z := by
    dsimp [c]
    linarith
  have hψopen : IsOpen (O ∩ ψ ⁻¹' Iio c) :=
    hψO.isOpen_inter_preimage hOopen isOpen_Iio
  obtain ⟨G, hGopen, hG⟩ :=
    (lowerSemicontinuousOn_iff_preimage_Ioi.mp I.limit_lowerSemicontinuous) c
  have hIopen : IsOpen (O ∩ I.limit ⁻¹' Ioi c) := by
    rw [hG]
    exact hOopen.inter hGopen
  let Nhood := (O ∩ ψ ⁻¹' Iio c) ∩ (O ∩ I.limit ⁻¹' Ioi c)
  have hNhoodOpen : IsOpen Nhood := hψopen.inter hIopen
  have hzNhood : z ∈ Nhood := ⟨⟨hz, hzψ⟩, ⟨hz, hzI⟩⟩
  obtain ⟨V, hVopen, hVcompact, hzV, hVclosure⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuity_small_compact_neighborhood hNhoodOpen hzNhood
  have hStrictLimit : ∀ y ∈ closure V, ψ y < I.limit y := by
    intro y hy
    have hyNhood := hVclosure hy
    rcases hyNhood with ⟨⟨_, hyψ⟩, ⟨_, hyI⟩⟩
    exact hyψ.trans hyI
  let C : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
    O ∩ {y | ψ y < I.iterates k y}
  have hCopen (k : ℕ) : IsOpen (C k) := by
    have hIterO : ContinuousOn (I.iterates k) O :=
      (I.iterates_continuous k).mono subset_closure
    let d : PParabolic.Space n × ℝ → ℝ := fun y => ψ y - I.iterates k y
    have hd : ContinuousOn d O := hψO.sub hIterO
    have hOpen := hd.isOpen_inter_preimage hOopen (isOpen_Iio (a := (0 : ℝ)))
    have hdset : d ⁻¹' Iio (0 : ℝ) = {y | ψ y < I.iterates k y} := by
      ext y
      simp only [mem_preimage, mem_Iio, Set.mem_ofPred_eq, d]
      constructor <;> intro hy <;> linarith
    change IsOpen (O ∩ {y | ψ y < I.iterates k y})
    rw [← hdset]
    exact hOpen
  have hCover : closure V ⊆ ⋃ k, C k := by
    intro y hy
    have hyO : y ∈ O := (hVclosure hy).1.1
    have hstrict := hStrictLimit y hy
    have hbounded : BddAbove (Set.range fun k => I.iterates k y) := by
      refine ⟨I.upperBound, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (I.iterates_bounds k y (subset_closure hyO)).2
    rw [I.limit_is_supremum y] at hstrict
    obtain ⟨k, hk, hiter⟩ :=
      (lt_csSup_iff hbounded (Set.range_nonempty _)).mp hstrict
    rcases hk with ⟨k, rfl⟩
    exact mem_iUnion.mpr ⟨k, ⟨hyO, hiter⟩⟩
  obtain ⟨Fset, hFset⟩ := hVcompact.elim_finite_subcover C hCopen hCover
  let N : ℕ := Fset.sup fun k => k
  have hLateOnClosure : ∀ y ∈ closure V, ψ y < I.iterates N y := by
    intro y hy
    obtain ⟨k, hkF, hyC⟩ := mem_iUnion₂.mp (hFset hy)
    have hkN : k ≤ N := by
      dsimp [N]
      exact Finset.le_sup (f := fun j : ℕ => j) hkF
    have hyIter : ψ y < I.iterates k y := by
      change y ∈ O ∧ ψ y < I.iterates k y at hyC
      exact hyC.2
    exact hyIter.trans_le (I.iterates_pointwise_mono y hkN)
  refine ⟨V, hVopen, hzV, hVcompact, ?_, ?_⟩
  · exact hVclosure.trans (by
      intro y hy
      exact hy.1.1)
  · refine ⟨N, ?_⟩
    intro k hNk y hy
    exact (hLateOnClosure y (subset_closure hy)).trans_le
      (I.iterates_pointwise_mono y hNk)

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_abs_bound {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    {hn : 1 ≤ n} {S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B}
    {ψ η : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    {hη : ContinuousOn η (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S ψ hψ)
    (J : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration hn p B S η hη) :
    ∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
      |I.limit y - J.limit y| ≤
        max |I.lowerBound| |I.upperBound| + max |J.lowerBound| |J.upperBound| := by
  intro y hy
  have hI := I.limit_bounds y hy
  have hJ := J.limit_bounds y hy
  let CI := max |I.lowerBound| |I.upperBound|
  let CJ := max |J.lowerBound| |J.upperBound|
  have hIabs : |I.limit y| ≤ CI := by
    apply abs_le.mpr
    constructor
    · have hlow : |I.lowerBound| ≤ CI := le_max_left _ _
      linarith [neg_abs_le I.lowerBound]
    · have hupp : |I.upperBound| ≤ CI := le_max_right _ _
      linarith [le_abs_self I.upperBound]
  have hJabs : |J.limit y| ≤ CJ := by
    apply abs_le.mpr
    constructor
    · have hlow : |J.lowerBound| ≤ CJ := le_max_left _ _
      linarith [neg_abs_le J.lowerBound]
    · have hupp : |J.upperBound| ≤ CJ := le_max_right _ _
      linarith [le_abs_self J.upperBound]
  calc
    |I.limit y - J.limit y| ≤ |I.limit y - 0| + |0 - J.limit y| := abs_sub_le _ _ _
    _ = |I.limit y| + |J.limit y| := by simp
    _ ≤ CI + CJ := add_le_add hIabs hJabs

theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuity_closed_nonempty {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀) :
    (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B).Nonempty := by
  refine ⟨z₀, ?_⟩
  change z₀ ∈ closure (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
  apply subset_closure
  exact B.innerClosed_subset_outerOpen (subset_closure B.point_mem_inner)

/-- For the fixed continuous obstacle and recurrent replacement sequence, the actual
increasing iterate limit is continuous on the open outer cylinder. At every
strict noncontact point, that same limit is weakly homogeneous on a neighborhood.-/
public theorem _root_.PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuousOn_iterate_limit_and_isWeakSolution_locally_off_obstacle {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    (ψ : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ) :
    let ψ₀ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B ψ
    let hψ₀ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B ψ
    let I := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S ψ₀ hψ₀
    ContinuousOn I.limit (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) ∧
      ∀ z, z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B → ψ₀ z < I.limit z →
        ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
          W ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∧ PParabolic.IsWeakSolution p W I.limit := by
  classical
  let ψ₀ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B ψ
  let hψ₀ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B ψ
  let I := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S ψ₀ hψ₀
  change ContinuousOn I.limit (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) ∧
    ∀ z, z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B → ψ₀ z < I.limit z →
      ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
        W ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∧ PParabolic.IsWeakSolution p W I.limit
  have hClosedCompact : IsCompact (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed_isCompact B
  obtain ⟨m, hm⟩ := hClosedCompact.bddBelow_image hψ₀
  obtain ⟨M, hM⟩ := hClosedCompact.bddAbove_image hψ₀
  let C := max |m| |M|
  have hψBound : ∃ C' : ℝ, ∀ y : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B, |ψ y| ≤ C' := by
    refine ⟨C, ?_⟩
    intro y
    have hlow := hm ⟨y.1, y.2, rfl⟩
    have hupp := hM ⟨y.1, y.2, rfl⟩
    have hEq : ψ₀ y.1 = ψ y := by simp [ψ₀, PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension]
    rw [← hEq]
    apply abs_le.mpr
    constructor
    · have hC : |m| ≤ C := le_max_left _ _
      linarith [neg_abs_le m]
    · have hC : |M| ≤ C := le_max_right _ _
      linarith [le_abs_self M]
  have hContAt : ∀ z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B, ContinuousAt I.limit z := by
    intro z hz
    refine (Metric.continuousAt_iff (f := I.limit) (a := z)).2 ?_
    intro ε hε
    let η : ℝ := ε / 4
    have hη : 0 < η := by dsimp [η]; linarith
    let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.flattenedObstacle B ψ hψBound z hz η hη
    have hPertCont : ContinuousAt
        (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B F.modified)
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B F.modified)).limit z :=
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.flat_limit_continuousAt hn p B S F
    let ψF := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B F.modified
    let hψF := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B F.modified
    let IF := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleReplacementIteration hn p B S ψF hψF
    have hObstaclePoint : ∀ y : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
        |ψ₀ y.1 - ψF y.1| ≤ η := by
      intro y
      have hraw := F.uniform_distance_le y
      have hFval : ψF y.1 = F.modified y := by
        simp [ψF, PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension]
      have hψval : ψ₀ y.1 = ψ y := by
        simp [ψ₀, PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension]
      rw [hψval, hFval]
      simpa only [Real.dist_eq, abs_sub_comm] using hraw
    have hObsRangeNonempty :
        (Set.range fun y : {x : PParabolic.Space n × ℝ //
          x ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B} => |ψ₀ y.1 - ψF y.1|).Nonempty := by
      rcases PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuity_closed_nonempty B with ⟨y, hy⟩
      exact ⟨|ψ₀ y - ψF y|, ⟨⟨y, hy⟩, rfl⟩⟩
    have hObsNorm : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleSupNorm B (fun y => ψ₀ y - ψF y) ≤ η := by
      unfold PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleSupNorm
      apply csSup_le hObsRangeNonempty
      rintro _ ⟨y, rfl⟩
      exact hObstaclePoint ⟨y.1, y.2⟩
    have hStable := (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacle_replacement_iteration_stability hn p B S).2.2
      ψ₀ ψF hψ₀ hψF
    have hStableBound :
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleSupNorm B (fun y => I.limit y - IF.limit y) ≤ η := by
      exact hStable.trans hObsNorm
    have hDiffBdd : BddAbove (Set.range fun y : {x : PParabolic.Space n × ℝ //
        x ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B} => |I.limit y.1 - IF.limit y.1|) := by
      refine ⟨max |I.lowerBound| |I.upperBound| +
        max |IF.lowerBound| |IF.upperBound|, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.limit_abs_bound B I IF y.1 y.2
    have hDiffPoint (y : PParabolic.Space n × ℝ)
        (hy : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
        |I.limit y - IF.limit y| ≤ η := by
      have hPoint : |I.limit y - IF.limit y| ≤
          PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleSupNorm B (fun z => I.limit z - IF.limit z) := by
        unfold PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.obstacleSupNorm
        exact le_csSup hDiffBdd ⟨⟨y, hy⟩, rfl⟩
      exact hPoint.trans hStableBound
    obtain ⟨ρ, hρ, hPertNear⟩ :=
      (Metric.continuousAt_iff (f := IF.limit) (a := z)).mp hPertCont η hη
    obtain ⟨ρO, hρO, hOball⟩ :=
      Metric.isOpen_iff.mp (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B) z hz
    refine ⟨min ρ ρO, lt_min hρ hρO, ?_⟩
    intro y hy
    have hyρ : dist y z < ρ := lt_of_lt_of_le hy (min_le_left _ _)
    have hyO : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
      hOball (Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_right _ _)))
    have hyClosed : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := subset_closure hyO
    have hmiddle : |IF.limit y - IF.limit z| < η := by
      simpa only [Real.dist_eq] using hPertNear hyρ
    have hzClosed : z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := subset_closure hz
    have hyErr : |I.limit y - IF.limit y| ≤ η := hDiffPoint y hyClosed
    have hzErr : |IF.limit z - I.limit z| ≤ η := by
      simpa only [abs_sub_comm] using hDiffPoint z hzClosed
    have htriangle : |I.limit y - I.limit z| ≤
        |I.limit y - IF.limit y| +
          (|IF.limit y - IF.limit z| + |IF.limit z - I.limit z|) := by
      have heq : I.limit y - I.limit z =
          (I.limit y - IF.limit y) +
            ((IF.limit y - IF.limit z) + (IF.limit z - I.limit z)) := by ring
      rw [heq]
      calc
        |(I.limit y - IF.limit y) +
            ((IF.limit y - IF.limit z) + (IF.limit z - I.limit z))| ≤
            |I.limit y - IF.limit y| +
              |(IF.limit y - IF.limit z) + (IF.limit z - I.limit z)| := abs_add_le _ _
        _ ≤ |I.limit y - IF.limit y| +
            (|IF.limit y - IF.limit z| + |IF.limit z - I.limit z|) := by
              have h := abs_add_le (IF.limit y - IF.limit z)
                (IF.limit z - I.limit z)
              linarith
    have hthree : |I.limit y - I.limit z| ≤ η + (η + η) := by
      calc
        |I.limit y - I.limit z| ≤
            |I.limit y - IF.limit y| +
              (|IF.limit y - IF.limit z| + |IF.limit z - I.limit z|) := htriangle
        _ ≤ η + (η + η) := by linarith
    have hthreeLt : η + (η + η) < ε := by dsimp [η]; linarith
    exact lt_of_le_of_lt hthree hthreeLt
  have hContinuousOn : ContinuousOn I.limit (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) :=
    continuousOn_of_forall_continuousAt hContAt
  refine ⟨hContinuousOn, ?_⟩
  intro z hz hgap
  obtain ⟨V, hVopen, hzV, hVcompact, hVOuter, N, hLateGap⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuity_noncontact_late hn p B S I z hz hgap
  have hStrictWeak := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.noncontact_subiterates hn p B S I
  have hLateWeak : ∃ N : ℕ, ∀ k, N ≤ k →
      PParabolic.IsWeakSubsolution p V (I.iterates k) := by
    refine ⟨N, ?_⟩
    intro k hk
    have hSubset : V ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
        {y | ψ₀ y < I.iterates k y} := by
      intro y hy
      exact ⟨hVOuter (subset_closure hy), hLateGap k hk y hy⟩
    exact ((PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.1) p (I.iterates k) hSubset
      (hStrictWeak k)
  obtain ⟨Q, τ, k, φ, hτTop, hWopen, hzW, hWclosed, hStrict, hQ,
      hcofinal, hnext, hmodulus, hStrictφ, hUniform, hWeakLimit⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSolution_on_noncontact_neighborhood hn p B S ψ₀ hψ₀ I V hVopen
      (fun y hy => hVOuter (subset_closure hy)) z hzV hLateWeak
  let W := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.CollarReplacementBox Q τ
  have hWouter : W ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
    (subset_closure.trans hWclosed).trans (subset_closure.trans hVOuter)
  exact ⟨W, hWopen, hzW, hWouter, hWeakLimit⟩

end PParabolic.Internal.TierD

end
