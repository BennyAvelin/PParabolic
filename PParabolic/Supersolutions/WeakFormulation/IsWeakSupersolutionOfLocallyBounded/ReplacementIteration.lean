/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.BoxOperator
public import PParabolic.Equation.Weak.DomainLocality
public import PParabolic.Equation.Weak.Affine.OpenDomainAddConstant
public import PParabolic.Equation.Weak.SignAndConstants
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxDirichlet
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.ClosedTopPasting
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.MinorantAndCollar
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.RecurrentBoxes
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.WeakPasting
public import PParabolic.Obstacle.Capacity.SuperToWeak
public import PParabolic.Supersolutions.Comparison.ClosedTopPasting
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-! Recurrent obstacle replacement iterations, stability estimates, and weak-subsolution properties of their subiterates.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set Filter Classical MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

private def iterationLo {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : LocalBoxFrame U u z₀}
    (Q : RationalSubbox B) : PParabolic.Space n :=
  fun i => (Q.spatialLo i : ℝ)

private def iterationHi {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : LocalBoxFrame U u z₀}
    (Q : RationalSubbox B) : PParabolic.Space n :=
  fun i => (Q.spatialHi i : ℝ)

private def iterationBottom {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : LocalBoxFrame U u z₀}
    (Q : RationalSubbox B) : ℝ :=
  (Q.bottom : ℝ)

private theorem iteration_space_subset {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} {B : LocalBoxFrame U u z₀}
    (Q : RationalSubbox B) :
    Analysis.Comparison.spatialBox (iterationLo Q) (iterationHi Q) ⊆
      Analysis.Comparison.spatialBox B.outerLo B.outerHi := by
  intro x hx i
  exact ⟨(Q.spatialLo_inside i).trans (hx i).1,
    ((hx i).2.trans (Q.spatialHi_inside i))⟩

private theorem iteration_closed_subset {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : LocalBoxFrame U u z₀)
    (Q : RationalSubbox B) :
    closure (Analysis.Comparison.spatialBox (iterationLo Q)
      (iterationHi Q)) ×ˢ
        Icc (iterationBottom Q) B.topTime ⊆ outerClosed B := by
  rw [outerClosed_eq_closedCylinder]
  intro y hy
  change y.1 ∈ closure (Analysis.Comparison.spatialBox (iterationLo Q)
      (iterationHi Q)) ∧
    y.2 ∈ Icc (iterationBottom Q) B.topTime at hy
  change y.1 ∈ closure (Analysis.Comparison.spatialBox B.outerLo B.outerHi) ∧
    y.2 ∈ Icc B.bottomTime B.topTime
  refine ⟨closure_mono (iteration_space_subset Q) hy.1, ?_⟩
  exact ⟨le_trans (le_of_lt Q.bottom_above_outer) hy.2.1, hy.2.2⟩

private theorem iteration_boundary_subset_closed {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : LocalBoxFrame U u z₀)
    (Q : RationalSubbox B) :
    Analysis.Comparison.comparisonBoundary (iterationLo Q)
      (iterationHi Q) (iterationBottom Q) B.topTime ⊆
    closure (Analysis.Comparison.spatialBox (iterationLo Q)
      (iterationHi Q)) ×ˢ Icc (iterationBottom Q) B.topTime := by
  change
    (closure (Analysis.Comparison.spatialBox (iterationLo Q)
        (iterationHi Q)) ×ˢ {iterationBottom Q} ∪
      frontier (Analysis.Comparison.spatialBox (iterationLo Q)
        (iterationHi Q)) ×ˢ Icc (iterationBottom Q) B.topTime) ⊆ _
  apply union_subset
  · exact Set.prod_mono Subset.rfl (by
      intro t ht
      simp only [mem_singleton_iff] at ht
      subst t
      exact ⟨le_rfl, Q.bottom_below_top.le⟩)
  · exact Set.prod_mono frontier_subset_closure Subset.rfl

private theorem iteration_face_subset_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : LocalBoxFrame U u z₀)
    (Q : RationalSubbox B) :
    Analysis.Comparison.comparisonBoundary (iterationLo Q)
      (iterationHi Q) (iterationBottom Q) B.topTime ⊆
        outerClosed B :=
  (iteration_boundary_subset_closed B Q).trans
    (iteration_closed_subset B Q)

private noncomputable def iterationReplacement {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (Q : RationalSubbox B)
    (f : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p (iterationLo Q) (iterationHi Q)
    Q.spatial_positive (iterationBottom Q) B.topTime
    Q.bottom_below_top f

private noncomputable def iterationNext {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (Q : RationalSubbox B)
    (v : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Supersolutions.Comparison.maxClosedTopPaste (iterationLo Q) (iterationHi Q)
    (iterationBottom Q) B.topTime v
    (iterationReplacement hn p B Q v)

private noncomputable def iterationIterates {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ) :
    ℕ → PParabolic.Space n × ℝ → ℝ
  | 0 => ψ
  | k + 1 => iterationNext hn p B (S.boxes k)
      (iterationIterates hn p B S ψ k)

private theorem iteration_dirichlet_range {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (Q : RationalSubbox B)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (Analysis.Comparison.comparisonBoundary
      (iterationLo Q) (iterationHi Q)
      (iterationBottom Q) B.topTime))
    (m M : ℝ)
    (hfm : ∀ y ∈ Analysis.Comparison.comparisonBoundary
      (iterationLo Q) (iterationHi Q)
      (iterationBottom Q) B.topTime, m ≤ f y)
    (hfM : ∀ y ∈ Analysis.Comparison.comparisonBoundary
      (iterationLo Q) (iterationHi Q)
      (iterationBottom Q) B.topTime, f y ≤ M) :
    ∀ y ∈ closure (Analysis.Comparison.spatialBox (iterationLo Q)
        (iterationHi Q)) ×ˢ
      Icc (iterationBottom Q) B.topTime,
      m ≤ iterationReplacement hn p B Q f y ∧
        iterationReplacement hn p B Q f y ≤ M := by
  let lo := iterationLo Q
  let hi := iterationHi Q
  let s := iterationBottom Q
  let face := Analysis.Comparison.comparisonBoundary lo hi s B.topTime
  let closed := closure (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s B.topTime
  let qlo := iterationReplacement hn p B Q (fun _ => m)
  let qhi := iterationReplacement hn p B Q (fun _ => M)
  have hloData : ContinuousOn (fun _ : PParabolic.Space n × ℝ => m) face :=
    continuousOn_const
  have hhiData : ContinuousOn (fun _ : PParabolic.Space n × ℝ => M) face :=
    continuousOn_const
  have hlo := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi Q.spatial_positive
    s B.topTime Q.bottom_below_top (fun _ => m) hloData
  have hhi := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi Q.spatial_positive
    s B.topTime Q.bottom_below_top (fun _ => M) hhiData
  have hconstLo : PParabolic.IsWeakSolution p
      (Analysis.Comparison.comparisonBox lo hi s B.topTime) (fun _ => m) :=
    (PParabolic.Equation.Internal.Comparison.constant_parabolic p
      (Analysis.Comparison.comparisonBox lo hi s B.topTime) m).2
  have hconstHi : PParabolic.IsWeakSolution p
      (Analysis.Comparison.comparisonBox lo hi s B.topTime) (fun _ => M) :=
    (PParabolic.Equation.Internal.Comparison.constant_parabolic p
      (Analysis.Comparison.comparisonBox lo hi s B.topTime) M).2
  have hloEq : ∀ y ∈ closed, qlo y = m := by
    intro y hy
    exact (hlo.2.2.2.1 (fun _ => m) continuousOn_const hconstLo
      (by intro z hz; rfl)) y hy
  have hhiEq : ∀ y ∈ closed, qhi y = M := by
    intro y hy
    exact (hhi.2.2.2.1 (fun _ => M) continuousOn_const hconstHi
      (by intro z hz; rfl)) y hy
  have hlowOrder : ∀ y ∈ closed, qlo y ≤
      iterationReplacement hn p B Q f y := by
    have h := hlo.2.2.2.2 f hf hfm
    simpa only [qlo, iterationReplacement, lo, hi, s, face, closed,
      PParabolic.Dirichlet.Comparison.closedComparisonBox, PParabolic.Analysis.Comparison.spatialBox] using h
  have huppOrder : ∀ y ∈ closed,
      iterationReplacement hn p B Q f y ≤ qhi y := by
    have h := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi Q.spatial_positive
      s B.topTime Q.bottom_below_top f hf
    have horder := h.2.2.2.2 (fun _ => M) hhiData hfM
    simpa only [qhi, iterationReplacement, lo, hi, s, face, closed,
      PParabolic.Dirichlet.Comparison.closedComparisonBox, PParabolic.Analysis.Comparison.spatialBox] using horder
  intro y hy
  have hlow := hlowOrder y hy
  have hupp := huppOrder y hy
  rw [hloEq y hy] at hlow
  rw [hhiEq y hy] at hupp
  exact ⟨hlow, hupp⟩

private theorem iteration_continuous {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B)) :
    ∀ k, ContinuousOn (iterationIterates hn p B S ψ k)
      (outerClosed B) := by
  intro k
  induction k with
  | zero => simpa only [iterationIterates] using hψ
  | succ k ih =>
    let Q := S.boxes k
    let lo := iterationLo Q
    let hi := iterationHi Q
    let s := iterationBottom Q
    let v := iterationIterates hn p B S ψ k
    let q := iterationReplacement hn p B Q v
    have hvOuter := ih
    have hvC : ContinuousOn v
        (closure (Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
          Icc B.bottomTime B.topTime) := by
      simpa only [outerClosed_eq_closedCylinder] using hvOuter
    have hfaceSub := iteration_face_subset_outer B Q
    have hf : ContinuousOn v (Analysis.Comparison.comparisonBoundary lo hi s B.topTime) :=
      hvOuter.mono (by simpa only [lo, hi, s] using hfaceSub)
    have hDir := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi Q.spatial_positive
      s B.topTime Q.bottom_below_top v hf
    have hqC : ContinuousOn q
        (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s B.topTime) := by
      simpa only [q, iterationReplacement, lo, hi, s,
        PParabolic.Dirichlet.Comparison.closedComparisonBox, PParabolic.Analysis.Comparison.spatialBox] using hDir.1
    have hPaste := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.closed_top_paste_continuous_and_bounds B lo hi s
      (iteration_space_subset Q) Q.bottom_above_outer.le
      Q.bottom_below_top v q hvC hqC
    have hboundary : ∀ y ∈ Analysis.Comparison.comparisonBoundary lo hi s B.topTime,
        q y ≤ v y := by
      intro y hy
      exact (hDir.2.2.1 y hy).le
    have hnew := hPaste.1 hboundary
    simpa only [iterationIterates, iterationNext,
      Q, lo, hi, s, v, q, outerClosed_eq_closedCylinder] using hnew

private theorem iteration_bounds {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B)) :
    ∃ m M : ℝ, (∀ y ∈ outerClosed B, m ≤ ψ y ∧ ψ y ≤ M) ∧
      ∀ k (y : PParabolic.Space n × ℝ), y ∈ outerClosed B →
        m ≤ iterationIterates hn p B S ψ k y ∧
          iterationIterates hn p B S ψ k y ≤ M := by
  let K := outerClosed B
  have hK : IsCompact K := outerClosed_isCompact B
  obtain ⟨m, hm⟩ := hK.bddBelow_image hψ
  obtain ⟨M, hM⟩ := hK.bddAbove_image hψ
  have hψBounds : ∀ y ∈ K, m ≤ ψ y ∧ ψ y ≤ M := by
    intro y hy
    have hyImage : ψ y ∈ ψ '' K := ⟨y, hy, rfl⟩
    exact ⟨hm hyImage, hM hyImage⟩
  refine ⟨m, M, hψBounds, ?_⟩
  intro k
  induction k with
  | zero =>
    intro y hyOuter
    simpa only [iterationIterates] using hψBounds y hyOuter
  | succ k ih =>
    intro y hyOuter
    let Q := S.boxes k
    let lo := iterationLo Q
    let hi := iterationHi Q
    let s := iterationBottom Q
    let v := iterationIterates hn p B S ψ k
    let q := iterationReplacement hn p B Q v
    have hvContinuous := iteration_continuous hn p B S ψ hψ k
    have hfaceBounds : ∀ y ∈ Analysis.Comparison.comparisonBoundary lo hi s B.topTime,
        m ≤ v y ∧ v y ≤ M := by
      intro y hface
      apply ih y
      exact (iteration_face_subset_outer B Q) (by simpa only [lo, hi, s] using hface)
    have hf : ContinuousOn v (Analysis.Comparison.comparisonBoundary lo hi s B.topTime) :=
      hvContinuous.mono (iteration_face_subset_outer B Q)
    have hqBounds := iteration_dirichlet_range hn p B Q v hf m M
      (fun y hy => (hfaceBounds y hy).1) (fun y hy => (hfaceBounds y hy).2)
    rw [iterationIterates]
    change m ≤ PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q y ∧
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q y ≤ M
    by_cases hActive : y.1 ∈ Analysis.Comparison.spatialBox lo hi ∧ y.2 ∈ Ioc s B.topTime
    · simp only [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hActive]
      have hyClosed : y ∈ closure (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s B.topTime := by
        exact ⟨subset_closure hActive.1, ⟨le_of_lt hActive.2.1, hActive.2.2⟩⟩
      exact ⟨(ih y hyOuter).1.trans (le_max_left _ _),
        max_le (ih y hyOuter).2 (hqBounds y hyClosed).2⟩
    · simp only [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_neg hActive]
      exact ih y hyOuter

private theorem iteration_step_mono {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ) :
    ∀ k y, iterationIterates hn p B S ψ k y ≤
      iterationIterates hn p B S ψ (k + 1) y := by
  intro k y
  rw [iterationIterates]
  let Q := S.boxes k
  let lo := iterationLo Q
  let hi := iterationHi Q
  let s := iterationBottom Q
  let v := iterationIterates hn p B S ψ k
  let q := iterationReplacement hn p B Q v
  by_cases hy : y.1 ∈ Analysis.Comparison.spatialBox lo hi ∧ y.2 ∈ Ioc s B.topTime
  · simp only [iterationNext, Q, lo, hi, s,
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hy]
    exact le_max_left _ _
  · simp only [iterationNext, Q, lo, hi, s,
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_neg hy]
    rfl

/-- Fixed obstacle iteration output
for one outer frame and one recurrent enumeration. The replacement at stage `k`
is the selected Dirichlet solution with boundary `iterates k`; the next iterate is
the literal top-inclusive max paste. All data and bounds are shared by every
consumer of this structure.-/
public structure ObstacleReplacementIteration {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B)) where
  /-- the fixed lower numerical bound. -/
  lowerBound : ℝ
  /-- the fixed upper numerical bound. -/
  upperBound : ℝ
  /-- the actual obstacle replacement iterates. -/
  iterates : ℕ → PParabolic.Space n × ℝ → ℝ
  /-- the actual canonical homogeneous replacements. -/
  replacement : ℕ → PParabolic.Space n × ℝ → ℝ
  /-- the real pointwise supremum of the iterates. -/
  limit : PParabolic.Space n × ℝ → ℝ
  /-- the first iterate is the prescribed obstacle. -/
  iterates_zero : iterates 0 = ψ
  /-- the exact owned top-inclusive max recurrence. -/
  iterates_succ : ∀ k y, iterates (k + 1) y =
    PParabolic.Supersolutions.Comparison.maxClosedTopPaste
      (fun i => ((S.boxes k).spatialLo i : ℝ))
      (fun i => ((S.boxes k).spatialHi i : ℝ))
      ((S.boxes k).bottom : ℝ) B.topTime (iterates k) (replacement k) y
  /-- each replacement is the one canonical operator output. -/
  replacement_is_canonical : ∀ k, replacement k =
    PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p
      (fun i => ((S.boxes k).spatialLo i : ℝ))
      (fun i => ((S.boxes k).spatialHi i : ℝ))
      (S.boxes k).spatial_positive
      ((S.boxes k).bottom : ℝ) B.topTime (S.boxes k).bottom_below_top (iterates k)
  /-- each fixed replacement is continuous through the common top. -/
  replacement_continuous : ∀ k, ContinuousOn (replacement k)
    (closure (Analysis.Comparison.spatialBox
      (fun i => ((S.boxes k).spatialLo i : ℝ))
      (fun i => ((S.boxes k).spatialHi i : ℝ))) ×ˢ
      Icc ((S.boxes k).bottom : ℝ) B.topTime)
  /-- each fixed replacement is weakly homogeneous inside. -/
  replacement_weak : ∀ k, PParabolic.IsWeakSolution p
    (Analysis.Comparison.comparisonBox
      (fun i => ((S.boxes k).spatialLo i : ℝ))
      (fun i => ((S.boxes k).spatialHi i : ℝ))
      ((S.boxes k).bottom : ℝ) B.topTime) (replacement k)
  /-- replacement data match on bottom and lateral faces. -/
  replacement_boundary : ∀ k y,
    y ∈ Analysis.Comparison.comparisonBoundary
      (fun i => ((S.boxes k).spatialLo i : ℝ))
      (fun i => ((S.boxes k).spatialHi i : ℝ))
      ((S.boxes k).bottom : ℝ) B.topTime → replacement k y = iterates k y
  /-- every iterate is continuous on the whole closed cylinder through `T`. -/
  iterates_continuous : ∀ k, ContinuousOn (iterates k) (outerClosed B)
  /-- the replacement witnesses share the obstacle's range. -/
  replacement_bounds : ∀ k y,
    y ∈ closure (Analysis.Comparison.spatialBox
      (fun i => ((S.boxes k).spatialLo i : ℝ))
      (fun i => ((S.boxes k).spatialHi i : ℝ))) ×ˢ
      Icc ((S.boxes k).bottom : ℝ) B.topTime →
    lowerBound ≤ replacement k y ∧ replacement k y ≤ upperBound
  /-- all actual iterates lie in the obstacle's fixed numerical range. -/
  iterates_bounds : ∀ k y, y ∈ outerClosed B →
    lowerBound ≤ iterates k y ∧ iterates k y ≤ upperBound
  /-- the same iterates increase pointwise. -/
  iterates_pointwise_mono : ∀ y, Monotone (fun k => iterates k y)
  /-- the fixed limit is the real supremum of those iterates. -/
  limit_is_supremum : ∀ y, limit y = sSup (Set.range fun k => iterates k y)
  /-- the limit inherits the numerical range on the closed cylinder. -/
  limit_bounds : ∀ y, y ∈ outerClosed B →
    lowerBound ≤ limit y ∧ limit y ≤ upperBound
  /-- the real supremum is lower semicontinuous on the open outer cylinder. -/
  limit_lowerSemicontinuous : LowerSemicontinuousOn limit (outerOpen B)

/-- Construct the fixed
top-inclusive Dirichlet replacement iteration, its continuous homogeneous witnesses,
the inherited numerical range, and its real lower-semicontinuous supremum.-/
private theorem iteration_exists {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B)) :
    Nonempty (ObstacleReplacementIteration hn p B S ψ hψ) := by
  classical
  let iterates := iterationIterates hn p B S ψ
  have hiterContinuous := iteration_continuous hn p B S ψ hψ
  obtain ⟨m, M, hψBounds, hiterBounds⟩ :=
    iteration_bounds hn p B S ψ hψ
  let replacement : ℕ → PParabolic.Space n × ℝ → ℝ := fun k =>
    iterationReplacement hn p B (S.boxes k) (iterates k)
  let limit : PParabolic.Space n × ℝ → ℝ := fun y => ⨆ k, iterates k y
  have hReplacementCanonical (k : ℕ) : replacement k =
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p
        (fun i => ((S.boxes k).spatialLo i : ℝ))
        (fun i => ((S.boxes k).spatialHi i : ℝ))
        (S.boxes k).spatial_positive
        ((S.boxes k).bottom : ℝ) B.topTime (S.boxes k).bottom_below_top
        (iterates k) := by
    rfl
  have hReplacementData (k : ℕ) : ContinuousOn (iterates k)
      (Analysis.Comparison.comparisonBoundary
        (iterationLo (S.boxes k)) (iterationHi (S.boxes k))
        (iterationBottom (S.boxes k)) B.topTime) := by
    exact (hiterContinuous k).mono (iteration_face_subset_outer B (S.boxes k))
  have hDirichlet (k : ℕ) := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p
      (iterationLo (S.boxes k)) (iterationHi (S.boxes k))
      (S.boxes k).spatial_positive
      (iterationBottom (S.boxes k)) B.topTime
      (S.boxes k).bottom_below_top (iterates k) (hReplacementData k)
  have hReplacementBounds (k : ℕ) : ∀ y,
      y ∈ closure (Analysis.Comparison.spatialBox
        (iterationLo (S.boxes k)) (iterationHi (S.boxes k))) ×ˢ
        Icc (iterationBottom (S.boxes k)) B.topTime →
      m ≤ replacement k y ∧ replacement k y ≤ M := by
    apply iteration_dirichlet_range hn p B (S.boxes k) (iterates k)
      (hReplacementData k) m M
    · intro y hy
      exact (hiterBounds k y
        ((iteration_face_subset_outer B (S.boxes k)) hy)).1
    · intro y hy
      exact (hiterBounds k y
        ((iteration_face_subset_outer B (S.boxes k)) hy)).2
  have hReplacementBoundary (k : ℕ) (y : PParabolic.Space n × ℝ)
      (hy : y ∈ Analysis.Comparison.comparisonBoundary
        (iterationLo (S.boxes k)) (iterationHi (S.boxes k))
        (iterationBottom (S.boxes k)) B.topTime) :
      replacement k y = iterates k y :=
    (hDirichlet k).2.2.1 y hy
  have hStepMono (k : ℕ) (y : PParabolic.Space n × ℝ) :
      iterates k y ≤ iterates (k + 1) y := by
    exact iteration_step_mono hn p B S ψ k y
  have hPointwiseMono (y : PParabolic.Space n × ℝ) :
      Monotone (fun k => iterates k y) := by
    exact monotone_nat_of_le_succ (fun k => hStepMono k y)
  have hLimitSup (y : PParabolic.Space n × ℝ) :
      limit y = sSup (Set.range fun k => iterates k y) := by
    simp only [limit, ← sSup_range]
  have hLimitBounds (y : PParabolic.Space n × ℝ)
      (hy : y ∈ outerClosed B) :
      m ≤ limit y ∧ limit y ≤ M := by
    have hbounded : BddAbove (Set.range fun k => iterates k y) :=
      ⟨M, by rintro x ⟨k, rfl⟩; exact (hiterBounds k y hy).2⟩
    have hzero : iterates 0 y ≤ limit y := by
      change iterates 0 y ≤ ⨆ k, iterates k y
      rw [← sSup_range]
      exact le_csSup hbounded ⟨0, rfl⟩
    have hupper : limit y ≤ M := by
      change (⨆ k, iterates k y) ≤ M
      rw [← sSup_range]
      apply csSup_le (Set.range_nonempty _)
      rintro x ⟨k, rfl⟩
      exact (hiterBounds k y hy).2
    rw [show iterates 0 y = ψ y by rfl] at hzero
    exact ⟨(hψBounds y hy).1.trans hzero, hupper⟩
  have hLimitLsc : LowerSemicontinuousOn limit (outerOpen B) := by
    rw [lowerSemicontinuousOn_iff]
    intro x hx
    rw [lowerSemicontinuousWithinAt_iff]
    intro a ha
    have hboundedX : BddAbove (Set.range fun k => iterates k x) :=
      ⟨M, by
        rintro y ⟨k, rfl⟩
        exact (hiterBounds k x (subset_closure hx)).2⟩
    rw [hLimitSup x] at ha
    obtain ⟨k, hk, hak⟩ :=
      (lt_csSup_iff hboundedX (Set.range_nonempty _)).mp ha
    rcases hk with ⟨k, rfl⟩
    have hcontinuous : ContinuousOn (iterates k) (outerOpen B) :=
      (hiterContinuous k).mono subset_closure
    have heventually : ∀ᶠ y in 𝓝[outerOpen B] x,
        a < iterates k y :=
      (hcontinuous x hx).eventually (isOpen_Ioi.mem_nhds hak)
    filter_upwards [heventually, self_mem_nhdsWithin] with y hy hyo
    have hboundedY : BddAbove (Set.range fun j => iterates j y) :=
      ⟨M, by
        rintro v ⟨j, rfl⟩
        exact (hiterBounds j y (subset_closure hyo)).2⟩
    have hIterLe : iterates k y ≤ limit y := by
      change iterates k y ≤ ⨆ j, iterates j y
      rw [← sSup_range]
      exact le_csSup hboundedY ⟨k, rfl⟩
    exact hy.trans_le hIterLe
  refine ⟨?_⟩
  refine ⟨m, M, iterates, replacement, limit, ?_, ?_, hReplacementCanonical,
    ?_, ?_, hReplacementBoundary, hiterContinuous, hReplacementBounds,
    hiterBounds, hPointwiseMono, hLimitSup, hLimitBounds, hLimitLsc⟩
  · rfl
  · intro k y
    rfl
  · intro k
    exact (hDirichlet k).1
  · intro k
    exact (hDirichlet k).2.1

/-- The full iteration data and
all of its witness, range, monotonicity, supremum, and semicontinuity properties
exist for the prescribed obstacle and the same recurrent sequence.-/
public theorem nonempty_obstacle_replacement_iteration {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B)) :
    Nonempty (ObstacleReplacementIteration hn p B S ψ hψ) :=
  iteration_exists hn p B S ψ hψ


/-- The one fixed iteration for
the supplied obstacle. For a perturbed obstacle, apply this definition again
with the same frame and recurrent sequence.-/
public noncomputable def obstacleReplacementIteration {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B)) :
    ObstacleReplacementIteration hn p B S ψ hψ :=
  Classical.choice (nonempty_obstacle_replacement_iteration hn p B S ψ hψ)


/-- The supremum norm of a real-valued function on the closed outer working
cylinder.-/
def obstacleSupNorm {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (f : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  sSup (Set.range fun z : {y : PParabolic.Space n × ℝ //
      y ∈ outerClosed B} => |f z.1|)


private def lo {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : LocalBoxFrame U u z₀}
    (S : RecurrentRationalBoxes B) (k : ℕ) : PParabolic.Space n :=
  fun i => ((S.boxes k).spatialLo i : ℝ)

private def hi {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : LocalBoxFrame U u z₀}
    (S : RecurrentRationalBoxes B) (k : ℕ) : PParabolic.Space n :=
  fun i => ((S.boxes k).spatialHi i : ℝ)

private def bottom {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    {B : LocalBoxFrame U u z₀}
    (S : RecurrentRationalBoxes B) (k : ℕ) : ℝ :=
  ((S.boxes k).bottom : ℝ)

private theorem replacementClosed_subset_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B) (k : ℕ) :
    closure (Analysis.Comparison.spatialBox (lo S k) (hi S k)) ×ˢ
        Icc (bottom S k) B.topTime ⊆ outerClosed B := by
  rw [outerClosed_eq_closedCylinder]
  intro y hy
  change y.1 ∈ closure (Analysis.Comparison.spatialBox (lo S k) (hi S k)) ∧
    y.2 ∈ Icc (bottom S k) B.topTime at hy
  refine ⟨closure_mono ?_ hy.1, ?_⟩
  · intro x hx i
    have hq := (S.boxes k).spatialLo_inside i
    have hq' := (S.boxes k).spatialHi_inside i
    exact ⟨lt_trans hq (hx i).1, lt_trans (hx i).2 hq'⟩
  · exact ⟨le_trans (le_of_lt (S.boxes k).bottom_above_outer) hy.2.1,
      hy.2.2⟩

private theorem replacementFace_subset_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B) (k : ℕ) :
    Analysis.Comparison.comparisonBoundary (lo S k) (hi S k)
      (bottom S k) B.topTime ⊆ outerClosed B := by
  intro y hy
  rcases y with ⟨x, t⟩
  have hclosed : x ∈ closure (Analysis.Comparison.spatialBox (lo S k) (hi S k)) ∧
      t ∈ Icc (bottom S k) B.topTime := by
    change (x ∈ closure (Analysis.Comparison.spatialBox (lo S k) (hi S k)) ∧
        t = bottom S k) ∨
      (x ∈ frontier (Analysis.Comparison.spatialBox (lo S k) (hi S k)) ∧
        t ∈ Icc (bottom S k) B.topTime) at hy
    rcases hy with ⟨hx, ht⟩ | ⟨hx, ht⟩
    · subst t
      exact ⟨hx, ⟨le_rfl, (S.boxes k).bottom_below_top.le⟩⟩
    · exact ⟨frontier_subset_closure hx, ht⟩
  exact replacementClosed_subset_outer B S k hclosed

private theorem closed_nonempty {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} (B : LocalBoxFrame U u z₀) :
    (outerClosed B).Nonempty := by
  refine ⟨z₀, ?_⟩
  apply subset_closure
  apply B.innerClosed_subset_outerOpen
  exact subset_closure B.point_mem_inner

private theorem sSup_mono {f g : ℕ → ℝ}
    (hg : BddAbove (Set.range g))
    (hfg : ∀ k, f k ≤ g k) : sSup (Set.range f) ≤ sSup (Set.range g) := by
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨k, rfl⟩
  exact (hfg k).trans (le_csSup hg ⟨k, rfl⟩)

private theorem sSup_add_bdd {f : ℕ → ℝ} {c : ℝ}
    (hf : BddAbove (Set.range f)) :
    BddAbove (Set.range fun k => f k + c) := by
  rcases hf with ⟨M, hM⟩
  refine ⟨M + c, ?_⟩
  rintro x ⟨k, rfl⟩
  linarith [hM ⟨k, rfl⟩]

private theorem sSup_add {f : ℕ → ℝ} {c : ℝ}
    (hf : BddAbove (Set.range f)) :
    sSup (Set.range fun k => f k + c) = sSup (Set.range f) + c := by
  have hfc := sSup_add_bdd (c := c) hf
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro x ⟨k, rfl⟩
    have hk := le_csSup hf ⟨k, rfl⟩
    linarith
  · have hle : sSup (Set.range f) ≤ sSup (Set.range fun k => f k + c) - c := by
      apply csSup_le (Set.range_nonempty _)
      rintro x ⟨k, rfl⟩
      have hk := le_csSup hfc ⟨k, rfl⟩
      linarith
    linarith

private theorem dirichlet_add_constant {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n)
    (hwidth : ∀ i, lo i < hi i) (s T : ℝ) (htime : s < T)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T)) (c : ℝ) :
    ∀ z ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox lo hi s T,
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi hwidth s T htime
        (fun y => f y + c) z =
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi hwidth s T htime f z + c := by
  intro z hz
  let q := PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi hwidth s T htime f
  have hq := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi hwidth s T htime f hf
  have hfc : ContinuousOn (fun y => f y + c) (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T) :=
    hf.add_const c
  have hqc := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi hwidth s T htime
    (fun y => f y + c) hfc
  have hqCont : ContinuousOn (fun y => q y + c)
      (PParabolic.Dirichlet.Comparison.closedComparisonBox lo hi s T) := hq.1.add_const c
  have hOpenEq : PParabolic.Analysis.Comparison.comparisonBox lo hi s T =
      PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s T := by
    ext ⟨x, t⟩
    rfl
  have hqWeakCyl : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s T) q := by
    rw [← hOpenEq]
    exact hq.2.1
  have hqShiftWeakCyl :=
    PParabolic.Obstacle.Internal.Comparison.weak_solution_add_constant_source hqWeakCyl c
  have hqShiftWeak : PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) (fun y => q y + c) := by
    rw [hOpenEq]
    exact hqShiftWeakCyl
  have hqShiftBoundary : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T,
      (q y + c) = (f y + c) := by
    intro y hy
    rw [show q y = f y from hq.2.2.1 y hy]
  have hUnique := hqc.2.2.2.1 (fun y => q y + c) hqCont hqShiftWeak
    hqShiftBoundary
  exact hUnique z hz

private theorem dirichlet_congr {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n)
    (hwidth : ∀ i, lo i < hi i) (s T : ℝ) (htime : s < T)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T))
    (hg : ContinuousOn g (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T))
    (hfg : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, f y = g y) :
    ∀ z ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox lo hi s T,
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi hwidth s T htime f z =
        PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi hwidth s T htime g z := by
  intro z hz
  have hq := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi hwidth s T htime f hf
  have hqg := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi hwidth s T htime g hg
  have hboundary : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T,
      PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi hwidth s T htime g y = f y := by
    intro y hy
    rw [hqg.2.2.1 y hy, hfg y hy]
  exact hq.2.2.2.1
    (PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p lo hi hwidth s T htime g)
    hqg.1 hqg.2.1 hboundary z hz

private theorem iteration_order {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ η : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B))
    (hη : ContinuousOn η (outerClosed B))
    (horder : ∀ z ∈ outerClosed B, ψ z ≤ η z) :
    (∀ k z, z ∈ outerClosed B →
      (obstacleReplacementIteration hn p B S ψ hψ).iterates k z ≤
        (obstacleReplacementIteration hn p B S η hη).iterates k z) ∧
    (∀ z, z ∈ outerClosed B →
      (obstacleReplacementIteration hn p B S ψ hψ).limit z ≤
        (obstacleReplacementIteration hn p B S η hη).limit z) := by
  let Iψ := obstacleReplacementIteration hn p B S ψ hψ
  let Iη := obstacleReplacementIteration hn p B S η hη
  have hIter : ∀ k z, z ∈ outerClosed B →
      Iψ.iterates k z ≤ Iη.iterates k z := by
    intro k
    induction k with
    | zero =>
        intro z hz
        rw [Iψ.iterates_zero, Iη.iterates_zero]
        exact horder z hz
    | succ k ih =>
        intro z hz
        have hOld := ih z hz
        rw [Iψ.iterates_succ k z, Iη.iterates_succ k z]
        let lo := lo S k
        let hi := hi S k
        let s := bottom S k
        let face := Analysis.Comparison.comparisonBoundary lo hi s B.topTime
        let closed := closure (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s B.topTime
        have hψFace : ContinuousOn (Iψ.iterates k) face :=
          (Iψ.iterates_continuous k).mono (replacementFace_subset_outer B S k)
        have hηFace : ContinuousOn (Iη.iterates k) face :=
          (Iη.iterates_continuous k).mono (replacementFace_subset_outer B S k)
        have hFaceOrder : ∀ y ∈ face, Iψ.iterates k y ≤ Iη.iterates k y := by
          intro y hy
          exact ih y (replacementFace_subset_outer B S k hy)
        have hDirichlet := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec hn p lo hi (S.boxes k).spatial_positive
          s B.topTime (S.boxes k).bottom_below_top (Iψ.iterates k) hψFace
        have hQOrder : ∀ y ∈ closed, Iψ.replacement k y ≤ Iη.replacement k y := by
          intro y hy
          have hq := hDirichlet.2.2.2.2 (Iη.iterates k) hηFace hFaceOrder y hy
          rw [Iψ.replacement_is_canonical k, Iη.replacement_is_canonical k]
          exact hq
        by_cases hactive :
            z.1 ∈ Analysis.Comparison.spatialBox
                (fun i => ((S.boxes k).spatialLo i : ℝ))
                (fun i => ((S.boxes k).spatialHi i : ℝ)) ∧
              z.2 ∈ Ioc ((S.boxes k).bottom : ℝ) B.topTime
        · simp only [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hactive]
          have hyclosed : z ∈ closed := by
            exact ⟨subset_closure hactive.1, ⟨le_of_lt hactive.2.1, hactive.2.2⟩⟩
          exact max_le_max hOld (hQOrder z hyclosed)
        · simp only [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_neg hactive]
          exact hOld
  have hLimit : ∀ z, z ∈ outerClosed B → Iψ.limit z ≤ Iη.limit z := by
    intro z hz
    rw [Iψ.limit_is_supremum z, Iη.limit_is_supremum z]
    apply sSup_mono
    · exact ⟨Iη.upperBound, by
        rintro x ⟨k, rfl⟩
        exact (Iη.iterates_bounds k z hz).2⟩
    · intro k
      exact hIter k z hz
  simpa only [Iψ, Iη] using And.intro hIter hLimit

private theorem iteration_shift {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B)) (c : ℝ) :
    (∀ k z, z ∈ outerClosed B →
      (obstacleReplacementIteration hn p B S (fun y => ψ y + c) (hψ.add_const c)).iterates k z =
        (obstacleReplacementIteration hn p B S ψ hψ).iterates k z + c) ∧
    (∀ z, z ∈ outerClosed B →
      (obstacleReplacementIteration hn p B S (fun y => ψ y + c) (hψ.add_const c)).limit z =
        (obstacleReplacementIteration hn p B S ψ hψ).limit z + c) := by
  let I := obstacleReplacementIteration hn p B S ψ hψ
  let Ic := obstacleReplacementIteration hn p B S (fun y => ψ y + c) (hψ.add_const c)
  have hIter : ∀ k z, z ∈ outerClosed B →
      Ic.iterates k z = I.iterates k z + c := by
    intro k
    induction k with
    | zero =>
        intro z hz
        rw [Ic.iterates_zero, I.iterates_zero]
    | succ k ih =>
        intro z hz
        rw [Ic.iterates_succ k z, I.iterates_succ k z]
        by_cases hactive :
            z.1 ∈ Analysis.Comparison.spatialBox
                (fun i => ((S.boxes k).spatialLo i : ℝ))
                (fun i => ((S.boxes k).spatialHi i : ℝ)) ∧
              z.2 ∈ Ioc ((S.boxes k).bottom : ℝ) B.topTime
        · have hClosed : z ∈
              closure (Analysis.Comparison.spatialBox (lo S k) (hi S k)) ×ˢ
                Icc (bottom S k) B.topTime := by
            exact ⟨subset_closure hactive.1,
              ⟨le_of_lt hactive.2.1, hactive.2.2⟩⟩
          have hFace : ContinuousOn (I.iterates k)
              (Analysis.Comparison.comparisonBoundary (lo S k) (hi S k)
                (bottom S k) B.topTime) :=
            (I.iterates_continuous k).mono (replacementFace_subset_outer B S k)
          have hIcFace : ContinuousOn (Ic.iterates k)
              (Analysis.Comparison.comparisonBoundary (lo S k) (hi S k)
                (bottom S k) B.topTime) :=
            (Ic.iterates_continuous k).mono (replacementFace_subset_outer B S k)
          have hShiftFace : ContinuousOn (fun y => I.iterates k y + c)
              (Analysis.Comparison.comparisonBoundary (lo S k) (hi S k)
                (bottom S k) B.topTime) := hFace.add_const c
          have hFaceEq : ∀ y ∈ Analysis.Comparison.comparisonBoundary
              (lo S k) (hi S k) (bottom S k) B.topTime,
              Ic.iterates k y = I.iterates k y + c := by
            intro y hy
            exact ih y (replacementFace_subset_outer B S k hy)
          have hqShift : Ic.replacement k z = I.replacement k z + c := by
            calc
              Ic.replacement k z = PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p
                  (fun i => ((S.boxes k).spatialLo i : ℝ))
                  (fun i => ((S.boxes k).spatialHi i : ℝ))
                  (S.boxes k).spatial_positive
                  ((S.boxes k).bottom : ℝ) B.topTime (S.boxes k).bottom_below_top
                  (Ic.iterates k) z := by rw [Ic.replacement_is_canonical k]
              _ = PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p
                    (fun i => ((S.boxes k).spatialLo i : ℝ))
                    (fun i => ((S.boxes k).spatialHi i : ℝ))
                    (S.boxes k).spatial_positive
                    ((S.boxes k).bottom : ℝ) B.topTime (S.boxes k).bottom_below_top
                    (fun y => I.iterates k y + c) z :=
                dirichlet_congr hn p
                  (fun i => ((S.boxes k).spatialLo i : ℝ))
                  (fun i => ((S.boxes k).spatialHi i : ℝ))
                  (S.boxes k).spatial_positive ((S.boxes k).bottom : ℝ) B.topTime
                  (S.boxes k).bottom_below_top (Ic.iterates k)
                  (fun y => I.iterates k y + c) hIcFace hShiftFace hFaceEq z hClosed
              _ = PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p
                    (fun i => ((S.boxes k).spatialLo i : ℝ))
                    (fun i => ((S.boxes k).spatialHi i : ℝ))
                    (S.boxes k).spatial_positive
                    ((S.boxes k).bottom : ℝ) B.topTime (S.boxes k).bottom_below_top
                    (I.iterates k) z + c :=
                dirichlet_add_constant hn p
                  (fun i => ((S.boxes k).spatialLo i : ℝ))
                  (fun i => ((S.boxes k).spatialHi i : ℝ))
                  (S.boxes k).spatial_positive ((S.boxes k).bottom : ℝ) B.topTime
                  (S.boxes k).bottom_below_top (I.iterates k) hFace c z hClosed
              _ = I.replacement k z + c := by rw [I.replacement_is_canonical k]
          simp only [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hactive]
          rw [ih z hz, hqShift]
          rcases le_total (I.iterates k z) (I.replacement k z) with h | h
          · calc
              max (I.iterates k z + c) (I.replacement k z + c) =
                  I.replacement k z + c :=
                max_eq_right (by linarith)
              _ = max (I.iterates k z) (I.replacement k z) + c := by
                rw [max_eq_right h]
          · calc
              max (I.iterates k z + c) (I.replacement k z + c) =
                  I.iterates k z + c :=
                max_eq_left (by linarith)
              _ = max (I.iterates k z) (I.replacement k z) + c := by
                rw [max_eq_left h]
        · simp only [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_neg hactive]
          exact ih z hz
  have hLimit : ∀ z, z ∈ outerClosed B → Ic.limit z = I.limit z + c := by
    intro z hz
    rw [Ic.limit_is_supremum z, I.limit_is_supremum z]
    have hfun : (fun k => Ic.iterates k z) = fun k => I.iterates k z + c := by
      funext k
      exact hIter k z hz
    rw [hfun]
    apply sSup_add
    exact ⟨I.upperBound, by
      rintro x ⟨k, rfl⟩
      exact (I.iterates_bounds k z hz).2⟩
  simpa only [I, Ic] using And.intro hIter hLimit

private theorem supNorm_stability {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ η : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (outerClosed B))
    (hη : ContinuousOn η (outerClosed B)) :
    obstacleSupNorm B
        (fun z => (obstacleReplacementIteration hn p B S ψ hψ).limit z -
          (obstacleReplacementIteration hn p B S η hη).limit z) ≤
      obstacleSupNorm B (fun z => ψ z - η z) := by
  let Iψ := obstacleReplacementIteration hn p B S ψ hψ
  let Iη := obstacleReplacementIteration hn p B S η hη
  let R := obstacleSupNorm B (fun z => ψ z - η z)
  let C := max (Iψ.upperBound - Iη.lowerBound)
    (Iη.upperBound - Iψ.lowerBound)
  have hDiffBound : ∀ z ∈ outerClosed B,
      |ψ z - η z| ≤ C := by
    intro z hz
    have hψb := Iψ.iterates_bounds 0 z hz
    have hηb := Iη.iterates_bounds 0 z hz
    rw [Iψ.iterates_zero] at hψb
    rw [Iη.iterates_zero] at hηb
    rw [abs_le]
    constructor
    · have h := le_max_right (Iψ.upperBound - Iη.lowerBound)
        (Iη.upperBound - Iψ.lowerBound)
      dsimp [C]
      linarith
    · have h := le_max_left (Iψ.upperBound - Iη.lowerBound)
        (Iη.upperBound - Iψ.lowerBound)
      dsimp [C]
      linarith
  have hRBound : BddAbove (Set.range fun z : {y : PParabolic.Space n × ℝ //
      y ∈ outerClosed B} => |ψ z.1 - η z.1|) := by
    refine ⟨C, ?_⟩
    rintro x ⟨z, rfl⟩
    exact hDiffBound z.1 z.2
  have hψLe : ∀ z ∈ outerClosed B, ψ z ≤ η z + R := by
    intro z hz
    have habs : |ψ z - η z| ≤ R := le_csSup hRBound ⟨⟨z, hz⟩, rfl⟩
    have h := (abs_le.mp habs).2
    dsimp [R, obstacleSupNorm] at habs
    linarith
  have hηLe : ∀ z ∈ outerClosed B, η z ≤ ψ z + R := by
    intro z hz
    have habs : |ψ z - η z| ≤ R := le_csSup hRBound ⟨⟨z, hz⟩, rfl⟩
    have h := (abs_le.mp habs).1
    dsimp [R, obstacleSupNorm] at habs
    linarith
  have hηR : ContinuousOn (fun z => η z + R) (outerClosed B) :=
    hη.add_const R
  have hψR : ContinuousOn (fun z => ψ z + R) (outerClosed B) :=
    hψ.add_const R
  have hOrder₁ := iteration_order hn p B S ψ (fun z => η z + R)
    hψ hηR hψLe
  have hOrder₂ := iteration_order hn p B S η (fun z => ψ z + R)
    hη hψR hηLe
  have hShift₁ := iteration_shift hn p B S η hη R
  have hShift₂ := iteration_shift hn p B S ψ hψ R
  have hPointwise : ∀ z ∈ outerClosed B,
      |Iψ.limit z - Iη.limit z| ≤ R := by
    intro z hz
    have h₁ : Iψ.limit z ≤ Iη.limit z + R := by
      exact (hOrder₁.2 z hz).trans_eq (hShift₁.2 z hz)
    have h₂ : Iη.limit z ≤ Iψ.limit z + R := by
      exact (hOrder₂.2 z hz).trans_eq (hShift₂.2 z hz)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hRangeNonempty :
      (Set.range fun z : {y : PParabolic.Space n × ℝ //
        y ∈ outerClosed B} => |Iψ.limit z.1 - Iη.limit z.1|).Nonempty := by
    rcases closed_nonempty B with ⟨z, hz⟩
    exact ⟨|Iψ.limit z - Iη.limit z|, ⟨⟨z, hz⟩, rfl⟩⟩
  change sSup (Set.range fun z : {y : PParabolic.Space n × ℝ //
      y ∈ outerClosed B} => |Iψ.limit z.1 - Iη.limit z.1|) ≤ R
  apply csSup_le hRangeNonempty
  rintro x ⟨z, rfl⟩
  exact hPointwise z.1 z.2


/-- Using one fixed recurrent box sequence and the selected Dirichlet operator,
ordered continuous obstacles give ordered actual iterates and limits; adding a
constant shifts every iterate and its limit by exactly that constant; and the
pointwise limits satisfy the sup-norm contraction estimate on the closed outer
working cylinder.-/
public theorem obstacle_replacement_iteration_stability {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B) :
    (∀ ψ η : PParabolic.Space n × ℝ → ℝ,
      ∀ hψ : ContinuousOn ψ (outerClosed B),
      ∀ hη : ContinuousOn η (outerClosed B),
      (∀ z ∈ outerClosed B, ψ z ≤ η z) →
      (∀ k z, z ∈ outerClosed B →
        (obstacleReplacementIteration hn p B S ψ hψ).iterates k z ≤
          (obstacleReplacementIteration hn p B S η hη).iterates k z) ∧
      (∀ z, z ∈ outerClosed B →
        (obstacleReplacementIteration hn p B S ψ hψ).limit z ≤
          (obstacleReplacementIteration hn p B S η hη).limit z)) ∧
    (∀ ψ : PParabolic.Space n × ℝ → ℝ,
      ∀ hψ : ContinuousOn ψ (outerClosed B),
      ∀ c : ℝ,
      (∀ k z, z ∈ outerClosed B →
        (obstacleReplacementIteration hn p B S (fun y => ψ y + c) (hψ.add_const c)).iterates k z =
          (obstacleReplacementIteration hn p B S ψ hψ).iterates k z + c) ∧
      (∀ z, z ∈ outerClosed B →
        (obstacleReplacementIteration hn p B S (fun y => ψ y + c) (hψ.add_const c)).limit z =
          (obstacleReplacementIteration hn p B S ψ hψ).limit z + c)) ∧
    (∀ ψ η : PParabolic.Space n × ℝ → ℝ,
      ∀ hψ : ContinuousOn ψ (outerClosed B),
      ∀ hη : ContinuousOn η (outerClosed B),
      obstacleSupNorm B
          (fun z => (obstacleReplacementIteration hn p B S ψ hψ).limit z -
            (obstacleReplacementIteration hn p B S η hη).limit z) ≤
        obstacleSupNorm B (fun z => ψ z - η z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ψ η hψ hη horder
    exact iteration_order hn p B S ψ η hψ hη horder
  · intro ψ hψ c
    exact iteration_shift hn p B S ψ hψ c
  · intro ψ η hψ hη
    exact supNorm_stability hn p B S ψ η hψ hη


private theorem subsolution_with_witness {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (h : PParabolic.IsWeakSubsolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSubsolutionWith p U u G := by
  obtain ⟨hLocal, G, hG, hsign⟩ := h
  exact ⟨G, PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hLocal.1 hG,
    hsign⟩

private theorem open_cover_subsolution {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    (C : Fin 2 → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i)
    (hweak : ∀ i, PParabolic.IsWeakSubsolution p (C i) u) :
    PParabolic.IsWeakSubsolution p U u := by
  let G : Fin 2 → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun i =>
    Classical.choose (subsolution_with_witness (hweak i))
  have hG : ∀ i, PParabolic.IsWeakSubsolutionWith p (C i) u (G i) := by
    intro i
    exact Classical.choose_spec (subsolution_with_witness (hweak i))
  exact PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1
    p u hU hloc C hC hCU hcover G hG

/-- extend a
continuous outer-closed obstacle to the ambient space, preserving its values
on the whole closed working cylinder.-/
noncomputable def outerExtension {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z)
    (f : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ) :
    PParabolic.Space n × ℝ → ℝ := by
  classical
  exact fun y =>
    if hy : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B then
      f ⟨y, hy⟩ else 0

/-- the ambient
extension is continuous on the closed working cylinder.-/
theorem continuous_outerExtension {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z)
    (f : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ) :
    ContinuousOn (outerExtension B f)
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B).domRestrict
      (outerExtension B f) = f := by
    ext y
    simp [outerExtension]
  rw [heq]
  exact f.continuous

private theorem iteration_common_height {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z}
    {S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B}
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ) :
    0 ≤ max |I.lowerBound| |I.upperBound| := by
  exact le_trans (abs_nonneg _) (le_max_left _ _)

private theorem iteration_iterate_abs_bound {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z}
    {S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B}
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ) (k : ℕ) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) :
    |I.iterates k y| ≤ max |I.lowerBound| |I.upperBound| := by
  have hbounds := I.iterates_bounds k y hy
  have hlow : -(max |I.lowerBound| |I.upperBound|) ≤ I.lowerBound := by
    calc
      -(max |I.lowerBound| |I.upperBound|) ≤ -|I.lowerBound| :=
        neg_le_neg (le_max_left _ _)
      _ ≤ I.lowerBound := neg_abs_le _
  have hupp : I.upperBound ≤ max |I.lowerBound| |I.upperBound| :=
    (le_abs_self _).trans (le_max_right _ _)
  apply abs_le.mpr
  exact ⟨le_trans hlow hbounds.1, hbounds.2.trans hupp⟩

private theorem iteration_replacement_abs_bound {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z}
    {S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B}
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ) (k : ℕ) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ closure (PParabolic.Analysis.Comparison.spatialBox
        (fun i => ((S.boxes k).spatialLo i : ℝ))
        (fun i => ((S.boxes k).spatialHi i : ℝ))) ×ˢ
      Icc ((S.boxes k).bottom : ℝ) B.topTime) :
    |I.replacement k y| ≤ max |I.lowerBound| |I.upperBound| := by
  have hbounds := I.replacement_bounds k y hy
  have hlow : -(max |I.lowerBound| |I.upperBound|) ≤ I.lowerBound := by
    calc
      -(max |I.lowerBound| |I.upperBound|) ≤ -|I.lowerBound| :=
        neg_le_neg (le_max_left _ _)
      _ ≤ I.lowerBound := neg_abs_le _
  have hupp : I.upperBound ≤ max |I.lowerBound| |I.upperBound| :=
    (le_abs_self _).trans (le_max_right _ _)
  apply abs_le.mpr
  exact ⟨le_trans hlow hbounds.1, hbounds.2.trans hupp⟩

private theorem exact_paste_step {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ)
    (k : ℕ) {O : Set (PParabolic.Space n × ℝ)} (hO : IsOpen O)
    (hOsub : O ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
    (hOld : PParabolic.IsWeakSubsolution p O (I.iterates k)) :
    PParabolic.IsWeakSubsolution p O (I.iterates (k + 1)) := by
  let Q := S.boxes k
  let lo : PParabolic.Space n := fun i => ((Q.spatialLo i : ℚ) : ℝ)
  let hi : PParabolic.Space n := fun i => ((Q.spatialHi i : ℚ) : ℝ)
  let s : ℝ := (Q.bottom : ℚ)
  let q := I.replacement k
  have hspace : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi := by
    intro x hx i
    exact ⟨(Q.spatialLo_inside i).trans (hx i).1,
      (hx i).2.trans (Q.spatialHi_inside i)⟩
  have hbottom : B.bottomTime ≤ s := le_of_lt Q.bottom_above_outer
  have htop : s < B.topTime := Q.bottom_below_top
  have hOldC : ContinuousOn (I.iterates k) O :=
    (I.iterates_continuous k).mono (fun y hy => subset_closure (hOsub hy))
  have hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s B.topTime) := by
    simpa only [q, lo, hi, s, Q] using I.replacement_continuous k
  have hqWeak : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi)
        s B.topTime) q := by
    have hdom : PParabolic.Analysis.Comparison.comparisonBox lo hi s B.topTime =
        PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi)
          s B.topTime := by
      ext ⟨x, t⟩
      simp [PParabolic.Analysis.Comparison.comparisonBox,
        PParabolic.Analysis.Comparison.spatialBox, PParabolic.spaceTimeCylinder]
    simpa only [q, lo, hi, s, Q, hdom] using I.replacement_weak k
  let M := max |I.lowerBound| |I.upperBound|
  have hM : 0 ≤ M := iteration_common_height I
  have hvBound : ∀ y ∈ O, |I.iterates k y| ≤ M := by
    intro y hy
    exact iteration_iterate_abs_bound I k (subset_closure (hOsub hy))
  have hqBound : ∀ y ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc s B.topTime, |q y| ≤ M := by
    intro y hy
    exact iteration_replacement_abs_bound I k (by
      simpa only [lo, hi, s, Q] using hy)
  have hboundary : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime,
      q y ≤ I.iterates k y := by
    intro y hy
    exact (I.replacement_boundary k y (by simpa only [lo, hi, s, Q] using hy)).le
  have hpaste := (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.weak_signs_of_paste_of_boundary_order hn p B
    lo hi s hspace hbottom htop hO hOsub hOldC hqC hqWeak M hM hvBound hqBound).1
      hOld (by
        intro y hy hb
        exact hboundary y hb)
  apply PParabolic.IsWeakSubsolution.Internal.congr_source hO hpaste
  intro y hy
  exact (I.iterates_succ k y).symm

private theorem flattened_subiterates {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    {ψ : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ}
    {z : PParabolic.Space n × ℝ} {ε : ℝ}
    (F : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.FlattenedObstacle B ψ z ε)
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension B F.modified)
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.continuous_outerExtension B F.modified)) :
    ∀ k, PParabolic.IsWeakSubsolution p F.neighborhood (I.iterates k) := by
  intro k
  induction k with
  | zero =>
      have hconst : PParabolic.IsWeakSubsolution p F.neighborhood
          (fun _ => F.flatValue) := by
        exact PParabolic.IsWeakSolution.isWeakSubsolution
          (PParabolic.Equation.Internal.Comparison.constant_parabolic p F.neighborhood F.flatValue).2
      apply PParabolic.IsWeakSubsolution.Internal.congr_source F.neighborhood_isOpen hconst
      intro y hy
      have hyOuter : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
        F.neighborhood_closure_subset_outer (subset_closure hy)
      have hyClosed : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B :=
        subset_closure hyOuter
      have hflat := F.constant_on_neighborhood ⟨y, hyClosed⟩ hy
      rw [I.iterates_zero]
      simp only [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerExtension,
        dif_pos hyClosed]
      exact hflat.symm
  | succ k ih =>
      have hsub : F.neighborhood ⊆
          PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
        intro y hy
        exact F.neighborhood_closure_subset_outer (subset_closure hy)
      exact exact_paste_step hn p B S I k F.neighborhood_isOpen hsub ih

private theorem noncontact_set_isOpen {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ} {hn : 1 ≤ n}
    {B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀}
    {S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B}
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ) (k : ℕ) :
    IsOpen (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
      {y | ψ y < I.iterates k y}) := by
  have hOuter := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B
  have hψC : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) :=
    hψ.mono subset_closure
  have hIterC : ContinuousOn (I.iterates k)
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) :=
    (I.iterates_continuous k).mono subset_closure
  have hDiff : ContinuousOn (fun y => ψ y - I.iterates k y)
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B) := hψC.sub hIterC
  have hOpen := hDiff.isOpen_inter_preimage hOuter (isOpen_Iio (a := (0 : ℝ)))
  have hset : (fun y => ψ y - I.iterates k y) ⁻¹' Iio (0 : ℝ) =
      {y | ψ y < I.iterates k y} := by
    ext y
    simp
  rw [hset] at hOpen
  exact hOpen

private theorem noncontact_step {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ)
    (k : ℕ)
    (hPrev : PParabolic.IsWeakSubsolution p
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
        {y | ψ y < I.iterates k y}) (I.iterates k)) :
    PParabolic.IsWeakSubsolution p
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
        {y | ψ y < I.iterates (k + 1) y}) (I.iterates (k + 1)) := by
  let O := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
    {y | ψ y < I.iterates (k + 1) y}
  let A := O ∩ {y | ψ y < I.iterates k y}
  let Q := S.boxes k
  let lo : PParabolic.Space n := fun i => ((Q.spatialLo i : ℚ) : ℝ)
  let hi : PParabolic.Space n := fun i => ((Q.spatialHi i : ℚ) : ℝ)
  let s : ℝ := (Q.bottom : ℚ)
  let replacementOpen := PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo s B.topTime
  let Bset := O ∩ (replacementOpen ∩ {y | I.iterates k y < I.replacement k y})
  have hOopen : IsOpen O := noncontact_set_isOpen I (k + 1)
  have hAopen : IsOpen A := by
    have hEq : A = O ∩ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
        {y | ψ y < I.iterates k y}) := by
      ext y
      simp [A, O, and_left_comm, and_comm]
    rw [hEq]
    exact hOopen.inter (noncontact_set_isOpen I k)
  have hAsub : A ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
      {y | ψ y < I.iterates k y} := by
    intro y hy
    exact ⟨hy.1.1, hy.2⟩
  have hAweakOld : PParabolic.IsWeakSubsolution p A (I.iterates k) :=
    PParabolic.IsWeakSubsolution.Internal.mono_source hPrev hAsub
  have hAweak := exact_paste_step hn p B S I k hAopen (fun y hy => hy.1.1)
    hAweakOld
  have hAweakNext : PParabolic.IsWeakSubsolution p A (I.iterates (k + 1)) := hAweak

  have hReplacementOpen : IsOpen replacementOpen := by
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hOldC : ContinuousOn (I.iterates k) replacementOpen := by
    apply (I.iterates_continuous k).mono
    intro y hy
    apply subset_closure
    have hqspace : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi := by
      intro i
      exact ⟨(Q.spatialLo_inside i).trans (hy.1 i).1,
        (hy.1 i).2.trans (Q.spatialHi_inside i)⟩
    exact ⟨hqspace, Q.bottom_above_outer.trans hy.2.1, hy.2.2⟩
  have hqC : ContinuousOn (I.replacement k) replacementOpen := by
    apply (I.replacement_continuous k).mono
    intro y hy
    exact ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  have hDiff : ContinuousOn (fun y => I.iterates k y - I.replacement k y) replacementOpen :=
    hOldC.sub hqC
  have hStrictOpen : IsOpen (replacementOpen ∩
      {y | I.iterates k y - I.replacement k y ∈ Iio (0 : ℝ)}) :=
    hDiff.isOpen_inter_preimage hReplacementOpen (isOpen_Iio (a := (0 : ℝ)))
  have hBopen : IsOpen Bset := by
    have hEq : Bset = O ∩ (replacementOpen ∩
        {y | I.iterates k y - I.replacement k y ∈ Iio (0 : ℝ)}) := by
      ext y
      simp only [Bset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
      constructor
      · rintro ⟨hO, hR, hlt⟩
        exact ⟨hO, hR, (sub_lt_zero).2 hlt⟩
      · rintro ⟨hO, hR, hlt⟩
        exact ⟨hO, hR, (sub_lt_zero).1 hlt⟩
    rw [hEq]
    exact hOopen.inter hStrictOpen
  have hBsubO : Bset ⊆ O := by
    intro y hy
    exact hy.1
  have hBsubsetReplacement : Bset ⊆ PParabolic.spaceTimeCylinder
      (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime := by
    intro y hy
    exact hy.2.1
  have hqSub : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi)
        s B.topTime) (I.replacement k) :=
    PParabolic.IsWeakSolution.isWeakSubsolution (I.replacement_weak k)
  have hBweakQ : PParabolic.IsWeakSubsolution p Bset (I.replacement k) :=
    PParabolic.IsWeakSubsolution.Internal.mono_source hqSub hBsubsetReplacement
  have hBweakNext : PParabolic.IsWeakSubsolution p Bset (I.iterates (k + 1)) := by
    apply PParabolic.IsWeakSubsolution.Internal.congr_source hBopen hBweakQ
    intro y hy
    have hstrict : I.iterates k y < I.replacement k y := hy.2.2
    have hactive : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        y.2 ∈ Ioc s B.topTime := by
      exact ⟨hy.2.1.1, ⟨hy.2.1.2.1, hy.2.1.2.2.le⟩⟩
    have hactive' : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
          (fun i => ((S.boxes k).spatialLo i : ℝ))
          (fun i => ((S.boxes k).spatialHi i : ℝ)) ∧
        y.2 ∈ Ioc ((S.boxes k).bottom : ℝ) B.topTime := by
      simpa [lo, hi, s, Q] using hactive
    rw [I.iterates_succ k y, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
      if_pos hactive']
    exact (max_eq_right (le_of_lt hstrict)).symm

  let C : Fin 2 → Set (PParabolic.Space n × ℝ) := fun i =>
    if i.val = 0 then A else Bset
  have hcover : O ⊆ ⋃ i : Fin 2, C i := by
    intro y hy
    by_cases hold : ψ y < I.iterates k y
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      simpa [C, A, O] using (show y ∈ O ∧ ψ y < I.iterates k y from ⟨hy, hold⟩)
    · have hOldLe : I.iterates k y ≤ ψ y := le_of_not_gt hold
      have hactive : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
          y.2 ∈ Ioc s B.topTime := by
        by_contra hnot
        have hnext : ψ y < I.iterates (k + 1) y := hy.2
        rw [I.iterates_succ k y, PParabolic.Supersolutions.Comparison.maxClosedTopPaste] at hnext
        have hnot' : ¬ (y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
              (fun i => ((S.boxes k).spatialLo i : ℝ))
              (fun i => ((S.boxes k).spatialHi i : ℝ)) ∧
            y.2 ∈ Ioc ((S.boxes k).bottom : ℝ) B.topTime) := by
          simpa [lo, hi, s, Q] using hnot
        simp only [if_neg hnot'] at hnext
        exact (not_lt_of_ge hOldLe) hnext
      have hactive' : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
            (fun i => ((S.boxes k).spatialLo i : ℝ))
            (fun i => ((S.boxes k).spatialHi i : ℝ)) ∧
          y.2 ∈ Ioc ((S.boxes k).bottom : ℝ) B.topTime := by
        simpa [lo, hi, s, Q] using hactive
      have hmax : ψ y < max (I.iterates k y) (I.replacement k y) := by
        have hnext : ψ y < I.iterates (k + 1) y := hy.2
        rw [I.iterates_succ k y, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
          if_pos hactive'] at hnext
        exact hnext
      have hqgt : ψ y < I.replacement k y := by
        by_contra hq
        have hqle : I.replacement k y ≤ ψ y := le_of_not_gt hq
        have hmaxle : max (I.iterates k y) (I.replacement k y) ≤ ψ y :=
          max_le hOldLe hqle
        exact (not_lt_of_ge hmaxle) hmax
      have holdq : I.iterates k y < I.replacement k y := lt_of_le_of_lt hOldLe hqgt
      have htop : y.2 < B.topTime := by
        have houter : y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := hy.1
        change (∀ i, B.outerLo i < y.1 i ∧ y.1 i < B.outerHi i) ∧
          B.bottomTime < y.2 ∧ y.2 < B.topTime at houter
        exact houter.2.2
      have hyReplacementOpen : y ∈ replacementOpen := ⟨hactive.1, hactive.2.1, htop⟩
      refine mem_iUnion.mpr ⟨1, ?_⟩
      have hB : y ∈ Bset := ⟨hy, ⟨hyReplacementOpen, holdq⟩⟩
      simpa [C] using hB

  have hBound : ∀ y ∈ O, |I.iterates (k + 1) y| ≤
      max |I.lowerBound| |I.upperBound| := by
    intro y hy
    exact iteration_iterate_abs_bound I (k + 1) (subset_closure hy.1)
  have hloc : ∀ y ∈ O, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ M : ℝ, ∀ z ∈ V ∩ O, |I.iterates (k + 1) z| ≤ M := by
    intro y hy
    refine ⟨univ, by simp, max |I.lowerBound| |I.upperBound|, ?_⟩
    intro z hz
    exact hBound z hz.2
  have hweakCover : ∀ i : Fin 2,
      PParabolic.IsWeakSubsolution p (C i) (I.iterates (k + 1)) := by
    intro i
    fin_cases i
    · simpa [C] using hAweakNext
    · simpa [C] using hBweakNext
  apply open_cover_subsolution p hOopen (I.iterates (k + 1)) hloc
    C
  · intro i
    fin_cases i
    · simpa [C] using hAopen
    · simpa [C] using hBopen
  · intro i
    fin_cases i
    · simpa [C, A, O] using (show A ⊆ O from fun y hy => hy.1)
    · simpa [C] using hBsubO
  · exact hcover
  · exact hweakCover

/-- Every iterate
is a weak subsolution on its strict noncontact set inside the open outer
cylinder.-/
theorem noncontact_subiterates {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (S : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.RecurrentRationalBoxes B)
    {ψ : PParabolic.Space n × ℝ → ℝ}
    {hψ : ContinuousOn ψ (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B)}
    (I : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.ObstacleReplacementIteration
      hn p B S ψ hψ) :
    ∀ k, PParabolic.IsWeakSubsolution p
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
        {y | ψ y < I.iterates k y}) (I.iterates k) := by
  intro k
  induction k with
  | zero =>
      have hempty : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B ∩
          {y | ψ y < I.iterates 0 y} = ∅ := by
        ext y
        rw [I.iterates_zero]
        simp
      rw [hempty]
      have hconst : PParabolic.IsWeakSubsolution p
          (∅ : Set (PParabolic.Space n × ℝ))
          (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) :=
        PParabolic.IsWeakSolution.isWeakSubsolution (n := n) (p := p)
          (U := (∅ : Set (PParabolic.Space n × ℝ)))
          (u := fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
          (PParabolic.Equation.Internal.Comparison.constant_parabolic (n := n) p
            (∅ : Set (PParabolic.Space n × ℝ)) 0).2
      apply PParabolic.IsWeakSubsolution.Internal.congr_source isOpen_empty hconst
      intro y hy
      exact hy.elim
  | succ k ih =>
      exact noncontact_step hn p B S I k ih



/-- For the one
flattened obstacle the actual iterates are weak subsolutions on its fixed flat
open box; for the original continuous obstacle they are weak subsolutions on
their strict noncontact sets.-/
theorem weak_subsolutions_of_flattened_obstacle_iterates {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U u z₀)
    (S : RecurrentRationalBoxes B)
    (ψ : ContinuousMap (outerClosed B) ℝ)
    {z : PParabolic.Space n × ℝ} {ε : ℝ}
    (F : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.FlattenedObstacle B ψ z ε) :
    let ψ₀ := outerExtension B ψ
    let hψ₀ := continuous_outerExtension B ψ
    let I₀ := obstacleReplacementIteration hn p B S ψ₀ hψ₀
    let ψF := outerExtension B F.modified
    let hψF := continuous_outerExtension B F.modified
    let IF := obstacleReplacementIteration hn p B S ψF hψF
    (∀ k, PParabolic.IsWeakSubsolution p F.neighborhood (IF.iterates k)) ∧
    (∀ k, PParabolic.IsWeakSubsolution p
      (outerOpen B ∩ {y | ψ₀ y < I₀.iterates k y}) (I₀.iterates k)) := by
  dsimp only
  constructor
  · exact flattened_subiterates hn p B S F _
  · exact noncontact_subiterates hn p B S _


end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
