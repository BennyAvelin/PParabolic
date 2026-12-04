/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionComponents
public import PParabolic.Analysis.Geometry.CompactExhaustion
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionLipschitz

/-! A compactly cofinal exhaustion by finite unions of separated boxes.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Dirichlet.Internal.Comparison

/-- The finite union of coordinate boxes underlying a compact exhaustion stage. -/
def boxExhaustionDomain {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) : Set (PParabolic.Space n) :=
  ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)

/-- A finite box union with compact closure and separated Lipschitz components. -/
structure BoxExhaustionStage {n : ℕ} (D : Set (PParabolic.Space n)) where
  boxCount : ℕ
  lo : Fin boxCount → PParabolic.Space n
  hi : Fin boxCount → PParabolic.Space n
  boxStrict : ∀ j i, lo j i < hi j i
  facesDistinct : ∀ i, Function.Injective (fun q : Fin boxCount × Bool =>
    if q.2 then hi q.1 i else lo q.1 i)
  closureCompact : IsCompact (closure (boxExhaustionDomain lo hi))
  closureWithin : closure (boxExhaustionDomain lo hi) ⊆ D
  componentCount : ℕ
  components : Fin componentCount → Set (PParabolic.Space n)
  componentCover : boxExhaustionDomain lo hi = ⋃ k, components k
  componentProperties : ∀ k,
    (components k).Nonempty ∧ IsOpen (components k) ∧
      Bornology.IsBounded (components k) ∧ IsConnected (components k) ∧
      PParabolic.Analysis.HasLipschitzBoundary (components k)
  componentIdentity : ∀ k, ∀ x ∈ components k,
    connectedComponentIn (boxExhaustionDomain lo hi) x = components k
  componentsDisjoint : Pairwise (fun k l =>
    Disjoint (closure (components k)) (closure (components l)))

private theorem inner_boxes_stage_exists {n : ℕ}
    (hn : 2 ≤ n) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (K : Set (PParabolic.Space n))
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ s : BoxExhaustionStage D, K ⊆ boxExhaustionDomain s.lo s.hi := by
  classical
  obtain ⟨N, lo, hi, δ, _hN, _hδ, hbox, hfaces, hcover, hboxClosure, _hrobust⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_precompact_distinct_box_cover
      hn D hD K hK hKD
  let U := boxExhaustionDomain lo hi
  have hclosure : closure U ⊆ D := by
    change closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ⊆ D
    rw [closure_iUnion_of_finite]
    exact iUnion_subset hboxClosure
  have hclosureCompact : IsCompact (closure U) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, hDb.subset hclosure⟩
  obtain ⟨M, C, hcomponentCover, hcomponentProperties,
    hcomponentIdentity, hcomponentsDisjoint⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components_with_disjoint_closures
      hn lo hi hbox hfaces
  refine ⟨{
    boxCount := N
    lo := lo
    hi := hi
    boxStrict := hbox
    facesDistinct := hfaces
    closureCompact := ?_
    closureWithin := ?_
    componentCount := M
    components := C
    componentCover := ?_
    componentProperties := hcomponentProperties
    componentIdentity := hcomponentIdentity
    componentsDisjoint := hcomponentsDisjoint
  }, ?_⟩
  · simpa [U] using hclosureCompact
  · simpa [U] using hclosure
  · exact hcomponentCover
  · exact hcover

private theorem inner_boxes_core_subset {n : ℕ}
    (D : Set (PParabolic.Space n)) (m : ℕ) :
    PParabolic.Analysis.compactInnerCore D m ⊆ D := by
  intro x hx
  change x ∈ closure D ∧
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Metric.infDist x Dᶜ at hx
  have hpositive : 0 < Metric.infDist x Dᶜ := by
    have hthreshold : (0 : ℝ) < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      positivity
    exact lt_of_lt_of_le hthreshold hx.2
  by_contra hxnot
  have hxcompl : x ∈ Dᶜ := by simpa using hxnot
  have hdist : Metric.infDist x Dᶜ ≤ dist x x :=
    Metric.infDist_le_dist_of_mem hxcompl
  have hdist' : Metric.infDist x Dᶜ ≤ 0 := by simpa using hdist
  linarith

private theorem inner_boxes_next_exists {n : ℕ}
    (hn : 2 ≤ n) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (m : ℕ)
    (s : BoxExhaustionStage D) :
    ∃ t : BoxExhaustionStage D,
      PParabolic.Analysis.compactInnerCore D (m + 1) ∪
          closure (boxExhaustionDomain s.lo s.hi) ⊆
        boxExhaustionDomain t.lo t.hi := by
  have hcore := PParabolic.Analysis.compact_inner_core_exhausts hn D hD hDb
  have hK : IsCompact
      (PParabolic.Analysis.compactInnerCore D (m + 1) ∪
        closure (boxExhaustionDomain s.lo s.hi)) :=
    (hcore.1 (m + 1)).union s.closureCompact
  have hKD :
      PParabolic.Analysis.compactInnerCore D (m + 1) ∪
          closure (boxExhaustionDomain s.lo s.hi) ⊆ D :=
    union_subset (inner_boxes_core_subset D (m + 1)) s.closureWithin
  exact inner_boxes_stage_exists hn D hD hDb _ hK hKD

/-- One nested sequence of precompact finite box unions covers every compact subset,
and each stage has finitely many connected Lipschitz components with pairwise
disjoint closures.
-/
theorem exists_distinct_box_union_exhaustion {n : ℕ} (hn : 2 ≤ n)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    ∃ (N : ℕ → ℕ)
      (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n)
      (M : ℕ → ℕ) (C : (m : ℕ) → Fin (M m) → Set (PParabolic.Space n)),
      (∀ m j i, lo m j i < hi m j i) ∧
      (∀ m i, Function.Injective (fun q : Fin (N m) × Bool =>
        if q.2 then hi m q.1 i else lo m q.1 i)) ∧
      (∀ m, IsCompact (closure (⋃ j,
        PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j))) ∧
        closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j)) ⊆ D) ∧
      (∀ m, PParabolic.Analysis.compactInnerCore D m ⊆
        ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j)) ∧
      (∀ m, closure (⋃ j,
        PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j)) ⊆
        ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo (m + 1) j) (hi (m + 1) j)) ∧
      (∀ m,
        (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j)) =
          ⋃ k, C m k ∧
        (∀ k, (C m k).Nonempty ∧ IsOpen (C m k) ∧
          Bornology.IsBounded (C m k) ∧ IsConnected (C m k) ∧
          PParabolic.Analysis.HasLipschitzBoundary (C m k)) ∧
        (∀ k, ∀ x ∈ C m k,
          connectedComponentIn
            (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j)) x = C m k) ∧
        Pairwise (fun k l => Disjoint (closure (C m k)) (closure (C m l)))) ∧
      (∀ K, IsCompact K → K ⊆ D →
        ∃ m₀, ∀ m ≥ m₀,
          K ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j)) := by
  classical
  obtain ⟨hcoreCompact, _hcoreIncreasing, hcoreExhausts, _hcoreFrontier⟩ :=
    PParabolic.Analysis.compact_inner_core_exhausts hn D hD hDb
  have hfirst := inner_boxes_stage_exists hn D hD hDb
    (PParabolic.Analysis.compactInnerCore D 0) (hcoreCompact 0)
    (inner_boxes_core_subset D 0)
  let stages : ℕ → BoxExhaustionStage D :=
    Nat.rec (Classical.choose hfirst)
      (fun m previous =>
        Classical.choose (inner_boxes_next_exists hn D hD hDb m previous))
  let N : ℕ → ℕ := fun m => (stages m).boxCount
  let lo : (m : ℕ) → Fin (N m) → PParabolic.Space n :=
    fun m => (stages m).lo
  let hi : (m : ℕ) → Fin (N m) → PParabolic.Space n :=
    fun m => (stages m).hi
  let M : ℕ → ℕ := fun m => (stages m).componentCount
  let C : (m : ℕ) → Fin (M m) → Set (PParabolic.Space n) :=
    fun m => (stages m).components
  have hcoreCover : ∀ m,
      PParabolic.Analysis.compactInnerCore D m ⊆
        boxExhaustionDomain (stages m).lo (stages m).hi := by
    intro m
    induction m with
    | zero =>
        change PParabolic.Analysis.compactInnerCore D 0 ⊆
          boxExhaustionDomain (Classical.choose hfirst).lo (Classical.choose hfirst).hi
        exact Classical.choose_spec hfirst
    | succ m _ih =>
        change PParabolic.Analysis.compactInnerCore D (m + 1) ⊆
          boxExhaustionDomain
            (Classical.choose (inner_boxes_next_exists hn D hD hDb m (stages m))).lo
            (Classical.choose (inner_boxes_next_exists hn D hD hDb m (stages m))).hi
        exact subset_trans subset_union_left
          (Classical.choose_spec (inner_boxes_next_exists hn D hD hDb m (stages m)))
  have hnest : ∀ m,
      closure (boxExhaustionDomain (stages m).lo (stages m).hi) ⊆
        boxExhaustionDomain (stages (m + 1)).lo (stages (m + 1)).hi := by
    intro m
    change closure (boxExhaustionDomain (stages m).lo (stages m).hi) ⊆
      boxExhaustionDomain
        (Classical.choose (inner_boxes_next_exists hn D hD hDb m (stages m))).lo
        (Classical.choose (inner_boxes_next_exists hn D hD hDb m (stages m))).hi
    exact subset_trans subset_union_right
      (Classical.choose_spec (inner_boxes_next_exists hn D hD hDb m (stages m)))
  refine ⟨N, lo, hi, M, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m j i
    exact (stages m).boxStrict j i
  · intro m i
    exact (stages m).facesDistinct i
  · intro m
    constructor
    · simpa [N, lo, hi, boxExhaustionDomain] using (stages m).closureCompact
    · simpa [N, lo, hi, boxExhaustionDomain] using (stages m).closureWithin
  · intro m
    simpa [N, lo, hi, boxExhaustionDomain] using hcoreCover m
  · intro m
    simpa [N, lo, hi, boxExhaustionDomain] using hnest m
  · intro m
    constructor
    · simpa [N, lo, hi, M, C, boxExhaustionDomain] using (stages m).componentCover
    · constructor
      · simpa [M, C] using (stages m).componentProperties
      · constructor
        · simpa [N, lo, hi, M, C, boxExhaustionDomain] using
            (stages m).componentIdentity
        · simpa [M, C] using (stages m).componentsDisjoint
  · intro K hK hKD
    obtain ⟨m₀, hm₀⟩ := hcoreExhausts K hK hKD
    refine ⟨m₀, ?_⟩
    intro m hm
    exact (hm₀ m hm).trans (hcoreCover m)

end PParabolic.Dirichlet.Internal.Comparison

end
