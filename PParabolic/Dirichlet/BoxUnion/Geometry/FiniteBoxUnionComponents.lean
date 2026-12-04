/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-! Geometry of finite unions of coordinate boxes, including compact covers and
their connected components.-/

public section
noncomputable section
open Set Wiener
open scoped Topology
namespace Wiener.Comparison

/-- A coordinate neighborhood contains a Euclidean ball about its base point. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_euclidean_radius_subset {n : ℕ} {V : Set (PParabolic.Space n)}
    (hV : IsOpen V) {x : PParabolic.Space n} (hx : x ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r → y ∈ V := by
  let H : PParabolic.HilbertVec n → PParabolic.Space n := fun z => x + z.toVec
  have hH : Continuous H := continuous_const.add (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hH0 : H 0 = x := by
    funext i
    change x i + (0 : ℝ) = x i
    exact add_zero _
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp (hV.preimage hH) 0 (by
    change H 0 ∈ V
    rwa [hH0])
  refine ⟨r,hr,?_⟩
  intro y hy
  have hh := hrV (show PParabolic.HilbertVec.ofVec (y-x) ∈ Metric.ball 0 r from by
    simpa only [Metric.mem_ball,dist_zero_right] using hy)
  have heq : H (PParabolic.HilbertVec.ofVec (y-x)) = y := by
    change x + (y-x) = y
    abel
  change H (PParabolic.HilbertVec.ofVec (y-x)) ∈ V at hh
  rwa [heq] at hh

/-- Separated finite pieces inherit the union's local Lipschitz graphs. -/
private theorem finite_separated_union_lipschitz {n : ℕ} {ι : Type*} [Fintype ι]
    (C : ι → Set (PParabolic.Space n)) (hopen : ∀ k, IsOpen (C k))
    (hsep : Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))))
    (hlip : PParabolic.Analysis.HasLipschitzBoundary (⋃ k, C k)) :
    ∀ k, PParabolic.Analysis.HasLipschitzBoundary (C k) := by
  classical
  intro k x hx
  let s := Finset.univ.erase k
  let V := (⋃ l ∈ s, closure (C l))ᶜ
  have hV : IsOpen V := (isClosed_biUnion_finset (fun _ _ => isClosed_closure)).isOpen_compl
  have hxV : x ∈ V := by
    intro hh
    obtain ⟨l,hl⟩ := mem_iUnion.mp hh
    obtain ⟨hls,hxl⟩ := mem_iUnion.mp hl
    have hlk : l ≠ k := (Finset.mem_erase.mp hls).1
    exact Set.disjoint_left.mp (hsep hlk.symm) (frontier_subset_closure hx) hxl
  have heq (y : PParabolic.Space n) (hy : y ∈ V) : (y ∈ ⋃ l, C l ↔ y ∈ C k) := by
    constructor
    · intro hh
      obtain ⟨l,hyl⟩ := mem_iUnion.mp hh
      by_cases hlk : l = k
      · rwa [hlk] at hyl
      · exact False.elim (hy (mem_iUnion.mpr ⟨l,mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨hlk,Finset.mem_univ _⟩,subset_closure hyl⟩⟩))
    · exact fun h => mem_iUnion.mpr ⟨k,h⟩
  have hxnot : x ∉ C k := by
    rw [(hopen k).frontier_eq] at hx
    exact hx.2
  have hxD : x ∈ frontier (⋃ l, C l) := by
    rw [(isOpen_iUnion hopen).frontier_eq]
    exact ⟨closure_mono (subset_iUnion C k) (frontier_subset_closure hx),
      fun hh => hxnot ((heq x hxV).mp hh)⟩
  obtain ⟨R,hR,e,he,K,g,hg,hg0,hgraph⟩ := hlip x hxD
  obtain ⟨r,hr,hrV⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_euclidean_radius_subset hV hxV
  refine ⟨min r R,lt_min hr hR,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  exact (heq y (hrV y (lt_of_lt_of_le hy (min_le_left _ _)))).symm.trans
    (hgraph y (lt_of_lt_of_le hy (min_le_right _ _)))

/-- Actual finite connected components of a distinct-face box union, before graph
transfer.
-/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_component_geometry {n N : ℕ}
    (a b : Fin N → PParabolic.Space n) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    ∃ (M : ℕ) (C : Fin M → Set (PParabolic.Space n)),
      D = ⋃ k, C k ∧
      (∀ k, (C k).Nonempty ∧ IsOpen (C k) ∧ Bornology.IsBounded (C k) ∧ IsConnected (C k)) ∧
      (∀ k, ∀ x ∈ C k, connectedComponentIn D x = C k) ∧
      Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))) := by
  classical
  let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
  let c : Fin N → PParabolic.Space n := fun j i => (a j i + b j i)/2
  have hc (j : Fin N) : c j ∈ PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := by
    intro i
    exact ⟨left_lt_add_div_two.mpr (hab j i),add_div_two_lt_right.mpr (hab j i)⟩
  have hsub (j : Fin N) : PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ⊆ D :=
    subset_iUnion (fun i => PParabolic.Analysis.Comparison.spatialBox (a i) (b i)) j
  have hconn (j : Fin N) : IsPreconnected (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    have hh := isPreconnected_univ_pi (s := fun i : Fin n => Ioo (a j i) (b j i))
      (fun _ => isPreconnected_Ioo)
    convert hh using 1
    ext y
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  have hopen (j : Fin N) : IsOpen (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    change IsOpen {y : PParabolic.Space n | ∀ i, y ∈ (fun z : PParabolic.Space n => z i) ⁻¹' Ioo (a j i) (b j i)}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have hDopen : IsOpen D := isOpen_iUnion hopen
  have hcompact (j : Fin N) : IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) := by
    have hK := isCompact_univ_pi (fun i : Fin n => isCompact_Icc (a := a j i) (b := b j i))
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    exact fun _ hy i _ => ⟨(hy i).1.le,(hy i).2.le⟩
  have hDbounded : Bornology.IsBounded D := by
    apply (isCompact_iUnion hcompact).isBounded.subset
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j,subset_closure hj⟩
  let Q : Fin N → Set (PParabolic.Space n) := fun j => connectedComponentIn D (c j)
  have hcQ (j : Fin N) : c j ∈ Q j := mem_connectedComponentIn (hsub j (hc j))
  have hboxQ (j : Fin N) : PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ⊆ Q j :=
    (hconn j).subset_connectedComponentIn (hc j) (hsub j)
  have hcomp (j : Fin N) {x : PParabolic.Space n} (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) :
      connectedComponentIn D x = Q j := (connectedComponentIn_eq (hboxQ j hx)).symm
  have hQeq (j : Fin N) : Q j = ⋃ i ∈ Finset.univ.filter (fun i => Q i = Q j), PParabolic.Analysis.Comparison.spatialBox (a i) (b i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (connectedComponentIn_subset D (c j) hx)
      have he : Q i = Q j := (hcomp i hi).symm.trans (connectedComponentIn_eq hx).symm
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hi⟩⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hij,hxi⟩ := mem_iUnion.mp hi
      have he := (Finset.mem_filter.mp hij).2
      rw [← he]
      exact hboxQ i hxi
  have hQsep (j k : Fin N) (hjk : Q j ≠ Q k) : Disjoint (closure (Q j)) (closure (Q k)) := by
    apply Set.disjoint_left.mpr
    intro x hxj hxk
    rw [hQeq j,Finset.closure_biUnion] at hxj
    rw [hQeq k,Finset.closure_biUnion] at hxk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxj
    obtain ⟨hij,hxi⟩ := mem_iUnion.mp hi
    obtain ⟨l,hl⟩ := mem_iUnion.mp hxk
    obtain ⟨hlk,hxl⟩ := mem_iUnion.mp hl
    obtain ⟨y,hyi,hyl⟩ := PParabolic.Dirichlet.Internal.Comparison.distinct_box_closure_inter_implies_inter a b hab hfaces i l ⟨x,hxi,hxl⟩
    have heil : Q i = Q l := (hcomp i hyi).symm.trans (hcomp l hyl)
    exact hjk (((Finset.mem_filter.mp hij).2).symm.trans (heil.trans ((Finset.mem_filter.mp hlk).2)))
  let s : Finset (Set (PParabolic.Space n)) := Finset.univ.image Q
  let e : Fin s.card ≃ s := s.equivFin.symm
  let C : Fin s.card → Set (PParabolic.Space n) := fun k => (e k).val
  have hCrep (k : Fin s.card) : ∃ j, C k = Q j := by
    obtain ⟨j,_hj,he⟩ := Finset.mem_image.mp (e k).property
    exact ⟨j,he.symm⟩
  have hCinj : Function.Injective C := by
    intro k l he
    exact e.injective (Subtype.ext he)
  refine ⟨s.card,C,?_,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have hjs : Q j ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      refine mem_iUnion.mpr ⟨e.symm ⟨Q j,hjs⟩,?_⟩
      change x ∈ (e (e.symm ⟨Q j,hjs⟩)).val
      rw [Equiv.apply_symm_apply]
      exact hboxQ j hj
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := hCrep k
      rw [hj] at hk
      exact connectedComponentIn_subset D (c j) hk
  · intro k
    obtain ⟨j,hj⟩ := hCrep k
    rw [hj]
    refine ⟨⟨c j,hcQ j⟩,hDopen.connectedComponentIn,
      hDbounded.subset (connectedComponentIn_subset D (c j)),?_⟩
    exact isConnected_connectedComponentIn_iff.mpr (hsub j (hc j))
  · intro k x hx
    obtain ⟨j,hj⟩ := hCrep k
    rw [hj] at hx ⊢
    exact (connectedComponentIn_eq hx).symm
  · intro k l hkl
    obtain ⟨i,hi⟩ := hCrep k
    obtain ⟨j,hj⟩ := hCrep l
    rw [hi,hj]
    exact hQsep i j (fun he => hkl (hCinj (hi.trans (he.trans hj.symm))))

/-- The components are actual connected components, with separated closures. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components {n N : ℕ} (hn : 2 ≤ n)
    (a b : Fin N → PParabolic.Space n) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    ∃ (M : ℕ) (C : Fin M → Set (PParabolic.Space n)),
      D = ⋃ k, C k ∧
      (∀ k, (C k).Nonempty ∧ IsOpen (C k) ∧ Bornology.IsBounded (C k) ∧
        IsConnected (C k) ∧ PParabolic.Analysis.HasLipschitzBoundary (C k)) ∧
      (∀ k, ∀ x ∈ C k, connectedComponentIn D x = C k) ∧
      Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))) := by
  dsimp only
  obtain ⟨M,C,hD,hprop,hcomp,hsep⟩ := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_component_geometry a b hab hfaces
  have hUnionLip : PParabolic.Analysis.HasLipschitzBoundary (⋃ k, C k) := by
    rw [← hD]
    exact (PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_affine_charts hn a b hab hfaces).1
  have hClips := Wiener.Comparison.finite_separated_union_lipschitz C (fun k => (hprop k).2.1) hsep hUnionLip
  refine ⟨M,C,hD,?_,hcomp,hsep⟩
  intro k
  obtain ⟨hne,hopen,hbound,hconn⟩ := hprop k
  exact ⟨hne,hopen,hbound,hconn,hClips k⟩

/-- A compact set in an
open spatial set has a finite coordinate-box cover with distinct face levels.
The positive radius keeps coverage and closure containment valid under small
perturbations of every face; the empty set is covered by the empty family.-/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_precompact_distinct_box_cover {n : ℕ} (_hn : 2 ≤ n)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (K : Set (PParabolic.Space n)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ (N : ℕ) (lo hi : Fin N → PParabolic.Space n) (δ : ℝ),
      (K.Nonempty → 0 < N) ∧ 0 < δ ∧
      (∀ j i, lo j i < hi j i) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool =>
        if q.2 then hi q.1 i else lo q.1 i)) ∧
      K ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j) ∧
      (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ⊆ D) ∧
      ∀ lo' hi' : Fin N → PParabolic.Space n,
        (∀ j i, |lo' j i - lo j i| < δ) →
        (∀ j i, |hi' j i - hi j i| < δ) →
        (∀ j i, lo' j i < hi' j i) ∧
        K ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo' j) (hi' j) ∧
        (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo' j) (hi' j)) ⊆ D) := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨N, lo, hi, δ, hN, hδ, hbox, hfaces, hcover, hclosure, hrobust⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.exists_robust_distinct_spatial_cover
        K D hK hne hD hKD
    exact ⟨N, lo, hi, δ, (fun _ => hN), hδ, hbox, hfaces, hcover, hclosure, hrobust⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, (fun j => Fin.elim0 j), (fun j => Fin.elim0 j), 1,
      (fun hk => False.elim (hne hk)), by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro j i
      exact Fin.elim0 j
    · intro i q r hqr
      exact Fin.elim0 q.1
    · simp [hKempty]
    · intro j
      exact Fin.elim0 j
    · intro lo' hi' hlo' hhi'
      refine ⟨?_, ?_, ?_⟩
      · intro j i
        exact Fin.elim0 j
      · simp [hKempty]
      · intro j
        exact Fin.elim0 j

end Wiener.Comparison
