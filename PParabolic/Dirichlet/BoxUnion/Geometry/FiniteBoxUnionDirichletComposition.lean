/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionLipschitz
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteDirichlet
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
namespace Wiener.Comparison

/-- Compose distinct-face box geometry with the componentwise Dirichlet theorem. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_dirichlet_composition {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun k : Fin N × Bool =>
      if k.2 then hi k.1 i else lo k.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    PParabolic.Analysis.HasLipschitzBoundary D ∧
    (∃ (M : ℕ) (C : Fin M → Set (PParabolic.Space n)), D = ⋃ j, C j ∧
      (∀ j, IsOpen (C j) ∧ Bornology.IsBounded (C j) ∧
        IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j)) ∧
      (∀ j, ∀ x ∈ C j, connectedComponentIn D x = C j) ∧
      Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j)))) ∧
    ∀ (a b : ℝ), a < b →
      let Q := D ×ˢ Ioo a b
      let K := closure D ×ˢ Icc a b
      let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
      (∀ f : C(P, ℝ), ∃ u : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn u K ∧ PParabolic.IsWeakSolution p Q u ∧
        (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), u z = f ⟨z, hz⟩) ∧
        ∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
          PParabolic.IsWeakSolution p Q v →
          (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), v z = f ⟨z, hz⟩) →
          ∀ z ∈ K, v z = u z) ∧
      (∀ u v : PParabolic.Space n × ℝ → ℝ, ContinuousOn u K → ContinuousOn v K →
        PParabolic.IsWeakSolution p Q u →
        PParabolic.IsWeakSolution p Q v →
        (∀ z ∈ P, u z ≤ v z) → ∀ z ∈ K, u z ≤ v z) := by
  dsimp only
  have hgeometry := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_geometry hn lo hi hbox hfaces
  obtain ⟨M, C, hD, hprops, hcomp, hsep⟩ := hgeometry.2
  have hD' : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = ⋃ k, C k := by
    change (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = ⋃ k, C k at hD
    exact hD
  have hopen : ∀ k, IsOpen (C k) := fun k => (hprops k).2.1
  have hbounded : ∀ k, Bornology.IsBounded (C k) := fun k => (hprops k).2.2.1
  have hconnected : ∀ k, IsConnected (C k) := fun k => (hprops k).2.2.2.1
  have hlipschitz : ∀ k, PParabolic.Analysis.HasLipschitzBoundary (C k) := fun k => (hprops k).2.2.2.2
  have hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact (hsep hij).mono subset_closure subset_closure
  refine ⟨hgeometry.1, ?_⟩
  constructor
  · refine ⟨M, C, hD', ?_, hcomp, hsep⟩
    intro k
    rcases hprops k with ⟨_, ho, hb, hc, hl⟩
    exact ⟨ho, hb, hc, hl⟩
  · intro a b hab
    rw [hD']
    exact PParabolic.Dirichlet.Internal.Comparison.finite_disjoint_lipschitz_dirichlet_source hn p hp C hopen hbounded
      hconnected hlipschitz hdisjoint a b hab

end Wiener.Comparison
