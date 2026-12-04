/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionComponents
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
namespace Wiener.Comparison

/-- Distinct coordinate faces give local Lipschitz charts on the finite box union. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary {n N : ℕ} (hn : 2 ≤ n)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i)) :
    PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
  exact (PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_affine_charts hn lo hi hbox hfaces).1

/-- The distinct-face box union is the union of its actual connected components,
whose closures are pairwise disjoint. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components_with_disjoint_closures {n N : ℕ}
    (hn : 2 ≤ n) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    ∃ (M : ℕ) (C : Fin M → Set (PParabolic.Space n)),
      D = ⋃ k, C k ∧
      (∀ k, (C k).Nonempty ∧ IsOpen (C k) ∧ Bornology.IsBounded (C k) ∧
        IsConnected (C k) ∧ PParabolic.Analysis.HasLipschitzBoundary (C k)) ∧
      (∀ k, ∀ x ∈ C k, connectedComponentIn D x = C k) ∧
      Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))) := by
  exact PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components hn lo hi hbox hfaces

/-- The source finite union has Lipschitz boundary and its connected components
have disjoint closures. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_geometry {n N : ℕ}
    (hn : 2 ≤ n) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    PParabolic.Analysis.HasLipschitzBoundary D ∧
    (∃ (M : ℕ) (C : Fin M → Set (PParabolic.Space n)),
      D = ⋃ k, C k ∧
      (∀ k, (C k).Nonempty ∧ IsOpen (C k) ∧ Bornology.IsBounded (C k) ∧
        IsConnected (C k) ∧ PParabolic.Analysis.HasLipschitzBoundary (C k)) ∧
      (∀ k, ∀ x ∈ C k, connectedComponentIn D x = C k) ∧
      Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l)))) := by
  dsimp only
  refine ⟨PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn lo hi hbox hfaces, ?_⟩
  exact PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components_with_disjoint_closures hn lo hi hbox hfaces

end Wiener.Comparison
