/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
import PParabolic.Dirichlet.BoxUnion.EarliestSliceCoverAndSeparator
import PParabolic.Supersolutions.Majorants
import Mathlib.Topology.PartitionOfUnity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section

open Set Wiener
open Wiener.Comparison
open scoped Topology

namespace Wiener.Resolutivity.Perron

/-- The Perron-facing comparison contract is the earliest-slice cover and strict
separator theorem proved by the Dirichlet comparison layer. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Perron.exists_earliest_slice_cover_and_separator {n : ℕ} (hn : 1 ≤ n)
    (U F : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hF : IsCompact F)
    (hFU : F ⊆ U) (tstar B : ℝ) (htB : tstar < B)
    (htslice : ∃ z ∈ F, z.2 = tstar)
    (hfirst : ∀ z ∈ F, tstar ≤ z.2) :
    ∃ (N : ℕ) (a b : Fin N → PParabolic.Space n) (σ τ : ℝ) (D : Set (PParabolic.Space n)),
      0 < N ∧
      (∀ j i, a j i < b j i) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool =>
        if q.2 then b q.1 i else a q.1 i)) ∧
      (∀ j, Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
      (∀ j, IsOpen (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
      D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∧
      {x : PParabolic.Space n | (x,tstar) ∈ F} ⊆ D ∧
      σ < tstar ∧ tstar < τ ∧ τ < B ∧
      closure D ×ˢ Icc σ τ ⊆ U ∧
      Disjoint F ((closure D ×ˢ {σ}) ∪ (frontier D ×ˢ Icc σ τ)) ∧
      (∀ {X : Type*} [MetricSpace X] [CompactSpace X]
        (α β : X → EReal) (_hα : UpperSemicontinuous α)
        (_hβ : LowerSemicontinuous β) (_hsep : ∀ x, α x < β x),
        ∃ f : C(X,ℝ), ∀ x, α x < (f x : EReal) ∧ (f x : EReal) < β x) := by
  obtain ⟨N,a,b,σ,τ,D,hDB⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exists_earliest_slice_cover_and_separator
      hn U F hU hF hFU tstar B htB htslice hfirst
  rcases hDB with
    ⟨hN,hab,hface,hbounded,hD,hcover,hσ,hτ,hτB,hslab,hboundary,hseparator⟩
  refine ⟨N,a,b,σ,τ,D,hN,hab,hface,hbounded,?_,hD,hcover,hσ,hτ,hτB,hslab,
    hboundary,hseparator⟩
  intro j
  exact PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (a j) (b j)

end Wiener.Resolutivity.Perron
