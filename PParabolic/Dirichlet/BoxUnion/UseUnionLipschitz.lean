/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionLipschitz
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Wiener Wiener.Comparison
namespace Wiener.Resolutivity.Dirichlet

/-- The actual finite union of distinct-faced boxes has Lipschitz boundary. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.box_union_lipschitz {n N : ℕ} (hn : 2 ≤ n)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i)) :
    PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :=
  PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn lo hi hbox hfaces
end Wiener.Resolutivity.Dirichlet
