/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.PairedApproximationBasicHelpers
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open MeasureTheory Wiener
open Wiener.Resolutivity.Obstacle

/-- The physical hypotheses give sections and a zero-initial path for each obstacle call. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_source_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F)
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) := by
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  have hs := h30.1 g data a
  refine ⟨⟨⟨⟨F.valueSections g⟩, ⟨hs.1⟩⟩⟩, ⟨⟨⟨hs.2.1⟩⟩, hs.2.2.1⟩⟩

end Wiener.Resolutivity.Argument
end
