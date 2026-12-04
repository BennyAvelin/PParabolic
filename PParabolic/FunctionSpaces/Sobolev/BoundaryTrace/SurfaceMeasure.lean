/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Euclidean boundary surface measure for the spatial Sobolev trace target. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

/-- The Euclidean codimension-one Hausdorff measure restricted to the actual
boundary. The Hilbert realization avoids the default maximum norm on Space n. -/
def _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure {n : ℕ} (D : Set (PParabolic.Space n)) : Measure (PParabolic.HilbertVec n) :=
  (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
    (PParabolic.HilbertVec.ofVec '' frontier D)

/-- Complete measure characterization on measurable sets in the Euclidean carrier. -/
private theorem boundarySurfaceMeasure_apply {n : ℕ} (D : Set (PParabolic.Space n))
    {A : Set (PParabolic.HilbertVec n)} (hA : MeasurableSet A) :
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D A =
      Measure.hausdorffMeasure ((n : ℝ) - 1) (A ∩ (PParabolic.HilbertVec.ofVec '' frontier D)) :=
  Measure.restrict_apply hA

/-- Boundary classes are measured only on the actual topological boundary. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary {n : ℕ} (D : Set (PParabolic.Space n)) :
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D, ξ ∈ PParabolic.HilbertVec.ofVec '' frontier D := by
  apply ae_restrict_mem
  exact ((PParabolic.HilbertVec.continuousLinearEquivVec n).symm.toHomeomorph.isClosedMap
    _ isClosed_frontier).measurableSet

end Wiener.BoundaryTrace
end
