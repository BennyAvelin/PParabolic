/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.ObstacleDatum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- The pointwise maximum is the union obstacle on the entire ambient carrier. -/
def maxObstacle {n : ℕ} {D : ReferenceDomain n} {b : ℝ}
    (ψ φ : ObstacleDatum D b) : ObstacleDatum D b where
  function := fun z => max (ψ.function z) (φ.function z)
  nonneg := fun z => (ψ.nonneg z).trans (le_max_left _ _)
  bounded := by
    obtain ⟨A, hA⟩ := ψ.bounded
    obtain ⟨B, hB⟩ := φ.bounded
    refine ⟨max A B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact max_le_max (hA ⟨z, rfl⟩) (hB ⟨z, rfl⟩)
  compactSupport :=
    (ψ.compactSupport.isCompact.union φ.compactSupport.isCompact).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_binop_subset max (max_self 0) _ _)
  support_subset := (tsupport_binop_subset max (max_self 0) _ _).trans
    (union_subset ψ.support_subset φ.support_subset)

end PParabolic.GeneralReference
