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
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.HasZeroReferenceValues

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- Admission means existence of a bounded zero-data solution, not all-Radon solvability. -/
def admissibleSources {n : ℕ} (p : Exponent) (d : CapacityDatum n) :
    Set (Measure (continuation d.domain d.bottom)) :=
  {ν | ν.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
    ∃ u : Space n × ℝ → ℝ,
      (∀ z ∈ continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height) ∧
      IsWeakSupersolution p (continuation d.domain d.bottom) u ∧
      IsRieszMeasure p (continuation d.domain d.bottom) u ν ∧
      HasZeroReferenceValues p d.domain d.bottom u}

end PParabolic.GeneralReference
