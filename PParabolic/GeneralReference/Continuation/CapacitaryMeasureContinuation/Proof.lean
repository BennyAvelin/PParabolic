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
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.Capacity.Capacity.CompactContinuation

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The proof assembles the fixed restriction, support, mass, and finite-capacity conclusions. -/
theorem capacitaryMeasure_continuation {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n) :
    Measure.map (Subtype.val : GeneralReference.cylinder d.toReferenceCylinder → Space n × ℝ)
      (GeneralReference.capacitaryMeasure hn p hp d) =
      (Measure.map (Subtype.val : GeneralReference.continuation d.domain d.bottom → Space n × ℝ)
        (GeneralReference.continuationMeasure hn p hp d)).restrict (GeneralReference.cylinder d.toReferenceCylinder) ∧
    (GeneralReference.continuationMeasure hn p hp d).support ⊆
      Subtype.val ⁻¹' d.compactSet ∧
    (GeneralReference.continuationMeasure hn p hp d) univ =
      (GeneralReference.capacitaryMeasure hn p hp d) (Subtype.val ⁻¹' d.compactSet) ∧
    GeneralReference.parabolicCapacity hn p hp d =
      (GeneralReference.continuationMeasure hn p hp d) (Subtype.val ⁻¹' d.compactSet) ∧
    GeneralReference.parabolicCapacity hn p hp d < ⊤ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PParabolic.GeneralReference.map_capacitaryMeasure_eq_restrict_map_continuationMeasure hn p hp d
  · exact PParabolic.GeneralReference.continuationMeasure_support_subset hn p hp d
  · exact (PParabolic.GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p hp d).2.2.1
  · exact (PParabolic.GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p hp d).2.2.2.1
  · exact (PParabolic.GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p hp d).2.2.2.2

end PParabolic.Internal.TierC

end
