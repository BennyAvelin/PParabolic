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
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureOfBall.Proof

/-! The centered-ball identity compares the general parabolic capacity with its finite-cylinder counterpart. (manuscript, `def:parabolic-capacity`) -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The parabolic capacity of a centered ball equals its finite-cylinder capacity. -/
theorem parabolicCapacity_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n) :
    GeneralReference.parabolicCapacity hn p hp (GeneralReference.ofBall d) =
      PParabolic.parabolicCapacity hn p hp d := by
  change
    GeneralReference.capacitaryMeasure hn p hp (GeneralReference.ofBall d)
        (Subtype.val ⁻¹' (GeneralReference.ofBall d).compactSet) =
      PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure
        hn p hp d (Subtype.val ⁻¹' d.compactSet)
  have hmass :
      GeneralReference.capacitaryMeasure hn p hp (GeneralReference.ofBall d)
          (Subtype.val ⁻¹' (GeneralReference.ofBall d).compactSet) =
        PParabolic.capacitaryMeasure hn p hp d (Subtype.val ⁻¹' d.compactSet) := by
    have hEval := congrArg (fun μ : Measure (Space n × ℝ) => μ d.compactSet)
      (capacitaryMeasure_ofBall hn p hp d)
    rw [Measure.map_apply measurable_subtype_coe d.isCompact.measurableSet,
      Measure.map_apply measurable_subtype_coe d.isCompact.measurableSet] at hEval
    simpa only [GeneralReference.ofBall] using hEval
  exact hmass

end PParabolic.Internal.TierC
