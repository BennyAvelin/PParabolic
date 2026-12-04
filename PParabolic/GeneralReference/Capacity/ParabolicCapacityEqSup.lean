-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ParabolicCapacity

public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

theorem parabolicCapacity_eq_sup {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    continuationMeasure hn p hp d ∈ admissibleSources p d ∧
    (∀ ν ∈ admissibleSources p d,
      ν (Subtype.val ⁻¹' d.compactSet) ≤ parabolicCapacity hn p hp d) ∧
    parabolicCapacity hn p hp d =
      sSup {m : ℝ≥0∞ | ∃ ν ∈ admissibleSources p d,
        m = ν (Subtype.val ⁻¹' d.compactSet)} :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.parabolicCapacity_eq_sup ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
