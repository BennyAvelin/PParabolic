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
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- M:2413. The pure-slice case is split out for direct consumption. -/
theorem capacity_time_slice {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (Q : ReferenceCylinder n)
    (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : T ∈ Ioo Q.bottom Q.top)
    (x0 : Space n) (ρ : ℝ) (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆ Q.domain.carrier) :
    let F := (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ)
    let d : CapacityDatum n :=
      { Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ }
    (parabolicCapacity hn p hp d).toReal = a * (volume F).toReal :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.capacity_time_slice (hF := hF) (hT := hT) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
