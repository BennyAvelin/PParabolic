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
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- For the capacity of an added time slice (arXiv:2610.26466v1, `lem:capacity-time-slice`),
the value at `T` is the canonical past value. -/
theorem capacity_added_time_slice {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (T : ℝ) (hT : T ∈ Ioo d.bottom d.top)
    (hbefore : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom T)
    (x0 : Space n) (ρ : ℝ) (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆ d.domain.carrier) :
    let F := (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ)
    let S := F ×ˢ ({T} : Set ℝ)
    let e : CapacityDatum n :=
      { d with
        compactSet := d.compactSet ∪ S
        isCompact := d.isCompact.union (((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton)
        subset := union_subset d.subset (by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩) }
    (parabolicCapacity hn p hp e).toReal - (parabolicCapacity hn p hp d).toReal =
      ∫ x : F, (d.height - capacitaryPotential hn p hp d
        ⟨(x.val,T), hF x.property, hT⟩)
        ∂Measure.comap (Subtype.val : F → Space n) (volume.restrict F) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.capacity_added_time_slice (hF := hF) (hbefore := hbefore) (hT := hT) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
