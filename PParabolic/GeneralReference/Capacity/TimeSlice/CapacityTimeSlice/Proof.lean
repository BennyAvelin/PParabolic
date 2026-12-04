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
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SlicePotentialAssembly

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open PParabolic.GeneralReference
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The pure time-slice capacity identity follows from the canonical potential assembly. -/
theorem capacity_time_slice {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (Q : PParabolic.GeneralReference.ReferenceCylinder n)
    (a : ℝ) (ha : 0 < a) (T : ℝ)
    (hT : T ∈ Ioo Q.bottom Q.top)
    (x0 : PParabolic.Space n) (ρ : ℝ)
    (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆
      Q.domain.carrier) :
    let F := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
    let d : PParabolic.GeneralReference.CapacityDatum n :=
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
    (PParabolic.GeneralReference.parabolicCapacity hn p hp d).toReal =
      a * (volume F).toReal := by
  exact PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_old_potential hn p hp Q a ha T hT x0 ρ hF

end PParabolic.Internal.TierC
