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
public import PParabolic.GeneralReference.OfBall

/-! A reference datum on a positive-radius Euclidean ball agrees with the corresponding ball datum. (manuscript, `sec:preliminaries`) (manuscript, `def:reduction`) (manuscript, `def:parabolic-capacity`) -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- Identify a general-reference datum whose carrier is a positive-radius Euclidean ball and whose data agree with the corresponding ball datum. (manuscript, `sec:preliminaries`) (manuscript, `def:reduction`) (manuscript, `def:parabolic-capacity`) -/
theorem exists_eq_ofBall {n : ℕ} (d : PParabolic.GeneralReference.CapacityDatum n)
    (R : ℝ) (hR : 0 < R)
    (hD : d.domain.carrier = PParabolic.euclideanBall R) :
    ∃ d' : PParabolic.CapacityDatum n,
      d = PParabolic.GeneralReference.ofBall d' ∧ d'.radius = R := by
  classical
  let d' : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := d.bottom
      top := d.top
      height := d.height
      compactSet := d.compactSet
      radius_pos := hR
      bottom_lt_top := d.bottom_lt_top
      height_pos := d.height_pos
      isCompact := d.isCompact
      subset := by
        intro z hz
        have hz' := d.subset hz
        simpa only [PParabolic.GeneralReference.cylinder, hD] using hz' }
  refine ⟨d', ?_, rfl⟩
  cases d with
  | mk Q height K hheight hK hsubset =>
    cases Q with
    | mk domain bottom top hbottom =>
      cases domain with
      | mk carrier geometry =>
        change carrier = PParabolic.euclideanBall R at hD
        subst carrier
        rfl

end PParabolic.Internal.TierC
