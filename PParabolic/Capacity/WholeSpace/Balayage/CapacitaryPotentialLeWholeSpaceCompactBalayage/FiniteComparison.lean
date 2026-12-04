/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Reference.ContinuationGeometry
import PParabolic.GeneralReference.Reference.Restriction

/-! Proof-specific comparison of the finite capacitary potential with the
whole-space compact balayage. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD.CapacitaryPotentialLeWholeSpaceCompactBalayage

/-- The finite capacitary potential is bounded above by the literal whole-space
compact balayage at every point of its reference cylinder. -/
theorem capacitary_potential_le_whole_space_balayage {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (d : PParabolic.GeneralReference.CapacityDatum n)
    (z : PParabolic.GeneralReference.cylinder d.toReferenceCylinder) :
    (PParabolic.GeneralReference.capacitaryPotential hn p hp d z : EReal) ≤
      PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂
        d.compactSet d.isCompact d.height d.height_pos z.val := by
  let G := PParabolic.GeneralReference.continuation d.domain d.bottom
  let obstacle := d.compactSet.indicator
    (fun _ : PParabolic.Space n × ℝ => d.height)
  let zG : G := ⟨z.val, z.property.1, z.property.2.1⟩
  have hraw : ∀ y : G,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p G obstacle y.val ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
          obstacle y.val := by
    intro y
    exact PParabolic.GeneralReference.pointwiseReduction_continuation_le_univ p d y
  have hreg :
      PParabolic.Analysis.Comparison.lowerRegularization G
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p G obstacle) z.val ≤
        PParabolic.Analysis.Comparison.lowerRegularization G
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
            obstacle) z.val := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    refine iSup_le fun r => ?_
    refine le_iSup_of_le r ?_
    change PParabolic.Analysis.Internal.Comparison.ballInfimum
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p G obstacle)
          z.val r.val ≤
        PParabolic.Analysis.Internal.Comparison.ballInfimum
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
            obstacle) z.val r.val
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    apply le_iInf
    intro y
    have hyG : y.val ∈ G := r.property.2 y.property
    exact (iInf_le _ y).trans (hraw ⟨y.val, hyG⟩)
  have hGOpen : IsOpen G :=
    PParabolic.GeneralReference.isOpen_continuation d.domain d.bottom
  have hsmall := PParabolic.Analysis.Internal.Comparison.lowerRegularization_eq_of_open_subset
    hGOpen (Set.subset_univ G)
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ obstacle)
    zG.property
  have hcharacterization :=
    (PParabolic.GeneralReference.continuationPotential_characterization
      hn p hp d (PParabolic.GeneralReference.continuationPotential hn p hp d)).mpr rfl
  have hfiniteRaw :
      (PParabolic.GeneralReference.continuationPotential hn p hp d zG : EReal) =
        PParabolic.Analysis.Comparison.lowerRegularization G
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p G obstacle) z.val := by
    simpa [G, PParabolic.GeneralReference.balayage,
      PParabolic.GeneralReference.compactObstacle, obstacle] using hcharacterization zG
  have hfinite :=
    (PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation
      hn p hp d).1 z
  calc
    (PParabolic.GeneralReference.capacitaryPotential hn p hp d z : EReal) =
        (PParabolic.GeneralReference.continuationPotential hn p hp d zG : EReal) :=
      congrArg (fun x : ℝ => (x : EReal)) hfinite
    _ = PParabolic.Analysis.Comparison.lowerRegularization G
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p G obstacle) z.val :=
      hfiniteRaw
    _ ≤ PParabolic.Analysis.Comparison.lowerRegularization G
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
            obstacle) z.val := hreg
    _ = PParabolic.Analysis.Comparison.lowerRegularization Set.univ
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
            obstacle) z.val := hsmall.symm
    _ = PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂
          d.compactSet d.isCompact d.height d.height_pos z.val := rfl

end PParabolic.Internal.TierD.CapacitaryPotentialLeWholeSpaceCompactBalayage
