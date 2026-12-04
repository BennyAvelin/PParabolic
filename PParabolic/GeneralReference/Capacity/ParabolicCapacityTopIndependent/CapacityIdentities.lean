/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ContinuationMeasure

import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization.Proof

/-! Proof-specific identities for the parabolic capacity top-independence result. -/

public section
noncomputable section

namespace PParabolic.Internal.TierC.ParabolicCapacityTopIndependent

/-- (manuscript, `def:reduction`) (manuscript, `def:parabolic-capacity`) (manuscript, `subsec:capacity-foundations`): changing only the stored finite top
leaves the continuation, compact obstacle function, literal continuation
balayage, and the fixed continuation Riesz measure unchanged. -/
theorem top_literal_objects {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) (c : ℝ)
    (hbc : d.bottom < c)
    (hK : d.compactSet ⊆ PParabolic.spaceTimeCylinder d.domain.carrier d.bottom c) :
    let d' : PParabolic.GeneralReference.CapacityDatum n :=
      { d with top := c, bottom_lt_top := hbc, subset := hK }
    PParabolic.GeneralReference.continuation d'.domain d'.bottom =
        PParabolic.GeneralReference.continuation d.domain d.bottom ∧
      (PParabolic.GeneralReference.compactObstacle d').function =
        (PParabolic.GeneralReference.compactObstacle d).function ∧
      PParabolic.GeneralReference.balayage p d'.domain d'.bottom
          (PParabolic.GeneralReference.compactObstacle d') =
        PParabolic.GeneralReference.balayage p d.domain d.bottom
          (PParabolic.GeneralReference.compactObstacle d) ∧
      PParabolic.GeneralReference.continuationMeasure hn p hp d' =
        PParabolic.GeneralReference.continuationMeasure hn p hp d := by
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  let d' : PParabolic.GeneralReference.CapacityDatum n :=
    { d with top := c, bottom_lt_top := hbc, subset := hK }
  have hμ : PParabolic.GeneralReference.IsPotentialRieszMeasure p
      (PParabolic.GeneralReference.continuation d'.domain d'.bottom)
      (PParabolic.GeneralReference.balayage p d'.domain d'.bottom
        (PParabolic.GeneralReference.compactObstacle d'))
      (PParabolic.GeneralReference.continuationMeasure hn p hp d) := by
    simpa only [d', PParabolic.GeneralReference.compactObstacle,
      PParabolic.GeneralReference.balayage,
      PParabolic.GeneralReference.continuationMeasure] using
      (Classical.choose_spec
        (PParabolic.Internal.TierC.existsUnique_continuationMeasure hn p hp d).exists)
  have hchar := PParabolic.Internal.TierC.continuationMeasure_characterization
    hn p hp d' (PParabolic.GeneralReference.continuationMeasure hn p hp d)
  exact (hchar.mp hμ).symm

end PParabolic.Internal.TierC.ParabolicCapacityTopIndependent
