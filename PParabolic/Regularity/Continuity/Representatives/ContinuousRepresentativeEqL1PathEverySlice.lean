-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Equation.API.WeakForcedSolution
public import PParabolic.Regularity.Continuity.Representatives.ContinuousRepresentativeEqL1PathEverySlice.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- B1 helper: identify the scalar representative with every supplied L1 slice. -/
theorem PParabolic.continuous_representative_eq_l1_path_every_slice
    {n : ℕ} (b T : ℝ) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder univ b T))
    (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.continuous_representative_eq_l1_path_every_slice b T hbt V hV Q hshare
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
