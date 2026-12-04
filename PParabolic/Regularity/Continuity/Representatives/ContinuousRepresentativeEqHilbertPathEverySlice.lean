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
public import PParabolic.Regularity.Continuity.Representatives.ContinuousRepresentativeEqHilbertPathEverySlice.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- B1 helper: identify every interior slice of the original L2 energy path. -/
theorem PParabolic.continuous_representative_eq_hpath_every_slice
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (b T : ℝ) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |V z| ≤ M)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.continuous_representative_eq_hpath_every_slice (D := D) (hD := hD) (hbD := hbD) (b := b) (T := T) (hbt := hbt) (V := V) (hV := hV) (M := M) (hM := hM) (hbound := hbound) (u := u) (hshare := hshare)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
