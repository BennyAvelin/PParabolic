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
public import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousForcedSlabRepresentative.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- B1 helper: one representative on an entire open whole-space slab. -/
theorem PParabolic.exists_continuous_forced_slab_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (b T M : ℝ) (hbt : b < T) (hM : 0 ≤ M)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ b T U G)
    (heq : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b T U f G)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T))
    (hbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.spaceTimeCylinder univ b T) ∧
      V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T] U ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder univ b T, |V z| ≤ M) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_continuous_forced_slab_representative (hbound := hbound) (hf := hf) (heq := heq) (hlocal := hlocal) (hM := hM) (hbt := hbt) (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
