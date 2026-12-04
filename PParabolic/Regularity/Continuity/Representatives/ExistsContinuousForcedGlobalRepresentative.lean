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
public import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousForcedGlobalRepresentative.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- B1 helper: gluing in space and time produces global scalar continuity. -/
theorem PParabolic.exists_continuous_forced_global_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ a b : ℝ, a < b →
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G)
    (heq : ∀ a b : ℝ, a < b →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G)
    (hf : ∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a b))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᵐ z ∂volume, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, |V z| ≤ M) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_continuous_forced_global_representative (hbound := hbound) (hM := hM) (hf := hf) (heq := heq) (hlocal := hlocal) (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
