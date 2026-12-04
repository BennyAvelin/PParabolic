-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauLoss.Proof

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- The singular source clause uses every exponent in (1,2), with a closed
inner ball and the canonical lower representative at every interior time. -/
theorem exists_plateau_loss {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ v : Space n × ℝ → ℝ,
      IsWeakSupersolution p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      HasInitialTraceAtLeast x0 R b s S v →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) ≤ R/2 →
        ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
          essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_plateau_loss (_hp := _hp) (_hn := _hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
