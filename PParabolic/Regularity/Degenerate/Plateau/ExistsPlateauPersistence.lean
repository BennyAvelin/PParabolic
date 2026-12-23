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
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauPersistence.Proof

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- The two degenerate clauses share the same dimensional intrinsic constant.
The bounded-weak clause (manuscript, `lem:persistence`) uses its canonical
representative; the comparison clause (the superparabolic clause of
arXiv:2610.26466v1, `lem:persistence`) allows +infinity and has no height bound. -/
theorem exists_plateau_persistence {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → ℝ,
        IsWeakSupersolution p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
          0 ≤ v y ∧ v y ≤ M) →
        HasInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val →
          (b : EReal) ≤ essLiminf
            (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z) ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → EReal,
        IsSuperparabolic p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∀ y ∈ spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          0 ≤ v y) →
        HasComparisonInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val → (b : EReal) ≤ v z.val) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_plateau_persistence (_hp := _hp) (_hn := _hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
