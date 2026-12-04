-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.LocalEnergy.Degenerate.PlateauPersistence
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.API.EnergyWitnessAndLateralAgreement
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast
public import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauPersistenceOfEnergyTrace.Proof

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- The persistence estimate in the explicitly stated energy class, with a
centre and raw initial traces (manuscript, `suff:persistence`). The general
persistence lemma (manuscript, `lem:persistence`) also covers bounded weak
supersolutions with an L² or almost-everywhere initial trace. -/
theorem exists_plateau_persistence_of_energy_trace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S
        (fun y => v (x0+y.1,y.2)) (fun y => G (x0+y.1,y.2)) →
      -- Deficit-trace premise (manuscript, `suff:persistence`).
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x0+y.1,y.2)) →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) < R/2 →
        z.val.2 < s+κ*b^(2-p.val)*R^p.val →
        (b : EReal) ≤ essLiminf
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_plateau_persistence_of_energy_trace (_hp := _hp) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
