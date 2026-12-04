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
public import PParabolic.Regularity.Degenerate.Plateau.HasInitialTraceAtLeastOfContinuousOn.Proof

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- Continuous bottom data imply the source trace alternative. -/
theorem has_initial_trace_at_least_of_continuousOn {n : ℕ}
    (x0 : Space n) (R b s S : ℝ) (_hR : 0 < R) (_hsS : s < S)
    (v : Space n × ℝ → ℝ)
    (_hv : ContinuousOn v
      (FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ico s S))
    (_hbottom : ∀ x ∈ FunctionSpaces.quantitativePhysicalBall x0 R, b ≤ v (x,s)) :
    HasInitialTraceAtLeast x0 R b s S v :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.has_initial_trace_at_least_of_continuousOn (_hbottom := _hbottom) (_hv := _hv) (_hsS := _hsS) (_hR := _hR) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
