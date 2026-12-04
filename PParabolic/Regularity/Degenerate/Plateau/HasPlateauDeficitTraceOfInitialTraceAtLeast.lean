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
public import PParabolic.Regularity.Degenerate.Plateau.HasPlateauDeficitTraceOfInitialTraceAtLeast.Proof

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- A source trace gives the deficit package. This asserts no time regularity. -/
theorem has_plateau_deficit_trace_of_initial_trace_at_least {n : ℕ}
    (p : Exponent) (R b s S : ℝ) (_hR : 0 < R) (_hb : 0 < b) (_hsS : s < S)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (_hv : IsWeakSupersolutionWith p (euclideanBall R ×ˢ Ioo s S) v G)
    (_hnonneg : ∀ᵐ y ∂volume.restrict (euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (_htrace : HasInitialTraceAtLeast (0 : Space n) R b s S v) :
    Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.has_plateau_deficit_trace_of_initial_trace_at_least (_htrace := _htrace) (_hnonneg := _hnonneg) (_hv := _hv) (_hsS := _hsS) (_hb := _hb) (_hR := _hR) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
