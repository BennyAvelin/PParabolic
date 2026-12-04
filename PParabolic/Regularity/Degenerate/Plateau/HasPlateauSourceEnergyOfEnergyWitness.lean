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
public import PParabolic.Regularity.Degenerate.Plateau.HasPlateauSourceEnergyOfEnergyWitness.Proof

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- Actual full-energy data produce the package, independently of any PDE sign.
This is an internal packaging helper, not a claim about arbitrary supersolutions. -/
theorem has_plateau_source_energy_of_energy_witness {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsEnergyExponent n p) (R s S : ℝ)
    (P : FunctionSpaces.Evolution.HPath (euclideanBall (n := n) R) s S)
    (z : FunctionSpaces.Evolution.Time s S → Sobolev p (Analysis.isOpen_euclideanBall R))
    (d : FunctionSpaces.Evolution.Time s S →
      FunctionSpaces.Evolution.DirichletDual hn p (Analysis.isOpen_euclideanBall R)
        (Analysis.isBounded_euclideanBall R))
    (_hfull : FunctionSpaces.Evolution.IsEnergyWitness hn p
      (Analysis.isOpen_euclideanBall R) (Analysis.isBounded_euclideanBall R) hp P z d)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (_hvalue : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        (P.interior t : Space n → ℝ))
    (_hgradient : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => G (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        ((z t).val.snd : Space n → HilbertVec n)) :
    Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.has_plateau_source_energy_of_energy_witness (hn := hn) (p := p) (hp := hp) (R := R) (s := s) (S := S) (P := P) (z := z) (d := d) (_hfull := _hfull) (v := v) (G := G) (_hvalue := _hvalue) (_hgradient := _hgradient)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
