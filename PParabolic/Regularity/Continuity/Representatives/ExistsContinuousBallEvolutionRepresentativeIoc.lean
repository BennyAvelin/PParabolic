-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Singular.Lower
public import PParabolic.Regularity.Singular.Lower.Extension
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.EvolutionRepresentative
public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousBallEvolutionRepresentativeIoc.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- A positive-time representative including the final slice. -/
theorem PParabolic.exists_continuous_ball_evolution_representative_Ioc
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) 0 T)
    (hsol : PParabolic.IsCauchyDirichletSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
      hT u0 (fun _ _ _ => 0) u)
    (M : ℝ)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u0 x ∧ u0 x ≤ M) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (PParabolic.euclideanBall R ×ˢ Ioc 0 T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (u t : PParabolic.Space n → ℝ) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_continuous_ball_evolution_representative_Ioc (hi := hi) (hsol := hsol) (hR := hR) (hpHigh := hpHigh) (hpLow := hpLow) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
