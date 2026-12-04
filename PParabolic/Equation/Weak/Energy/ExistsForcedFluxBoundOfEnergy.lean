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
public import PParabolic.Equation.Weak.Energy.ExistsForcedFluxBoundOfEnergy.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- lem:forced-flux, with energy-class data and no scalar continuity input. -/
theorem PParabolic.exists_forced_flux_bound_of_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      (∃ M : ℝ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (u.interior t) x ∧ (u.interior t) x ≤ M) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.IsWeakForcedSolution hn p ho hb hp f z d) →
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          ∫ x, (u.interior t) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      ∃ (A : PParabolic.Space n × ℝ → ℝ)
        (Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (u.interior t : PParabolic.Space n → ℝ)) ∧
        Integrable (fun y => ‖Gu y‖^(p.val-1))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y, ‖Gu y‖^(p.val-1)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          C*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*
            S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_forced_flux_bound_of_energy (hp2 := hp2) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
