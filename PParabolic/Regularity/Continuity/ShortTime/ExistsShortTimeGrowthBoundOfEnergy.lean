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
public import PParabolic.Regularity.Continuity.ShortTime.ExistsShortTimeGrowthBoundOfEnergy.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- lem:growth, stated on the supplied finite-mass continuous L1 path. -/
theorem PParabolic.exists_short_time_growth_bound_of_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (b T : ℝ) (hT : 0 < T)
      (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ R : ℝ, 0 < R → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b (b+T) U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T)) →
      (∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
          y ∉ Kf → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T), 0 ≤ f y) →
      (∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
        0 ≤ U y ∧ U y ≤ M) →
    ∀ (Q : C(Ico b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          (fun x => U (x,t.val))) →
      let ν := (n:ℝ)+p.val/(p.val-2)
      let N₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x)
      let FI := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r.val) b (b+T))
      BddAbove N₀ → BddAbove FI →
      let B := sSup N₀+sSup FI
      T*B^(p.val-2) ≤ c₀ →
      let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b (b+T) =>
        Set.range (fun r : {r : ℝ // 0 < r} => r.val^(-ν) *
          ∫ x in PParabolic.euclideanBall r.val, Q ⟨t.val,t.property.1.le,t.property.2⟩ x)
      (∀ t, BddAbove (A t)) ∧
      BddAbove (Set.range (fun t => sSup (A t))) ∧
      (∀ t r, r ∈ A t → r ≤ C₀*B) ∧
      sSup (Set.range (fun t => sSup (A t))) ≤ C₀*B :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_short_time_growth_bound_of_energy (hp2 := hp2) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
