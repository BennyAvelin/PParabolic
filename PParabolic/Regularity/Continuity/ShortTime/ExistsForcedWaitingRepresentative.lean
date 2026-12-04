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
public import PParabolic.Regularity.Continuity.ShortTime.ExistsForcedWaitingRepresentative.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- lem:forced-waiting, interpreted on the continuous representative it constructs. -/
theorem PParabolic.exists_forced_waiting_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a b : ℝ, a < b →
        PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G) →
      (∀ a b : ℝ, a < b →
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G) →
      MemLp f ⊤ (volume : Measure (PParabolic.Space n × ℝ)) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ z ∂volume, z ∉ K → f z = 0) →
      (∀ᵐ z ∂volume, 0 ≤ f z) →
      (∃ M : ℝ, ∀ᵐ z ∂volume, 0 ≤ U z ∧ U z ≤ M) →
      (∀ R : ℝ, 0 < R → ∀ j : ℤ,
        (∫ z, f z ∂((volume.restrict (PParabolic.euclideanBall R)).prod
          (volume.restrict (Icc (-4*(2:ℝ)^(-(j:ℝ))) (-2*(2:ℝ)^(-(j:ℝ))))))) ≤
          ε*R^((n:ℝ)+p.val/(p.val-2))*((2:ℝ)^(-(j:ℝ)))^(-(1/(p.val-2)))) →
      (∃ τ : ℝ, U =ᵐ[volume.restrict (univ ×ˢ Iio τ)] (fun _ => 0)) →
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, 0 ≤ V z) ∧
        (∀ t : ℝ, t < 0 →
          let A := Set.range (fun r : {r : ℝ // 0 < r} =>
            r.val^(-((n:ℝ)+p.val/(p.val-2))) *
              ∫ x in PParabolic.euclideanBall r.val, V (x,t))
          BddAbove A ∧ sSup A ≤ C*ε*(-t)^(-(1/(p.val-2)))) ∧
        (∀ t : ℝ, t < 0 → V (0,t) = 0) ∧
        (∀ τ : ℝ, τ < 0 →
          f =ᵐ[volume.restrict (univ ×ˢ Ici τ)] (fun _ => 0) → V (0,0) = 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierB.exists_forced_waiting_representative (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
