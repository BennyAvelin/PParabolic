/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ObstaclePotentialsForNecessity
public import PParabolic.Boundary.Necessity.SourceRestrictionCapacityUse
import PParabolic.Obstacle.Penalty.Necessity.PenaltyActualForcingEnergy
import PParabolic.Capacity.Limits.FiniteMaxPotentialConvergence
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak Wiener.Capacity Wiener.Comparison
open scoped Topology ENNReal NNReal
namespace Wiener.Necessity

/-- The actual narrative penalties satisfy bounded-source restriction on every
compact set in a smaller reference ball. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_penalty_source_restriction_narrative_use {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψQ : ContinuousOn ψ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c))
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψboundsQ : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hfinite : p.val < 2 → ∃ (I : Finset ℕ) (hI : I.Nonempty)
      (ψi : ℕ → PParabolic.Space n × ℝ → ℝ), ψ = I.sup' hI ψi ∧
        ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i)) :
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j T hT).interior t) ∧
      ∀ (D : PParabolic.CapacityDatum n), D.height = a →
        closure (PParabolic.euclideanBall (n := n) D.radius) ⊆ PParabolic.euclideanBall R →
        b < D.bottom → ∀ j,
          (∫ y in D.compactSet, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
            (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding D).toReal := by
  classical
  obtain ⟨hψ, hψbounds, hpE, paths, u, _f, _U, _G, _H, _μ, _ν, _B, _C, hwhole, _hpot⟩ :=
    PParabolic.Boundary.Internal.Necessity.necessity_obstacle_potentials_narrative_use_source hn p hpStanding R hR b c a hbc ha.le
      ψ hψQ hcψ hsψ hψboundsQ hfinite
  obtain ⟨hsol, _huniq, hucont, hsections, hubounds, _hrest⟩ := hwhole
  refine ⟨paths,u,?_,hucont,hubounds,?_,?_⟩
  · intro j T hT
    exact hsol j T hT
  · intro j T hT
    exact (hsections j T hT).2
  · intro D hheight hspace hbottom j
    let S := max (c+1) (D.top+1)
    have hbt : b < S := by dsimp [S]; linarith [le_max_left (c+1) (D.top+1)]
    have htop : D.top < S := by dsimp [S]; linarith [le_max_right (c+1) (D.top+1)]
    obtain ⟨f,z,d,hfm,hf,hP,he,hbound,hfEq⟩ :=
      PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) R b S a hbt
        ψ hψ hψbounds j (u j) (paths j S hbt) (hsol j S hbt)
        (hucont j) (hubounds j) (hsections j S hbt).2
    have hM : 0 ≤ ((j+1:ℕ):ℝ)*a := mul_nonneg (Nat.cast_nonneg _) ha.le
    have huse := PParabolic.Boundary.Internal.Necessity.source_restriction_capacity_use_unstaged hn p hpStanding R D.radius b
      D.bottom D.top S (((j+1:ℕ):ℝ)*a) a D.radius_pos hspace hbottom
      D.bottom_lt_top htop hM ha D.compactSet D.isCompact D.subset f hfm.aestronglyMeasurable
      hf (paths j S hbt) z d hP he hbound
    have hEq : (⟨D.radius,D.bottom,D.top,a,D.compactSet,D.radius_pos,D.bottom_lt_top,
        ha,D.isCompact,D.subset⟩ : PParabolic.CapacityDatum n) = D := by
      cases D with
      | mk radius bottom top height compactSet radius_pos bottom_lt_top height_pos isCompact subset =>
        dsimp at hheight ⊢
        subst height
        rfl
    have hInt : (∫ y in D.compactSet, f y ∂volume) =
        ∫ y in D.compactSet, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.isCompact.isClosed.measurableSet] with y hy
      apply hfEq
      have hy' := D.subset hy
      exact ⟨hspace (subset_closure hy'.1), hbottom.trans hy'.2.1, hy'.2.2.trans htop⟩
    rw [hEq] at huse
    simpa only [hInt] using huse.2.2.2.2.2.2
end Wiener.Necessity
