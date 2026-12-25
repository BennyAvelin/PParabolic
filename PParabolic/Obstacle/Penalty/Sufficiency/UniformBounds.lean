/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Obstacle.Penalty.SpatialTranslationRepresentatives
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Evolution.PenaltyEquation
public import PParabolic.Existence.Reaction.HorizonCompatibilityProvider
public import PParabolic.Regularity.Singular.Reception.Flux.Identity
public import PParabolic.Analysis.EpsilonYoung
public import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
public import PParabolic.Regularity.Analysis.SmoothApproximation.FiniteSelectionProducer
public import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- The penalty at index `N + 1` has the larger reaction on the positive-part
comparison set for the same nonnegative obstacle. -/
private theorem clippedPenalty_successor_pairing_nonpos (N : ℕ)
    (ξ η v u k : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hξη : ξ ≤ η + k) :
    (((N : ℝ) * max (ξ - max v 0) 0 -
      ((N + 1 : ℕ) : ℝ) * max (η - max u 0) 0) * max (v - u - k) 0) ≤ 0 := by
  by_cases hv : v - u ≤ k
  · rw [max_eq_right (by linarith : v - u - k ≤ 0), mul_zero]
  · have hv0 : 0 ≤ v := by linarith
    rw [max_eq_left hv0, max_eq_left hu]
    have hmax : max (ξ - v) 0 ≤ max (η - u) 0 :=
      max_le_max (by linarith) le_rfl
    have hnonneg : 0 ≤ max (η - u) 0 := le_max_right _ _
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hsucc : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    have hmul₁ := mul_le_mul_of_nonneg_left hmax hN
    have hmul₂ := mul_le_mul_of_nonneg_right hsucc hnonneg
    have hdiff :
        (N : ℝ) * max (ξ - v) 0 -
          ((N + 1 : ℕ) : ℝ) * max (η - u) 0 ≤ 0 := by
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hdiff (le_max_right _ _)

/-- Original-data finite-horizon existence for the literal continuous-obstacle
penalty, at the full standing exponent range. -/
private theorem exists_source_penalty_horizon
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (_hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (_hcψ : HasCompactSupport ψ)
    (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (N : ℕ) (T : ℝ) (hbt : b < T) :
    ∃! u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u := by
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R)
    (b := b) (T := T) N a ha ψ hψ hψbounds
  obtain ⟨u, hsol, _henergy, huniq⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T hbt ((N : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hg 0
  exact ⟨u, hsol, huniq⟩

/-- Cross-index order for two actual original zero-initial solutions with the
same continuous obstacle. Both original equations are used in the comparison. -/
private theorem penalty_evolution_le_successor
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₁)
    (hu₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) u₂) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u₁ t x ≤ u₂ t x := by
  let g₁ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ
  let g₂ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ
  have hg₁ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a ha ψ hψ hψa
  have hg₂ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    (N+1) a ha ψ hψ hψa
  have hi₂ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl, ha⟩
  have hu₂bounds := hu₂.interval_invariant hp hbt hg₂ hi₂
    (Filter.Eventually.of_forall fun y =>
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound (N+1) a ha ψ hψa y.1 y.2 0).1)
    (Filter.Eventually.of_forall fun y => by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [max_eq_left ha, max_eq_right (by linarith [(hψa (y.1,y.2.val)).2])]
      simp only [mul_zero, le_refl])
  obtain ⟨hinit₁, z₁, d₁, h₁⟩ := hu₁
  obtain ⟨hinit₂, z₂, d₂, h₂⟩ := hu₂
  obtain ⟨c, w, hc, hw, hfull⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp
    (fun t => z₁ t - z₂ t) (h₁.1.sub h₂.1) (show (0 : ℝ) ≤ 0 by rfl)
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((u₁-u₂).interior t - c) := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((u₁.interior t-u₂.interior t) - c)
    rw [← ht₁, ← ht₂, ← PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub]
    exact ((hfull t).2.2.2 hp).1
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (d₁ t-d₂ t) (w t) ≤ 0 := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2,
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg₁) u₁ z₁ h₁.1),
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg₂) u₂ z₂ h₂.1)] with t ht₁ ht₂ he₁ he₂ hr₁ hr₂
    have hJ : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z₁ t-z₂ t)) hp) = u₁.interior t-u₂.interior t := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂]
    have hsv : ((z₁ t-z₂ t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => u₁.interior t x-u₂.interior t x := by
      filter_upwards [(z₁ t-z₂ t).toValueLp_ae hp,
        Lp.coeFn_sub (u₁.interior t) (u₂.interior t)] with x hx hy
      rw [hJ] at hx
      exact hx.symm.trans hy
    have hv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max (u₁.interior t x-u₂.interior t x-c x) 0 := by
      filter_upwards [(w t).toValueLp_ae hp, (hfull t).1, hsv, hc] with x hx hy hz hcx
      rw [hx, hy, hz, hcx]
    have hG : ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => if 0 < u₁.interior t x-u₂.interior t x then
          (z₁ t).gradientLp x-(z₂ t).gradientLp x else 0 := by
      filter_upwards [(hfull t).2.1, hsv,
        Lp.coeFn_sub (z₁ t).gradientLp (z₂ t).gradientLp] with x hx hy hz
      rw [hx]
      change (if 0 < (z₁ t-z₂ t).scalarLp x then
        (z₁ t-z₂ t).gradientLp x else 0) = _
      rw [hy, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub, hz]
      rfl
    have hload :
        (∫ x, g₁ x t (u₁.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, g₂ x t (u₂.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
      have hi₁ : Integrable (fun x => g₁ x t (u₁.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
        hr₁.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      have hi₂ : Integrable (fun x => g₂ x t (u₂.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
        hr₂.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      rw [← integral_sub hi₁ hi₂]
      apply integral_nonpos_of_ae
      filter_upwards [hv, hu₂bounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hc] with x hx hu hcx
      rw [← sub_mul, hx]
      have hlow : 0 ≤ u₂.interior t x := hu.1
      simpa [g₁, g₂, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, hcx] using
        (clippedPenalty_successor_pairing_nonpos N (ψ (x,t.val))
          (ψ (x,t.val)) (u₁.interior t x) (u₂.interior t x) 0 le_rfl hlow (by simp))
    have hflux : 0 ≤
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₁ t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₂ t).gradientLp) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hG] with x hx
      rw [← inner_sub_left, hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right, Pi.zero_apply]
        exact le_rfl
    have he₁w := he₁ (w t)
    have he₂w := he₂ (w t)
    change d₁ t (w t)-d₂ t (w t) ≤ 0
    linarith only [he₁w, he₂w, hload, hflux]
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (u₁-u₂) c
    (h₁.2.1.sub h₂.2.1) hw
    (h₁.2.2.2.1.sub hp h₂.2.2.2.1 h₁.2.1 h₂.2.1) hshared
  have hinit : (u₁-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0
    rw [hinit₁, hinit₂, sub_self]
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (0 : PParabolic.FunctionSpaces.ValueLp D) c = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D), hc] with x hx hy
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx, hy]
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hinit, hzE, sub_zero] at hEt
  have hI : (∫ τ, (d₁ τ-d₂ τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((u₁-u₂) t) c)
  have horder := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [horder, Lp.coeFn_sub (u₁ t) (u₂ t), hc] with x hx hy hz
  change (u₁ t-u₂ t) x ≤ c x at hx
  rw [hy, hz] at hx
  change u₁ t x-u₂ t x ≤ 0 at hx
  exact sub_nonpos.mp hx

/-- The order between the penalty solutions at indices `N` and `N + 1` for the
original compactly supported obstacle data at any finite horizon. -/
private theorem exists_source_penalty_successor_pair_order
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (N : ℕ) (T : ℝ) (hbt : b < T) :
    ∃ u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₁ ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) u₂ ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        u₁ t x ≤ u₂ t x) := by
  obtain ⟨u₁, hu₁, _⟩ := exists_source_penalty_horizon
    n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hbt
  obtain ⟨u₂, hu₂, _⟩ := exists_source_penalty_horizon
    n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds (N+1) T hbt
  exact ⟨u₁, u₂, hu₁, hu₂,
    penalty_evolution_le_successor hn p (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp b T hbt N a ha ψ
      hψ hψbounds u₁ u₂ hu₁ hu₂⟩

/-- Bounds of the original penalty path, together with source vanishing at
every time-space point outside the obstacle support. -/
private theorem penalty_solution_bounds_and_source_off_support
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (x,t.val) ∉ tsupport ψ →
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) = 0) := by
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a ha ψ hψ hψa
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl, ha⟩
  have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 0 :=
    Filter.Eventually.of_forall fun y =>
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hψa y.1 y.2 0).1
  have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 a ≤ 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    rw [max_eq_left ha, max_eq_right (by linarith [(hψa (y.1,y.2.val)).2])]
    simp only [mul_zero, le_refl]
  have hbounds := hu.interval_invariant hp hbt hg hi hg0 hga
  refine ⟨hbounds, ?_⟩
  intro t
  filter_upwards [hbounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
  intro hnot
  have hψzero : ψ (x,t.val) = 0 :=
    image_eq_zero_of_notMem_tsupport hnot
  have hsub : ψ (x,t.val) - max (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0 ≤ 0 := by
    rw [hψzero]
    exact sub_nonpos.mpr (le_max_right (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0)
  change (N : ℝ) * max
    (ψ (x,t.val) - max (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0) 0 = 0
  rw [max_eq_right hsub, mul_zero]

/-- Before a time interval on which the obstacle is identically zero, the
original zero-initial penalty path is zero at every closed endpoint. -/
private theorem penalty_solution_zero_on_source_free_prefix
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hfree : ∀ x s, s ∈ Icc b t.val → ψ (x,s) = 0) :
    u t = 0 := by
  by_cases hbt' : b < t.val
  · have htT : t.val ≤ T := t.property.2
    have hr := hu.restrictHorizon hbt' htT
    have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
      N a ha ψ hψ hψa
    have hgr := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.restrictHorizon (hg := hg) hb htT)
    have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
      rw [hx]
      exact ⟨le_rfl, le_rfl⟩
    have hzero (x : PParabolic.Space n) (s : PParabolic.FunctionSpaces.Evolution.Time b t.val) :
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x (PParabolic.Existence.Evolution.horizonTimeInclusion htT s) 0 = 0 := by
      change (N : ℝ) * max (ψ (x,s.val) - max 0 0) 0 = 0
      rw [hfree x s.val ⟨s.property.1.le, s.property.2.le⟩]
      simp only [max_self, sub_self, mul_zero]
    have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b t.val,
        0 ≤ (fun x τ s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x
          (PParabolic.Existence.Evolution.horizonTimeInclusion htT τ) s) y.1 y.2 0 :=
      Filter.Eventually.of_forall fun y => (hzero y.1 y.2).ge
    have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b t.val,
        (fun x τ s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x
          (PParabolic.Existence.Evolution.horizonTimeInclusion htT τ) s) y.1 y.2 0 ≤ 0 :=
      Filter.Eventually.of_forall fun y => (hzero y.1 y.2).le
    have hbounds := hr.interval_invariant hp hbt' hgr hi hg0 hga
    let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t.val := ⟨t.val, t.property.1, le_rfl⟩
    have hpath : (u.restrictHorizon htT) s = u t := by
      apply congrArg u
      apply Subtype.ext
      rfl
    apply Lp.ext
    filter_upwards [hbounds s, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rw [hpath] at hx
    change 0 ≤ u t x ∧ u t x ≤ 0 at hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
    have hval : (u t : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) := le_antisymm hx.2 hx.1
    rw [hval, ← hz]
  · have hbtEq : t.val = b := by linarith [t.property.1]
    have htEq : t = PParabolic.FunctionSpaces.Evolution.initialTime hbt := by
      apply Subtype.ext
      exact hbtEq
    rw [htEq, hu.1]

/-- The source obstacle produces a compatible family of original solutions at
all finite horizons. The family carries cross-index order, overlap equality,
the source-free initial interval, and source support. -/
private theorem exists_source_penalty_continuations
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ u₁ u₂ : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u₁ T hT)) ∧
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) (u₂ T hT)) ∧
      (∀ T hT t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        u₁ T hT t x ≤ u₂ T hT t x) ∧
      (∀ T₁ T₂ hT₁ hT₂ (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
        u₁ T₁ hT₁ t = u₁ T₂ hT₂ ⟨t.val, t.property.1,
          le_trans t.property.2 hT⟩) ∧
      (∀ T₁ T₂ hT₁ hT₂ (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
        u₂ T₁ hT₁ t = u₂ T₂ hT₂ ⟨t.val, t.property.1,
          le_trans t.property.2 hT⟩) ∧
      (∀ T hT t, (∀ x s, s ∈ Icc b t.val → ψ (x,s) = 0) →
        u₁ T hT t = 0 ∧ u₂ T hT t = 0) ∧
      (∀ T hT t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        (x,t.val) ∉ tsupport ψ →
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u₁ T hT) t x) = 0) ∧
      (∀ T hT t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        (x,t.val) ∉ tsupport ψ →
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u₂ T hT) t x) = 0) := by
  classical
  let u₁ : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T :=
    fun T hT => (exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds N T hT).exists.choose
  let u₂ : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T :=
    fun T hT => (exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds (N+1) T hT).exists.choose
  have hu₁ (T : ℝ) (hT : b < T) : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u₁ T hT) :=
    (exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds N T hT).exists.choose_spec
  have hu₂ (T : ℝ) (hT : b < T) : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) (u₂ T hT) :=
    (exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds (N+1) T hT).exists.choose_spec
  refine ⟨u₁, u₂, hu₁, hu₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT t
    exact penalty_evolution_le_successor hn p (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp b T hT N a ha ψ
      hψ hψbounds (u₁ T hT) (u₂ T hT) (hu₁ T hT) (hu₂ T hT) t
  · intro T₁ T₂ hT₁ hT₂ hT t
    have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R)
      (b := b) (T := T₂) N a ha ψ hψ hψbounds
    have hu1' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT₁ 0
        (fun x τ s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x (PParabolic.Existence.Evolution.horizonTimeInclusion hT τ) s)
        (u₁ T₁ hT₁) := by
      convert hu₁ T₁ hT₁ using 1
      ext x τ s
      rfl
    exact PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
      n hn p hp (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T₁ T₂ hT₁ hT ((N : ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hg 0
      (u₁ T₁ hT₁) (u₁ T₂ hT₂) hu1' (hu₁ T₂ hT₂) t
  · intro T₁ T₂ hT₁ hT₂ hT t
    have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R)
      (b := b) (T := T₂) (N+1) a ha ψ hψ hψbounds
    have hu2' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT₁ 0
        (fun x τ s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x (PParabolic.Existence.Evolution.horizonTimeInclusion hT τ) s)
        (u₂ T₁ hT₁) := by
      convert hu₂ T₁ hT₁ using 1
      ext x τ s
      rfl
    exact PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
      n hn p hp (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T₁ T₂ hT₁ hT (((N+1 : ℕ) : ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) hg 0
      (u₂ T₁ hT₁) (u₂ T₂ hT₂) hu2' (hu₂ T₂ hT₂) t
  · intro T hT t hfree
    exact ⟨penalty_solution_zero_on_source_free_prefix hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT
      N a ha ψ hψ hψbounds (u₁ T hT) (hu₁ T hT) t hfree,
      penalty_solution_zero_on_source_free_prefix hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT
      (N+1) a ha ψ hψ hψbounds (u₂ T hT) (hu₂ T hT) t hfree⟩
  · intro T hT t
    exact (penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT N a ha ψ hψ hψbounds (u₁ T hT) (hu₁ T hT)).2 t
  · intro T hT t
    exact (penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT (N+1) a ha ψ hψ hψbounds (u₂ T hT) (hu₂ T hT)).2 t

end Wiener.Evolution.Penalty
end



namespace Wiener.Evolution.Penalty

open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology

/-- Continuous representatives inherit the order of the actual energy paths.
The conclusion is pointwise in the open spatial domain at every closed time. -/
private theorem continuous_representatives_preserve_path_order
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ} (_hbt : b < T)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U V : PParabolic.Space n × ℝ → ℝ)
    (hUc : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContinuousOn (fun x => U (x,t.val)) D)
    (hVc : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContinuousOn (fun x => V (x,t.val)) D)
    (hU : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (x,t.val) = u t x)
    (hV : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, V (x,t.val) = v t x)
    (horder : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u t x ≤ v t x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x ∈ D, U (x,t.val) ≤ V (x,t.val) := by
  intro t x hx
  have hae : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, U (y,t.val) ≤ V (y,t.val) := by
    filter_upwards [hU t, hV t, horder t] with y hyU hyV hy
    rw [hyU, hyV]
    exact hy
  let q : PParabolic.Space n → ℝ := fun y => max (U (y,t.val)-V (y,t.val)) 0
  have hq0 : q =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
    filter_upwards [hae] with y hy
    dsimp [q]
    rw [max_eq_right (sub_nonpos.mpr hy)]
  have hqc : ContinuousOn q D := by
    have hc : Continuous (fun z : ℝ => max z 0) := continuous_id.max continuous_const
    change ContinuousOn (fun y => max (U (y,t.val)-V (y,t.val)) 0) D
    exact hc.continuousOn.comp ((hUc t).sub (hVc t)) (fun _ _ => Set.mem_univ _)
  have hqeq := Measure.eqOn_open_of_ae_eq hq0 hD hqc continuousOn_const
  have hqx := hqeq hx
  change max (U (x,t.val)-V (x,t.val)) 0 = 0 at hqx
  by_contra hnot
  have hnot' : ¬ U (x,t.val)-V (x,t.val) ≤ 0 := by
    intro h
    apply hnot
    exact sub_nonpos.mp h
  have hpos : 0 < U (x,t.val)-V (x,t.val) := lt_of_not_ge hnot'
  rw [max_eq_left hpos.le] at hqx
  linarith

end Wiener.Evolution.Penalty
end

public section
noncomputable section
namespace Wiener.Evolution.Penalty

open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology

private theorem ball_subset_of_lt {n : ℕ} {r R : ℝ} (hrR : r < R) :
    PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall (n := n) R := by
  intro x hx
  change PParabolic.spatialLength x < r at hx
  change PParabolic.spatialLength x < R
  exact lt_trans hx hrR

/-- Smooth-obstacle data give pointwise order for the continuous representatives
of the `N` and `N + 1` energy solutions. The inner radius is the compact-support
margin for the spatial cutoff. -/
private theorem exists_smooth_penalty_successor_representative_order
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R r b c T : ℝ) (hR : 0 < R) (hr : 0 < r) (hrR : r < R)
    (hbc : b < c) (hcT : c < T)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ u v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T, ∃ U V : PParabolic.Space n × ℝ → ℝ,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) v ∧
      ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      ContinuousOn V ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U (x,t.val) = u t x) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        V (x,t.val) = v t x) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x ∈ PParabolic.euclideanBall R,
        U (x,t.val) ≤ V (x,t.val)) := by
  let hsR : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    exact ⟨ball_subset_of_lt hrR (hsψ hz).1, (hsψ hz).2⟩
  obtain ⟨u₁,u₂,hu₁,hu₂,horder⟩ := exists_source_penalty_successor_pair_order
    n hn p hp R hR b c hbc a ha ψ hψ.continuous hcψ hsR hψbounds N T
    (lt_trans hbc hcT)
  obtain ⟨U,hUc,hUae,_,_,_,_⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_joint_lipschitz_representative
      hn p a r R b T ha hr hrR (lt_trans hbc hcT) hp ψ hψ hcψ
      (by
        intro z hz
        exact ⟨(hsψ hz).1, ⟨(hsψ hz).2.1,
          lt_trans (hsψ hz).2.2 hcT⟩⟩)
      hψbounds N hN u₁ hu₁
  have hNnext : 1 ≤ N+1 := by omega
  obtain ⟨V,hVc,hVae,_,_,_,_⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_joint_lipschitz_representative
      hn p a r R b T ha hr hrR (lt_trans hbc hcT) hp ψ hψ hcψ
      (by
        intro z hz
        exact ⟨(hsψ hz).1, ⟨(hsψ hz).2.1,
          lt_trans (hsψ hz).2.2 hcT⟩⟩)
      hψbounds (N+1) hNnext u₂ hu₂
  have hUc' : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ContinuousOn (fun x => U (x,t.val)) (PParabolic.euclideanBall R) := by
    intro t
    have hsection : ContinuousOn (fun x : PParabolic.Space n => (x,t.val)) (PParabolic.euclideanBall R) :=
      continuousOn_id.prodMk continuousOn_const
    have hmap : Set.MapsTo (fun x : PParabolic.Space n => (x,t.val)) (PParabolic.euclideanBall R)
        ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) := by
      intro x hx
      change PParabolic.spatialLength x < R at hx
      exact ⟨hx.le, ⟨t.property.1,t.property.2⟩⟩
    simpa only [Function.comp_def] using hUc.comp hsection hmap
  have hVc' : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ContinuousOn (fun x => V (x,t.val)) (PParabolic.euclideanBall R) := by
    intro t
    have hsection : ContinuousOn (fun x : PParabolic.Space n => (x,t.val)) (PParabolic.euclideanBall R) :=
      continuousOn_id.prodMk continuousOn_const
    have hmap : Set.MapsTo (fun x : PParabolic.Space n => (x,t.val)) (PParabolic.euclideanBall R)
        ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) := by
      intro x hx
      change PParabolic.spatialLength x < R at hx
      exact ⟨hx.le, ⟨t.property.1,t.property.2⟩⟩
    simpa only [Function.comp_def] using hVc.comp hsection hmap
  have hpoint := continuous_representatives_preserve_path_order
    (PParabolic.Analysis.isOpen_euclideanBall R) (lt_trans hbc hcT) u₁ u₂ U V hUc' hVc' hUae hVae horder
  exact ⟨u₁,u₂,U,V,hu₁,hu₂,hUc,hVc,hUae,hVae,hpoint⟩

end Wiener.Evolution.Penalty
end
end



public section
noncomputable section
open Set MeasureTheory Wiener
open scoped ENNReal Topology

namespace Wiener.Evolution.Penalty

/-- Compatible finite-horizon H paths determine one continuous path on the
closed half-line. The value at a time is independent of the chosen horizon. -/
private theorem compatible_horizon_path_gluing
    {n : ℕ} (D : Set (PParabolic.Space n)) (b : ℝ)
    (u : (T : ℝ) → b < T → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hcompat : ∀ T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
      u T₁ hT₁ t = u T₂ hT₂ ⟨t.val,t.property.1,le_trans t.property.2 hT⟩) :
    ∃ U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D,
      Continuous U ∧
      ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        U ⟨t.val,t.property.1⟩ = u T hT t := by
  let U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D := fun s =>
    u (s.val + 1) (lt_of_le_of_lt s.property (by linarith))
      ⟨s.val,s.property,by linarith⟩
  have hvalue (T : ℝ) (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      U ⟨t.val,t.property.1⟩ = u T hT t := by
    by_cases hTS : T ≤ t.val + 1
    · have h := hcompat T (t.val+1) hT
        (lt_of_le_of_lt t.property.1 (by linarith)) hTS t
      simpa only [U] using h.symm
    · have hST : t.val + 1 ≤ T := le_of_not_ge hTS
      let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (t.val+1) := ⟨t.val,t.property.1,by linarith⟩
      have h := hcompat (t.val+1) T (lt_of_le_of_lt t.property.1 (by linarith))
        hT hST s
      simpa only [U] using h
  have hcontAt (s₀ : Set.Ici b) : ContinuousAt U s₀ := by
    let T₀ := s₀.val + 1
    have hT₀ : b < T₀ := lt_of_le_of_lt s₀.property (by dsimp [T₀]; linarith)
    let V : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D := fun s =>
      u T₀ hT₀ (projIcc b T₀ hT₀.le s.val)
    have hV : Continuous V := by
      exact (u T₀ hT₀).continuous.comp
        ((continuous_projIcc (h := hT₀.le)).comp continuous_subtype_val)
    have hopen : IsOpen {s : Set.Ici b | s.val < T₀} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hmem : s₀ ∈ {s : Set.Ici b | s.val < T₀} := by
      dsimp [T₀]
      linarith
    have hlocal : ∀ᶠ s : Set.Ici b in 𝓝 s₀, U s = V s := by
      filter_upwards [hopen.mem_nhds hmem] with s hs
      let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₀ := ⟨s.val,s.property,le_of_lt hs⟩
      have hproj : projIcc b T₀ hT₀.le s.val = t :=
        projIcc_of_mem hT₀.le ⟨s.property,le_of_lt hs⟩
      have hsEq : (⟨t.val,t.property.1⟩ : Set.Ici b) = s := by
        apply Subtype.ext
        rfl
      change U s = u T₀ hT₀ (projIcc b T₀ hT₀.le s.val)
      rw [hproj]
      rw [← hsEq]
      exact hvalue T₀ hT₀ t
    exact hV.continuousAt.congr_of_eventuallyEq hlocal
  refine ⟨U, continuous_iff_continuousAt.mpr hcontAt, ?_⟩
  intro T hT t
  exact hvalue T hT t

/-- The actual continuous-obstacle penalty continuations assemble into global
continuous H paths for both consecutive penalty indices. -/
private theorem exists_source_penalty_global_paths
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ u₁ u₂ : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ U V : Set.Ici b → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
      Continuous U ∧ Continuous V ∧
      (∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        U ⟨t.val,t.property.1⟩ = u₁ T hT t ∧
        V ⟨t.val,t.property.1⟩ = u₂ T hT t) ∧
      (∀ T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u₁ T hT)) ∧
      (∀ T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) (u₂ T hT)) := by
  obtain ⟨u₁,u₂,hu₁,hu₂,_horder,hc₁,hc₂,_hprefix,_hsupp₁,_hsupp₂⟩ :=
    exists_source_penalty_continuations n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ
      hψbounds N
  obtain ⟨U,hU,hUval⟩ := compatible_horizon_path_gluing
    (PParabolic.euclideanBall R) b u₁ hc₁
  obtain ⟨V,hV,hVval⟩ := compatible_horizon_path_gluing
    (PParabolic.euclideanBall R) b u₂ hc₂
  refine ⟨u₁,u₂,U,V,hU,hV,?_,hu₁,hu₂⟩
  intro T hT t
  exact ⟨hUval T hT t,hVval T hT t⟩

end Wiener.Evolution.Penalty
end
end


public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- The continuous-obstacle penalty solution on a finite horizon has full
energy and representative data from the reaction-evolution existence and
uniqueness theorem. -/
private theorem exists_source_penalty_energy_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c T : ℝ) (_hbc : b < c) (hbt : b < T)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
    ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
      MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u U G ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
        0 ≤ U y ∧ U y ≤ a ∧
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
          (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u t x ∧ u t x ≤ a) := by
  have _hc := hcψ
  have _hs := hsψ
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N : ℝ) * a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ hψbounds
  obtain ⟨u, hsol, ⟨z,d,_U0,_G0,hw,_hr0,_he0,_hclip⟩, _huniq⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp D ho hb
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T hbt ((N : ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hg 0
  have hψm : NullMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hψ.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable.nullMeasurable
  have hψa : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ ψ (y.1,y.2.val) ∧ ψ (y.1,y.2.val) ≤ a :=
    Eventually.of_forall fun y => hψbounds (y.1,y.2.val)
  obtain ⟨U,G,hr,hU,hG,he⟩ := hw.exists_joint_energy_representatives hp hbt hg
  have hclip_form : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s = (N : ℝ) *
        max (ψ (y.1,y.2.val)-max s 0) 0 :=
    Eventually.of_forall fun _ => fun _ => rfl
  have hdata := hsol.clipped_bounds hp hbt hg rfl hr (a := a) (N := (N : ℝ))
    (ψ := fun x t => ψ (x,t.val)) hψa hclip_form
  exact ⟨u,z,d,U,G,hsol,hw,hr,hU,hG,he,hdata.1,hdata.2⟩

/-- A separable smooth test applied to the same original continuous-obstacle
penalty solution gives the literal source and flux identity. -/
private theorem source_penalty_separable_test_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {R b c T : ℝ} (_hR : 0 < R) (_hbc : b < c)
    (hbt : b < T) (hcT : c < T)
    (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (_hcψ : HasCompactSupport ψ)
    (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (_hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u z U G)
    (_hU : MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T))
    (hclip : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
      0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
        (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ PParabolic.euclideanBall R)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo b c) :
    Integrable (fun y => U y * ξ y.1 * deriv θ y.2.val)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
    (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0 * ξ y.1 * θ y.2.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
      -(∫ y, U y * ξ y.1 * deriv θ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := by
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
  have hfmeas : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp [f]
    exact (aestronglyMeasurable_const.mul
      (((hψ.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).aemeasurable.sub
          hrep.1.aemeasurable).max aemeasurable_const).aestronglyMeasurable)
  have hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ (N : ℝ)*a := by
    filter_upwards [hclip] with y hy
    dsimp only [f]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    apply max_le
    · exact sub_le_iff_le_add.mpr ((hψbounds (y.1,y.2.val)).2.trans
        (le_add_of_nonneg_right hy.1))
    · exact ha
  let zs : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  let heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zs d := by
    have hclip_sec' := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hclip)
    have hclip_sec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ U (x,t) ∧ U (x,t) ≤ a := by
      filter_upwards [hclip_sec'] with t ht
      filter_upwards [ht] with x hx
      simpa using And.intro hx.1 hx.2.1
    filter_upwards [hw.2.2.2.2, hclip_sec, hrep.2.2] with t ht hct hrt
    intro v
    have hsource : (fun x => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) := by
      filter_upwards [hct, hrt.1] with x hy hu
      dsimp only [f]
      rw [hu]
      -- The path values are nonnegative, so the clipped and literal laws agree.
      have hnonneg : 0 ≤ u.interior t x := by rw [← hu]; exact hy.1
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [max_eq_left hnonneg]
    have hload : (∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      exact hsource.mono fun x hx => congrArg
        (fun s => s * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) hx
    rw [hload]
    simpa only [zs,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t := by
    filter_upwards [hrep.2.2] with t ht
    exact ht.1
  have hGshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).gradientLp := by
    filter_upwards [hrep.2.2] with t ht
    exact ht.2
  exact PParabolic.Regularity.Internal.Reception.Singular.forced_separable_test_identity hp ((N : ℝ)*a)
    (hw.toFullEnergyWitness hp) heq hrep.1 hshare hfmeas hfb hG hGshare
    ξ θ hξ hcξ hsξ hθ hcθ (hsθ.trans (Ioo_subset_Ioo le_rfl hcT.le))

/-- Testing the source energy identity by the actual solution gives the literal
finite-horizon estimate with its own source mass. -/
private theorem exists_source_penalty_finite_horizon_energy_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c T : ℝ) (hbc : b < c) (hbt : b < T)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
    ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
      MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u U G ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
        0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
          (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      0 ≤ ∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
        ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 +
          (∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
  obtain ⟨u,z,d,U,G,hsol,hw,hrep,hU,hG,he,hclip,_hpath⟩ :=
    exists_source_penalty_energy_data n hn p hp R hR b c T hbc hbt a ha ψ
      hψ hcψ hsψ hψbounds N
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    (N : ℝ) * max (ψ (y.1,y.2.val)-U y) 0
  let hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N : ℝ)*a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ hψbounds
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    dsimp [μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
    infer_instance
  have hfmeas : AEStronglyMeasurable f μ := by
    dsimp [f,μ]
    exact (aestronglyMeasurable_const.mul
      (((hψ.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).aemeasurable.sub
          hrep.1.aemeasurable).max aemeasurable_const).aestronglyMeasurable)
  have hfb : ∀ᵐ y ∂μ, ‖f y‖ ≤ (N : ℝ)*a := by
    filter_upwards [hclip] with y hy
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    apply max_le
    · exact sub_le_iff_le_add.mpr ((hψbounds (y.1,y.2.val)).2.trans
        (le_add_of_nonneg_right hy.1))
    · exact ha
  have hfi : Integrable f μ :=
    (MemLp.of_bound hfmeas ((N : ℝ)*a) hfb : MemLp f 1 μ).integrable le_rfl
  have hfnn : ∀ᵐ y ∂μ, 0 ≤ f y := by
    filter_upwards with y
    dsimp [f]
    exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hM : 0 ≤ ∫ y, f y ∂μ := integral_nonneg_of_ae hfnn
  have hUbound : ∀ᵐ y ∂μ, ‖U y‖ ≤ a := by
    filter_upwards [hclip] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2.1
  have hwork : Integrable (fun y => f y * U y) μ := hfi.mul_bdd hrep.1 hUbound
  have hreact : Integrable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) * U y) μ :=
    ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hb hrep.1 2)).integrable_mul hU
  have hsourceEq :
      (∫ τ, ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x τ (U (x,τ)) * U (x,τ)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ y, f y * U y ∂μ := by
    calc
      _ = ∫ y, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) * U y ∂μ := by
        simpa only [μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using (integral_prod_symm _ hreact).symm
      _ = ∫ y, f y * U y ∂μ := by
        apply integral_congr_ae
        filter_upwards [hclip] with y hy
        dsimp only [f]
        rw [hy.2.2]
  have hwork_le : ∫ y, f y * U y ∂μ ≤ a * (∫ y, f y ∂μ) := by
    calc
      _ ≤ ∫ y, a * f y ∂μ := by
        apply integral_mono_ae hwork (hfi.const_mul a)
        filter_upwards [hclip] with y hy
        have hfy : 0 ≤ f y := by
          dsimp [f]
          exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
        calc
          f y * U y ≤ f y * a := mul_le_mul_of_nonneg_left hy.2.1 hfy
          _ = a * f y := by ring
      _ = a * (∫ y, f y ∂μ) := by rw [integral_const_mul]
  have hE := he (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
  have hE0 : ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 +
      (∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) =
      ∫ τ, ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x τ (U (x,τ)) * U (x,τ)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
    have huinit : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := hsol.1
    have hh := hE
    rw [huinit] at hh
    norm_num at hh
    simpa only [D] using hh
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = Set.univ := by
      ext τ
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, Set.mem_ofPred_eq, Set.mem_univ,
        PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨τ.property.1, τ.property.2.le⟩
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    rw [hset, Measure.restrict_univ]
  rw [hfull] at hE0
  rw [hsourceEq] at hE0
  refine ⟨u,z,d,U,G,hsol,hw,hrep,hU,hG,he,hclip,hfi,hM,?_⟩
  linarith

/-- Young absorption for the flux term once the solution energy is bounded by
the same source mass that appears in the cutoff identity. -/
private theorem cutoff_flux_sublinear_absorption (p : PParabolic.Exponent)
    (a M E B F : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hEbound : E ≤ a*M)
    (hF : |F| ≤ B * E ^ ((p.val-1)/p.val)) :
    |F| ≤ M/2 +
      (((p.conjugate/2) ^ (-p.val/p.conjugate)) / p.val) *
        (B * a ^ ((p.val-1)/p.val)) ^ p.val := by
  let α : ℝ := (p.val-1)/p.val
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hpair : p.conjugate.HolderConjugate p.val :=
    (Real.HolderConjugate.conjExponent p.one_lt).symm
  have hε : (0:ℝ) < 1/2 := by norm_num
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.conjugate p.val (1/2)
    (M ^ α) (B * a ^ α) hpair hε
    (Real.rpow_nonneg hM α) (mul_nonneg hB (Real.rpow_nonneg ha α))
  have hαpair : α * p.conjugate = 1 := by
    dsimp [α]
    rw [PParabolic.Exponent.conjugate]
    field_simp [sub_ne_zero.mpr p.one_lt.ne']
    exact mul_inv_cancel₀ p.pos.ne'
  have hx : (M ^ α) ^ p.conjugate = M := by
    rw [← Real.rpow_mul hM, hαpair, Real.rpow_one]
  have hprod : B * (a*M)^α = M^α * (B*a^α) := by
    rw [Real.mul_rpow ha hM]
    ring
  have hflux : B * E^α ≤ B * (a*M)^α := by
    apply mul_le_mul_of_nonneg_left _ hB
    exact Real.rpow_le_rpow hE hEbound hα
  calc
    |F| ≤ B * E^α := hF
    _ ≤ B * (a*M)^α := hflux
    _ = M^α * (B*a^α) := hprod
    _ ≤ (1/2 : ℝ) * (M^α)^p.conjugate +
        (((p.conjugate/2) ^ (-p.val/p.conjugate)) / p.val) *
          (B*a^α)^p.val := by
      have hcoef : p.conjugate * (1/2 : ℝ) = p.conjugate / 2 := by ring
      rw [hcoef] at hy
      exact hy
    _ = M/2 +
        (((p.conjugate/2) ^ (-p.val/p.conjugate)) / p.val) *
          (B*a^α)^p.val := by rw [hx]; ring

/-- The source cutoff identity for the actual bounded-obstacle penalty solution,
with a source-mass estimate independent of the penalty index. The cutoffs are
selected from projections of the original source support. -/
private theorem exists_source_penalty_cutoff_mass_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c T : ℝ)
    (hbc : b < c) (hcT : c < T)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
    ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
    ∃ ξ : PParabolic.Space n → ℝ, ∃ θ : ℝ → ℝ, ∃ C : ℝ,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
      PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u U G ∧
      ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 +
        (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ PParabolic.euclideanBall R ∧
      (∀ x, ξ x ∈ Icc 0 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo b c ∧
      (∀ t, θ t ∈ Icc 0 1) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U y * ξ y.1 * deriv θ y.2.val)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0 *
          ξ y.1 * θ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
        -(∫ y, U y * ξ y.1 * deriv θ y.2.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
        ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) *
          θ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
      0 ≤ C ∧
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C := by
  classical
  obtain ⟨u,z,d,U,G,hsol,hw,hrep,hU,hG,he,hclip,hfi,hM,henergy⟩ :=
    exists_source_penalty_finite_horizon_energy_bound n hn p hp R hR b c T
      hbc (lt_trans hbc hcT) a ha ψ hψ hcψ hsψ hψbounds N
  let D := PParabolic.euclideanBall (n := n) R
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    dsimp [μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
    infer_instance
  let Kx : Set (PParabolic.Space n) := Prod.fst '' tsupport ψ
  let Kt : Set ℝ := Prod.snd '' tsupport ψ
  have hKx : IsCompact Kx := hcψ.isCompact.image continuous_fst
  have hKt : IsCompact Kt := hcψ.isCompact.image continuous_snd
  have hKxD : Kx ⊆ D := by
    rintro x ⟨y,hy,rfl⟩
    exact (hsψ hy).1
  have hKtI : Kt ⊆ Ioo b c := by
    rintro t ⟨y,hy,rfl⟩
    exact (hsψ hy).2
  obtain ⟨ξ,hξ,hcξ,hsξ,hξ01,hξ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKx (PParabolic.Analysis.isOpen_euclideanBall R) hKxD
  obtain ⟨θ,hθ,hcθ,hsθ,hθ01,hθ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKt isOpen_Ioo hKtI
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
  have hcutEq : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y) =ᵐ[μ]
      (fun y => f y * ξ y.1 * θ y.2.val) := by
    filter_upwards [hclip] with y hy
    dsimp only [f]
    by_cases hys : (y.1,y.2.val) ∈ tsupport ψ
    · have hx : y.1 ∈ Kx := ⟨(y.1,y.2.val),hys,rfl⟩
      have ht : y.2.val ∈ Kt := ⟨(y.1,y.2.val),hys,rfl⟩
      rw [hξ1.self_of_nhdsSet y.1 hx, hθ1.self_of_nhdsSet y.2.val ht]
      ring
    · have hψ0 : ψ (y.1,y.2.val) = 0 := image_eq_zero_of_notMem_tsupport hys
      rw [hψ0]
      have hmax : max (0 - U y) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr hy.1)
      rw [hmax]
      simp
  have hmassRewrite : (∫ y, f y ∂μ) =
      ∫ y, f y * ξ y.1 * θ y.2.val ∂μ := integral_congr_ae hcutEq
  let grad : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.FunctionSpaces.smoothSpatialGradient ξ
  obtain ⟨Kgrad,hKgrad⟩ :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hξ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcξ).norm
  have hKgrad0 : 0 ≤ Kgrad := by
    have h := hKgrad (Set.mem_range_self (0 : PParabolic.Space n))
    exact (norm_nonneg _).trans h
  have hgradBound : ∀ x : PParabolic.Space n, ‖grad x‖ ≤ Kgrad :=
    fun x => hKgrad (Set.mem_range_self x)
  let test : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y => θ y.2.val • grad y.1
  have htestmeas : AEStronglyMeasurable test μ := by
    dsimp only [test,μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,grad]
    exact (((hθ.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hξ.of_le (by norm_num))).comp
        continuous_fst)).aestronglyMeasurable)
  have htestbound : ∀ᵐ y ∂μ, ‖test y‖ ≤ Kgrad := by
    filter_upwards with y
    dsimp only [test]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |θ y.2.val| * ‖grad y.1‖ ≤ 1 * Kgrad :=
        mul_le_mul (abs_le.mpr (by constructor <;> linarith [(hθ01 y.2.val).1,
          (hθ01 y.2.val).2]))
          (hgradBound y.1) (norm_nonneg _) (by norm_num)
      _ = Kgrad := one_mul _
  have hfluxTerm :
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (test y) ∂μ) =
        ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (grad y.1) * θ y.2.val ∂μ := by
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [test,grad]
    simp only [real_inner_smul_right]
    ring
  let E : ℝ := ∫ y, ‖G y‖ ^ p.val ∂μ
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)
  have hEbound : E ≤ a * (∫ y, f y ∂μ) := by
    have hgradint : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ‖G y‖ ^ p.val) μ := by
      simpa only [PParabolic.Exponent.q_toReal] using
        hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    have hEeq : E = ∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      dsimp [E,μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
      exact integral_prod_symm _ hgradint
    rw [hEeq]
    have hu0 : 0 ≤ ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 :=
      div_nonneg (sq_nonneg _) (by norm_num)
    dsimp only [f,μ] at henergy ⊢
    linarith
  let B : ℝ := Kgrad * μ.real Set.univ ^ (1/p.val)
  have hB0 : 0 ≤ B := mul_nonneg hKgrad0
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  let F : ℝ := ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (grad y.1) * θ y.2.val ∂μ
  have hFbound : |F| ≤ B * E ^ ((p.val-1)/p.val) := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_flux_holder p hG
      htestmeas hKgrad0 htestbound
    rw [hfluxTerm] at hh
    change |F| ≤ _
    dsimp [F,E,B,μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] at hh ⊢
    calc
      _ ≤ Kgrad * (∫ y, ‖G y‖ ^ p.val
          ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ^ ((p.val-1)/p.val) *
          ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).real Set.univ ^ (1/p.val) := hh
      _ = _ := by ring
  have hsrcId := source_penalty_separable_test_identity hn p hp hR hbc
    (lt_trans hbc hcT) hcT a ha N ψ hψ hcψ hsψ hψbounds
    u z d U G hsol hw hrep hU hG hclip ξ hξ hcξ hsξ θ hθ hcθ hsθ
  obtain ⟨Kθ,hKθ⟩ :=
    (hθ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
      hcθ.deriv.norm
  have hKθ0 : 0 ≤ Kθ := (norm_nonneg _).trans (hKθ (Set.mem_range_self (0:ℝ)))
  have hderivBound : ∀ t : ℝ, ‖deriv θ t‖ ≤ Kθ :=
    fun t => hKθ (Set.mem_range_self t)
  have htempBound : |∫ y, U y * ξ y.1 * deriv θ y.2.val ∂μ| ≤
      a * (∫ y, |ξ y.1 * deriv θ y.2.val| ∂μ) := by
    have htempAE : ∀ᵐ y ∂μ,
        |U y * ξ y.1 * deriv θ y.2.val| ≤
          a * |ξ y.1 * deriv θ y.2.val| := by
      filter_upwards [hclip] with y hy
      rw [abs_mul, abs_mul]
      have hUy : |U y| ≤ a := by rw [abs_of_nonneg hy.1]; exact hy.2.1
      calc
        |U y| * |ξ y.1| * |deriv θ y.2.val| ≤
            a * |ξ y.1| * |deriv θ y.2.val| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hUy (abs_nonneg _)) (abs_nonneg _)
        _ = a * |ξ y.1 * deriv θ y.2.val| := by
          rw [abs_mul]
          ring
    let w : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
      a * |ξ y.1 * deriv θ y.2.val|
    have hwmeas : AEStronglyMeasurable w μ := by
      have hwcont : Continuous w := by
        dsimp only [w]
        exact continuous_const.mul
          ((((hξ.continuous.comp continuous_fst).mul
            ((hθ.continuous_deriv (by norm_num)).comp
              (continuous_subtype_val.comp continuous_snd)))).abs)
      exact hwcont.aestronglyMeasurable
    have hwbound : ∀ᵐ y ∂μ, ‖w y‖ ≤ a*Kθ := by
      filter_upwards with y
      dsimp only [w]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (abs_nonneg _))]
      calc
        a * |ξ y.1 * deriv θ y.2.val| ≤ a * (1*Kθ) := by
          apply mul_le_mul_of_nonneg_left _ ha
          rw [abs_mul, abs_of_nonneg ((hξ01 y.1).1)]
          have hd : |deriv θ y.2.val| ≤ Kθ := by
            simpa only [Real.norm_eq_abs] using hderivBound y.2.val
          calc
            ξ y.1 * |deriv θ y.2.val| ≤ 1 * |deriv θ y.2.val| :=
              mul_le_mul_of_nonneg_right (hξ01 y.1).2 (abs_nonneg _)
            _ ≤ 1*Kθ := mul_le_mul_of_nonneg_left hd zero_le_one
        _ = a*Kθ := by ring
    have hwint : Integrable w μ :=
      (MemLp.of_bound hwmeas (a*Kθ) hwbound :
        MemLp w 1 μ).integrable le_rfl
    calc
      _ ≤ ∫ y, |U y * ξ y.1 * deriv θ y.2.val| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, w y ∂μ := by
        apply integral_mono_ae
        · exact hsrcId.1.norm
        · exact hwint
        · exact htempAE
      _ = a * (∫ y, |ξ y.1 * deriv θ y.2.val| ∂μ) := by rw [integral_const_mul]
  have hsourceM : 0 ≤ ∫ y, f y ∂μ := by
    exact integral_nonneg_of_ae (hclip.mono fun y hy =>
      mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))
  have habsorbed := cutoff_flux_sublinear_absorption p a
    (∫ y, f y ∂μ) E B F ha hsourceM hE0 hB0 hEbound hFbound
  have hC0 : 0 ≤ a * (∫ y, |ξ y.1 * deriv θ y.2.val| ∂μ) :=
    mul_nonneg ha (integral_nonneg fun y => abs_nonneg _)
  let C := 2 * (a * (∫ y, |ξ y.1 * deriv θ y.2.val| ∂μ) +
      (((p.conjugate/2) ^ (-p.val/p.conjugate)) / p.val) *
        (B * a ^ ((p.val-1)/p.val)) ^ p.val)
  have hid : (∫ y, f y ∂μ) =
      -(∫ y, U y * ξ y.1 * deriv θ y.2.val ∂μ) + F := by
    calc
      _ = ∫ y, f y * ξ y.1 * θ y.2.val ∂μ := hmassRewrite
      _ = _ := by simpa only [F] using hsrcId.2.2
  have hmassBound : (∫ y, f y ∂μ) ≤ C := by
    have hsplit : (∫ y, f y ∂μ) ≤
        a * (∫ y, |ξ y.1 * deriv θ y.2.val| ∂μ) + |F| := by
      calc
        _ = |(∫ y, f y ∂μ)| := (abs_of_nonneg hsourceM).symm
        _ = |-(∫ y, U y * ξ y.1 * deriv θ y.2.val ∂μ) + F| := by rw [hid]
        _ ≤ |∫ y, U y * ξ y.1 * deriv θ y.2.val ∂μ| + |F| := by
          simpa only [abs_neg] using
            (abs_add_le (-(∫ y, U y * ξ y.1 * deriv θ y.2.val ∂μ)) F)
        _ ≤ _ := by linarith [htempBound]
    dsimp [C]
    linarith [habsorbed, hsplit]
  refine ⟨u,z,d,U,G,ξ,θ,C,hsol,hw,hrep,he,henergy,hξ,hcξ,hsξ,hξ01,hθ,hcθ,hsθ,hθ01,
    hsrcId.1,hsrcId.2.1,?_,?_,?_⟩
  · simpa only [f] using hsrcId.2.2
  · exact le_trans hsourceM hmassBound
  · simpa only [f,μ] using hmassBound


end Wiener.Evolution.Penalty
end
end


public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

private theorem ae_product_of_ae_sections {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} {f g : α × β → E}
    [SFinite μ] [SFinite ν]
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x,y) = g (x,y)) :
    f =ᵐ[μ.prod ν] g := by
  have hm : MeasurableSet {z | hf.mk f z = hg.mk g z} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have hfe : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hf.mk f (x,y) = f (x,y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hf.ae_eq_mk)] with y hy
    filter_upwards [hy] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hge : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hg.mk g (x,y) = g (x,y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hg.ae_eq_mk)] with y hy
    filter_upwards [hy] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hh : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hf.mk f (x,y) = hg.mk g (x,y) := by
    filter_upwards [h, hfe, hge] with y hy hfy hgy
    filter_upwards [hy,hfy,hgy] with x hx hfx hgx
    exact hfx.trans (hx.trans hgx.symm)
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hh)
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

private theorem areJointRepresentatives_restrictHorizon
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) (_hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T₂) (z : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G) :
    PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb (u.restrictHorizon hT)
      (fun t => z (PParabolic.Existence.Evolution.horizonTimeInclusion hT t))
      (fun y => U (y.1,PParabolic.Existence.Evolution.horizonTimeInclusion hT y.2))
      (fun y => G (y.1,PParabolic.Existence.Evolution.horizonTimeInclusion hT y.2)) := by
  have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap
    (Measure.QuasiMeasurePreserving.id (PParabolic.FunctionSpaces.spatialMeasure D))
    (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (b := b) hT)
  refine ⟨hrep.1.comp_quasiMeasurePreserving hprod,
    hrep.2.1.comp_quasiMeasurePreserving hprod, ?_⟩
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (b := b) hT) hrep.2.2]
    with t ht
  refine ⟨?_,ht.2⟩
  simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior_restrictHorizon] using ht.1

/-- On every shorter cylinder, the same-obstacle reaction-evolution profiles
agree after horizon restriction. Path uniqueness and injectivity of the actual
Dirichlet value map give this profile compatibility. -/
private theorem source_penalty_horizon_joint_profile_compatibility
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R b T₁ T₂ a : ℝ) (hR : 0 < R)
    (hT₁ : b < T₁) (hT : T₁ ≤ T₂)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ)
    (u₁ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T₁)
    (z₁ : PParabolic.FunctionSpaces.Evolution.Time b T₁ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (U₁ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₁ → ℝ) (G₁ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₁ → PParabolic.HilbertVec n)
    (hsol₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT₁ 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₁)
    (d₁ : PParabolic.FunctionSpaces.Evolution.Time b T₁ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (hw₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₁ z₁ d₁)
    (hrep₁ : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u₁ z₁ U₁ G₁)
    (u₂ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T₂)
    (z₂ : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (U₂ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ) (G₂ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.HilbertVec n)
    (hsol₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_of_lt_of_le hT₁ hT) 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₂)
    (d₂ : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (hw₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₂ z₂ d₂)
    (hrep₂ : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u₂ z₂ U₂ G₂) :
    u₁ = u₂.restrictHorizon hT ∧
      z₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁] (fun t => z₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) ∧
      U₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₁]
        (fun y => U₂ (y.1,PParabolic.Existence.Evolution.horizonTimeInclusion hT y.2)) ∧
      G₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₁]
        (fun y => G₂ (y.1,PParabolic.Existence.Evolution.horizonTimeInclusion hT y.2)) := by
  have hbounded := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R)
    (b := b) (T := T₂) N a ha ψ hψ hψbounds
  have hsol₁' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT₁ 0
      (fun x t s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) s) u₁ := by
    convert hsol₁ using 1
    ext x t s
    rfl
  have hpath : u₁ = u₂.restrictHorizon hT := by
    apply ContinuousMap.ext
    intro t
    exact PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
      n hn p hp (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T₁ T₂ hT₁ hT ((N : ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hbounded 0 u₁ u₂
      hsol₁' hsol₂ t
  have hrep₂' := areJointRepresentatives_restrictHorizon hT hp u₂ z₂ U₂ G₂ hrep₂
  have hz : z₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁]
      (fun t => z₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) := by
    have hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t) =
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) := by
      filter_upwards [hw₁.2.2.1, MeasureTheory.QuasiMeasurePreserving.ae
        (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (b := b) hT)
        hw₂.2.2.1] with t ht₁ ht₂
      calc
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t) = PParabolic.FunctionSpaces.Evolution.HPath.interior u₁ t := ht₁
        _ = PParabolic.FunctionSpaces.Evolution.HPath.interior (u₂.restrictHorizon hT) t := by rw [hpath]
        _ = PParabolic.FunctionSpaces.Evolution.HPath.interior u₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) := by
          rw [PParabolic.FunctionSpaces.Evolution.HPath.interior_restrictHorizon]
        _ = PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) := ht₂.symm
    filter_upwards [hv] with t ht
    exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective hp ht
  have hUsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁,
      (fun x => U₁ (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => U₂ (x,PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) := by
    filter_upwards [hrep₁.2.2,hrep₂'.2.2] with t ht₁ ht₂
    have hpathSection : (PParabolic.FunctionSpaces.Evolution.HPath.interior u₁ t : PParabolic.Space n → ℝ) =
        PParabolic.FunctionSpaces.Evolution.HPath.interior u₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) :=
      congrArg (fun u => (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) hpath
    exact ht₁.1.trans ((EventuallyEq.of_eq hpathSection).trans ht₂.1.symm)
  have hGsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁,
      (fun x => G₁ (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => G₂ (x,PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) := by
    filter_upwards [hz,hrep₁.2.2,hrep₂'.2.2] with t hzt ht₁ ht₂
    have hgrad : (z₁ t).gradientLp =
        (z₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)).gradientLp :=
      congrArg PParabolic.FunctionSpaces.DirichletSpace.gradientLp hzt
    exact ht₁.2.trans ((EventuallyEq.of_eq
      (congrArg (fun g : PParabolic.FunctionSpaces.GradientLp p (PParabolic.euclideanBall R) =>
        (g : PParabolic.Space n → PParabolic.HilbertVec n)) hgrad)).trans ht₂.2.symm)
  have hU := ae_product_of_ae_sections hrep₁.1 hrep₂'.1 hUsections
  have hG := ae_product_of_ae_sections hrep₁.2.1 hrep₂'.2.1 hGsections
  exact ⟨hpath,hz,hU,hG⟩

end Wiener.Evolution.Penalty
end
end



public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- A finite-horizon package containing an actual solution and its energy
identity for the original continuous-obstacle penalty equation. -/
structure _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (N : ℕ) (T : ℝ) (hbt : b < T) where
  u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T
  z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
  d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
  U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ
  G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n
  hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u
  hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d
  hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) u z U G
  hU : MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T)
  hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T)
  he : PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u U G
  hclip : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
    0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
      (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
  hfi : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
    (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T)
  hmass : 0 ≤ ∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
    ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T
  henergy : ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 +
    (∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
    a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T)

private theorem sourcePenaltyFiniteData_nonempty
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (N : ℕ) (T : ℝ) (hbt : b < T) :
    Nonempty (PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hbt) := by
  obtain ⟨u,z,d,U,G,hsol,hw,hrep,hU,hG,he,hclip,hfi,hmass,henergy⟩ :=
    exists_source_penalty_finite_horizon_energy_bound n hn p hp R hR b c T hbc hbt
      a ha ψ hψ hcψ hsψ hψbounds N
  exact ⟨⟨u,z,d,U,G,hsol,hw,hrep,hU,hG,he,hclip,hfi,hmass,henergy⟩⟩

private noncomputable def sourcePenaltyFiniteData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (N : ℕ) (T : ℝ) (hbt : b < T) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hbt :=
  Classical.choice (sourcePenaltyFiniteData_nonempty hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hbt)

private def sourcePenaltyCellHorizon (b : ℝ) (k : ℕ) : ℝ := b + (k : ℝ) + 2

private theorem sourcePenaltyCellHorizon_gt (b : ℝ) (k : ℕ) :
    b < sourcePenaltyCellHorizon b k := by
  dsimp [sourcePenaltyCellHorizon]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private def sourcePenaltyCellTime (b t : ℝ) (ht : b < t) :
    PParabolic.FunctionSpaces.Evolution.Time b (sourcePenaltyCellHorizon b (Nat.floor (t-b))) := by
  refine ⟨t,ht,?_⟩
  dsimp [sourcePenaltyCellHorizon]
  have hfloor := Nat.lt_floor_add_one (t-b)
  linarith

private theorem sourcePenaltyNatFloor_eq_of_cell {x : ℝ} {k : ℕ}
    (hlo : (k : ℝ) ≤ x) (hhi : x < (k : ℝ) + 1) : Nat.floor x = k := by
  apply Nat.le_antisymm
  · by_contra h
    have hk : k < Nat.floor x := Nat.lt_of_not_ge h
    have hcast : (k : ℝ) + 1 ≤ (Nat.floor x : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have hfloor : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (le_trans (Nat.cast_nonneg k) hlo)
    linarith
  · by_contra h
    have hk : Nat.floor x < k := Nat.lt_of_not_ge h
    have hcast : (Nat.floor x : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have hfloor := Nat.lt_floor_add_one x
    linarith

private def sourcePenaltyFiniteRawValue
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N : ℕ} {T : ℝ} {hT : b < T}
    (d : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  if hy : y.2 ∈ Ioo b T then d.U (y.1, ⟨y.2,hy.1,hy.2⟩) else 0

private def sourcePenaltyFiniteRawGradient
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N : ℕ} {T : ℝ} {hT : b < T}
    (d : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  if hy : y.2 ∈ Ioo b T then d.G (y.1, ⟨y.2,hy.1,hy.2⟩) else 0

private def sourcePenaltyFiniteRawProfile
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N : ℕ} {T : ℝ} {hT : b < T}
    (d : PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (t : ℝ) : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) :=
  if ht : b < t ∧ t < T then d.z ⟨t, Set.mem_Ioo.mpr ht⟩ else 0

noncomputable def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N : ℕ}
    (d : (T : ℝ) → (hT : b < T) → PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  if _ht : b < y.2 then
    Wiener.Evolution.Penalty.sourcePenaltyFiniteRawValue (d (Wiener.Evolution.Penalty.sourcePenaltyCellHorizon b (Nat.floor (y.2-b)))
      (Wiener.Evolution.Penalty.sourcePenaltyCellHorizon_gt b (Nat.floor (y.2-b)))) y
  else 0

noncomputable def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N : ℕ}
    (d : (T : ℝ) → (hT : b < T) → PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  if _ht : b < y.2 then
    Wiener.Evolution.Penalty.sourcePenaltyFiniteRawGradient (d (Wiener.Evolution.Penalty.sourcePenaltyCellHorizon b (Nat.floor (y.2-b)))
      (Wiener.Evolution.Penalty.sourcePenaltyCellHorizon_gt b (Nat.floor (y.2-b)))) y
  else 0

private def sourcePenaltyGlobalDirichletProfile
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N : ℕ}
    (d : (T : ℝ) → (hT : b < T) → PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (t : ℝ) : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) :=
  if ht : b < t then
    (d (sourcePenaltyCellHorizon b (Nat.floor (t-b)))
      (sourcePenaltyCellHorizon_gt b (Nat.floor (t-b)))).z (sourcePenaltyCellTime b t ht)
  else 0

private def sourcePenaltyTimeCell (b : ℝ) (k : ℕ) : Set ℝ :=
  Ico (b+(k:ℝ)) (b+(k:ℝ)+1) ∩ Ioi b

private def sourcePenaltyCell (n : ℕ) (R b : ℝ) (k : ℕ) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.euclideanBall R ×ˢ sourcePenaltyTimeCell b k

private theorem sourcePenalty_cells_cover (n : ℕ) (R b : ℝ) :
    (⋃ k : ℕ, sourcePenaltyCell n R b k) = PParabolic.euclideanBall R ×ˢ Ioi b := by
  ext y
  simp only [Set.mem_iUnion, sourcePenaltyCell, sourcePenaltyTimeCell,
    Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ico]
  constructor
  · rintro ⟨k,hx,⟨hlo,hhi⟩,ht⟩
    exact ⟨hx,ht⟩
  · rintro ⟨hx,ht⟩
    let k : ℕ := Nat.floor (y.2-b)
    have hlo := Nat.floor_le (sub_nonneg.mpr ht.le)
    have hhi := Nat.lt_floor_add_one (y.2-b)
    refine ⟨k,hx,⟨?_,?_⟩,ht⟩ <;> dsimp [k] at * <;> linarith

private theorem sourcePenalty_cell_subset_horizon {n : ℕ} {R b : ℝ} (k : ℕ) :
    sourcePenaltyCell n R b k ⊆
      PParabolic.euclideanBall R ×ˢ Ioo b (sourcePenaltyCellHorizon b k) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  change (b+(k:ℝ) ≤ t ∧ t < b+(k:ℝ)+1) ∧ b < t at ht
  refine ⟨hx,ht.2,?_⟩
  dsimp [sourcePenaltyCellHorizon]
  linarith only [ht.1.2]

private theorem sourcePenalty_global_value_eq_cell
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N k : ℕ}
    (d : (T : ℝ) → (hT : b < T) → PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ sourcePenaltyCell n R b k) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d y =
      sourcePenaltyFiniteRawValue (d (sourcePenaltyCellHorizon b k)
        (sourcePenaltyCellHorizon_gt b k)) y := by
  have hfloor : Nat.floor (y.2-b) = k := by
    apply sourcePenaltyNatFloor_eq_of_cell
    · simp only [sourcePenaltyCell, sourcePenaltyTimeCell, Set.mem_prod,
        Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at hy
      linarith only [hy.2.1.1]
    · simp only [sourcePenaltyCell, sourcePenaltyTimeCell, Set.mem_prod,
        Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at hy
      linarith only [hy.2.1.2]
  simp only [sourcePenaltyCell, sourcePenaltyTimeCell, Set.mem_prod,
    Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at hy
  have ht : b < y.2 := hy.2.2
  unfold PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue
  rw [dif_pos ht]
  cases hfloor
  rfl

private theorem sourcePenalty_global_gradient_eq_cell
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N k : ℕ}
    (d : (T : ℝ) → (hT : b < T) → PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ sourcePenaltyCell n R b k) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d y =
      sourcePenaltyFiniteRawGradient (d (sourcePenaltyCellHorizon b k)
        (sourcePenaltyCellHorizon_gt b k)) y := by
  have hfloor : Nat.floor (y.2-b) = k := by
    apply sourcePenaltyNatFloor_eq_of_cell
    · simp only [sourcePenaltyCell, sourcePenaltyTimeCell, Set.mem_prod,
        Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at hy
      linarith only [hy.2.1.1]
    · simp only [sourcePenaltyCell, sourcePenaltyTimeCell, Set.mem_prod,
        Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at hy
      linarith only [hy.2.1.2]
  simp only [sourcePenaltyCell, sourcePenaltyTimeCell, Set.mem_prod,
    Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at hy
  have ht : b < y.2 := hy.2.2
  unfold PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient
  rw [dif_pos ht]
  cases hfloor
  rfl

private theorem sourcePenalty_global_profile_eq_cell
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val}
    {R b c a : ℝ} {hR : 0 < R} {hbc : b < c} {ha : 0 ≤ a}
    {ψ : PParabolic.Space n × ℝ → ℝ} {hψ : Continuous ψ} {hcψ : HasCompactSupport ψ}
    {hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c}
    {hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a} {N k : ℕ}
    (d : (T : ℝ) → (hT : b < T) → PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    {t : ℝ} (ht : t ∈ sourcePenaltyTimeCell b k) :
    sourcePenaltyGlobalDirichletProfile d t =
      sourcePenaltyFiniteRawProfile
        (d (sourcePenaltyCellHorizon b k) (sourcePenaltyCellHorizon_gt b k)) t := by
  simp only [sourcePenaltyTimeCell, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at ht
  have ht0 : b < t := ht.2
  have hidx : Nat.floor (t-b) = k := by
    exact sourcePenaltyNatFloor_eq_of_cell (by linarith only [ht.1.1]) (by linarith only [ht.1.2])
  have htop : t < sourcePenaltyCellHorizon b k := by
    dsimp [sourcePenaltyCellHorizon]
    linarith only [ht.1.2]
  subst k
  unfold sourcePenaltyGlobalDirichletProfile
  rw [dif_pos ht0]
  have htime : sourcePenaltyCellTime b t ht0 =
      (⟨t, Set.mem_Ioo.mpr ⟨ht0, htop⟩⟩ :
        PParabolic.FunctionSpaces.Evolution.Time b (sourcePenaltyCellHorizon b (Nat.floor (t-b)))) := by
    apply Subtype.ext
    rfl
  unfold sourcePenaltyFiniteRawProfile
  rw [dif_pos ⟨ht0, htop⟩]
  exact congrArg (fun τ : PParabolic.FunctionSpaces.Evolution.Time b (sourcePenaltyCellHorizon b (Nat.floor (t-b))) =>
    (d (sourcePenaltyCellHorizon b (Nat.floor (t-b)))
      (sourcePenaltyCellHorizon_gt b (Nat.floor (t-b)))).z τ) htime

/-- The integer-horizon selector gives globally AEStronglyMeasurable value,
gradient, and Dirichlet profiles on the open half-cylinder. The selector uses
actual finite-horizon energy data, and the countable cells cover every point. -/
private theorem source_penalty_all_horizon_profiles_measurable
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    AEStronglyMeasurable
      (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue (fun (T : ℝ) (hT : b < T) =>
        sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT))
      (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
    AEStronglyMeasurable
      (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient (fun (T : ℝ) (hT : b < T) =>
        sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT))
      (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
    AEStronglyMeasurable
      (sourcePenaltyGlobalDirichletProfile (fun (T : ℝ) (hT : b < T) =>
        sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT))
      (volume.restrict (Ioi b)) := by
  classical
  let d : (T : ℝ) → (hT : b < T) → PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT :=
    fun T hT => sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT
  let U := PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d
  let G := PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d
  let z := sourcePenaltyGlobalDirichletProfile d
  let cells : ℕ → Set (PParabolic.Space n × ℝ) := sourcePenaltyCell n R b
  have hcover : (⋃ k, cells k) = PParabolic.euclideanBall R ×ˢ Ioi b := by
    simpa only [cells] using sourcePenalty_cells_cover n R b
  have hUc (k : ℕ) : AEStronglyMeasurable U (volume.restrict (cells k)) := by
    let T := sourcePenaltyCellHorizon b k
    let hT := sourcePenaltyCellHorizon_gt b k
    let q := d T hT
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
    let f := sourcePenaltyFiniteRawValue q
    let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hsub : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) 2
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa [f, sourcePenaltyFiniteRawValue] using q.hU
    have hraw : MemLp f 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hsub
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        volume.restrict (D ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      exact (Measure.prod_restrict D (Ioo b T)).trans
        (congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict (D ×ˢ Ioo b T))
          (Measure.volume_eq_prod (PParabolic.Space n) ℝ).symm)
    have hsubset : cells k ⊆ D ×ˢ Ioo b T := by
      simpa only [cells,T,hT] using sourcePenalty_cell_subset_horizon k
    have hμ : volume.restrict (cells k) ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [hmeasure]
      exact Measure.restrict_mono hsubset le_rfl
    have hf := hraw.aestronglyMeasurable.mono_measure hμ
    have heq : U =ᵐ[volume.restrict (cells k)] f := by
      have hcellMeas : MeasurableSet (cells k) := by
        simp only [cells, sourcePenaltyCell]
        exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod
          (measurableSet_Ico.inter measurableSet_Ioi)
      filter_upwards [ae_restrict_mem (μ := volume) hcellMeas] with y hy
      exact sourcePenalty_global_value_eq_cell d hy
    exact hf.congr heq.symm
  have hGc (k : ℕ) : AEStronglyMeasurable G (volume.restrict (cells k)) := by
    let T := sourcePenaltyCellHorizon b k
    let hT := sourcePenaltyCellHorizon_gt b k
    let q := d T hT
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
    let f := sourcePenaltyFiniteRawGradient q
    let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hsub : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa [f, sourcePenaltyFiniteRawGradient] using q.hG
    have hraw : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hsub
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        volume.restrict (D ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      exact (Measure.prod_restrict D (Ioo b T)).trans
        (congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict (D ×ˢ Ioo b T))
          (Measure.volume_eq_prod (PParabolic.Space n) ℝ).symm)
    have hsubset : cells k ⊆ D ×ˢ Ioo b T := by
      simpa only [cells,T,hT] using sourcePenalty_cell_subset_horizon k
    have hμ : volume.restrict (cells k) ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [hmeasure]
      exact Measure.restrict_mono hsubset le_rfl
    have hf := hraw.aestronglyMeasurable.mono_measure hμ
    have heq : G =ᵐ[volume.restrict (cells k)] f := by
      have hcellMeas : MeasurableSet (cells k) := by
        simp only [cells, sourcePenaltyCell]
        exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod
          (measurableSet_Ico.inter measurableSet_Ioi)
      filter_upwards [ae_restrict_mem (μ := volume) hcellMeas] with y hy
      exact sourcePenalty_global_gradient_eq_cell d hy
    exact hf.congr heq.symm
  have hZc (k : ℕ) : AEStronglyMeasurable z (volume.restrict (sourcePenaltyTimeCell b k)) := by
    let T := sourcePenaltyCellHorizon b k
    let hT := sourcePenaltyCellHorizon_gt b k
    let q := d T hT
    let f := sourcePenaltyFiniteRawProfile q
    have hsub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) = fun t => q.z t := by
        funext t
        change (if ht : b < (t : ℝ) ∧ (t : ℝ) < T then
          q.z ⟨(t : ℝ), Set.mem_Ioo.mpr ht⟩ else 0) = q.z t
        rw [dif_pos (show b < (t : ℝ) ∧ (t : ℝ) < T from t.property)]
      rw [heq]
      exact q.hw.1
    have hraw : MemLp f p.q (volume.restrict (Ioo b T)) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hsub
    have hsubset : sourcePenaltyTimeCell b k ⊆ Ioo b T := by
      intro t ht
      simp only [sourcePenaltyTimeCell, Set.mem_inter_iff, Set.mem_Ico,
        Set.mem_Ioi] at ht
      refine ⟨ht.2,?_⟩
      dsimp [T,sourcePenaltyCellHorizon]
      linarith only [ht.1.2]
    have hμ : volume.restrict (sourcePenaltyTimeCell b k) ≤ volume.restrict (Ioo b T) :=
      Measure.restrict_mono hsubset le_rfl
    have hf := hraw.aestronglyMeasurable.mono_measure hμ
    have heq : z =ᵐ[volume.restrict (sourcePenaltyTimeCell b k)] f := by
      have hcellMeas : MeasurableSet (sourcePenaltyTimeCell b k) :=
        measurableSet_Ico.inter measurableSet_Ioi
      have hmem : ∀ᵐ t : ℝ ∂(volume.restrict (sourcePenaltyTimeCell b k)),
          t ∈ sourcePenaltyTimeCell b k := ae_restrict_mem hcellMeas
      filter_upwards [hmem] with t ht
      exact sourcePenalty_global_profile_eq_cell d ht
    exact hf.congr heq.symm
  have hUm : AEStronglyMeasurable U (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) := by
    rw [← hcover]
    exact aestronglyMeasurable_iUnion_iff.mpr hUc
  have hGm : AEStronglyMeasurable G (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) := by
    rw [← hcover]
    exact aestronglyMeasurable_iUnion_iff.mpr hGc
  have hZcover : (⋃ k : ℕ, sourcePenaltyTimeCell b k) = Ioi b := by
    ext t
    simp only [Set.mem_iUnion, sourcePenaltyTimeCell, Set.mem_inter_iff,
      Set.mem_Ioi, Set.mem_Ico]
    constructor
    · rintro ⟨k,⟨hlo,hhi⟩,ht⟩
      exact ht
    · intro ht
      let k : ℕ := Nat.floor (t-b)
      have hlo := Nat.floor_le (sub_nonneg.mpr ht.le)
      have hhi := Nat.lt_floor_add_one (t-b)
      exact ⟨k,⟨by dsimp [k]; linarith,by dsimp [k]; linarith⟩,ht⟩
  have hZm : AEStronglyMeasurable z (volume.restrict (Ioi b)) := by
    rw [← hZcover]
    exact aestronglyMeasurable_iUnion_iff.mpr hZc
  exact ⟨hUm,hGm,hZm⟩

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

private theorem sourcePenalty_chosen_paths_compatible
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ)
    (d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (T₁ T₂ : ℝ) (hT₁ : b < T₁) (hT₂ : b < T₂)
    (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁) :
    (d T₁ hT₁).u t =
      (d T₂ hT₂).u ⟨t.val,t.property.1,le_trans t.property.2 hT⟩ := by
  obtain ⟨hpath,_,_,_⟩ := source_penalty_horizon_joint_profile_compatibility
    hn p hp R b T₁ T₂ a hR hT₁ hT ha ψ hψ hψbounds N
    (d T₁ hT₁).u (d T₁ hT₁).z (d T₁ hT₁).U (d T₁ hT₁).G
    (d T₁ hT₁).hsol (d T₁ hT₁).d (d T₁ hT₁).hw (d T₁ hT₁).hrep
    (d T₂ hT₂).u (d T₂ hT₂).z (d T₂ hT₂).U (d T₂ hT₂).G
    (d T₂ hT₂).hsol (d T₂ hT₂).d (d T₂ hT₂).hw (d T₂ hT₂).hrep
  exact congrArg (fun v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T₁ => v t) hpath

/-- Original continuous-obstacle solutions assemble into one continuous
H-valued path on the closed half-line. -/
private theorem exists_source_penalty_original_data_global_hpath
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ u : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
      Continuous U ∧
      (∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        U ⟨t.val,t.property.1⟩ = u T hT t) ∧
      (∀ T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u T hT)) := by
  let d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT :=
    fun T hT => sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT
  let u : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T :=
    fun T hT => (d T hT).u
  obtain ⟨U,hU,hvalue⟩ := compatible_horizon_path_gluing
    (PParabolic.euclideanBall R) b u (sourcePenalty_chosen_paths_compatible hn p hp R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds N d)
  refine ⟨u,U,hU,hvalue,?_⟩
  intro T hT
  exact (d T hT).hsol

/-- The countable-horizon Dirichlet profile is the almost-everywhere
Dirichlet representative of the glued original-data H path. -/
private theorem exists_source_penalty_original_data_global_dirichlet_profile
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
    ∃ z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R),
      Continuous U ∧
      AEStronglyMeasurable z (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ∃ ht : b < t,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = U ⟨t,le_of_lt ht⟩ := by
  classical
  let d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT :=
    fun T hT => sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT
  let u : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T :=
    fun T hT => (d T hT).u
  obtain ⟨U,hU,hUval⟩ := compatible_horizon_path_gluing
    (PParabolic.euclideanBall R) b u (sourcePenalty_chosen_paths_compatible hn p hp R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds N d)
  let z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) := sourcePenaltyGlobalDirichletProfile d
  have hZcell (k : ℕ) :
      AEStronglyMeasurable z (volume.restrict (sourcePenaltyTimeCell b k)) := by
    let T := sourcePenaltyCellHorizon b k
    let hT := sourcePenaltyCellHorizon_gt b k
    let q := d T hT
    let f := sourcePenaltyFiniteRawProfile q
    have hsub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) = fun t => q.z t := by
        funext t
        change (if ht : b < (t : ℝ) ∧ (t : ℝ) < T then
          q.z ⟨(t : ℝ), Set.mem_Ioo.mpr ht⟩ else 0) = q.z t
        rw [dif_pos (show b < (t : ℝ) ∧ (t : ℝ) < T from t.property)]
      rw [heq]
      exact q.hw.1
    have hraw : MemLp f p.q (volume.restrict (Ioo b T)) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hsub
    have hsubset : sourcePenaltyTimeCell b k ⊆ Ioo b T := by
      intro t ht
      simp only [sourcePenaltyTimeCell, Set.mem_inter_iff, Set.mem_Ico,
        Set.mem_Ioi] at ht
      refine ⟨ht.2,?_⟩
      dsimp [T,sourcePenaltyCellHorizon]
      linarith only [ht.1.2]
    have hμ : volume.restrict (sourcePenaltyTimeCell b k) ≤
        volume.restrict (Ioo b T) := Measure.restrict_mono hsubset le_rfl
    have hf := hraw.aestronglyMeasurable.mono_measure hμ
    have heq : z =ᵐ[volume.restrict (sourcePenaltyTimeCell b k)] f := by
      have hcellMeas : MeasurableSet (sourcePenaltyTimeCell b k) :=
        measurableSet_Ico.inter measurableSet_Ioi
      filter_upwards [ae_restrict_mem (μ := volume) hcellMeas] with t ht
      exact sourcePenalty_global_profile_eq_cell d ht
    exact hf.congr heq.symm
  have hcover : (⋃ k : ℕ, sourcePenaltyTimeCell b k) = Ioi b := by
    ext t
    simp only [Set.mem_iUnion, sourcePenaltyTimeCell, Set.mem_inter_iff,
      Set.mem_Ioi, Set.mem_Ico]
    constructor
    · rintro ⟨k,⟨hlo,hhi⟩,ht⟩
      exact ht
    · intro ht
      let k : ℕ := Nat.floor (t-b)
      have hlo := Nat.floor_le (sub_nonneg.mpr ht.le)
      have hhi := Nat.lt_floor_add_one (t-b)
      exact ⟨k,⟨by dsimp [k]; linarith,by dsimp [k]; linarith⟩,ht⟩
  have hZm : AEStronglyMeasurable z (volume.restrict (Ioi b)) := by
    rw [← hcover]
    exact aestronglyMeasurable_iUnion_iff.mpr hZcell
  have hcell (k : ℕ) :
      ∀ᵐ t ∂volume.restrict (sourcePenaltyTimeCell b k),
        ∀ ht : b < t,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = U ⟨t,le_of_lt ht⟩ := by
    let T := sourcePenaltyCellHorizon b k
    let hT := sourcePenaltyCellHorizon_gt b k
    let q := d T hT
    let P : ℝ → Prop := fun t => ∀ ht : t ∈ Ioo b T,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (q.z ⟨t,ht.1,ht.2⟩) =
          PParabolic.FunctionSpaces.Evolution.HPath.interior q.u ⟨t,ht.1,ht.2⟩
    have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
      filter_upwards [q.hw.2.2.1] with t hq
      intro ht
      have heq : (⟨t.val,ht.1,ht.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = t := Subtype.ext rfl
      simpa only [heq] using hq
    have hfinite : ∀ᵐ t ∂volume.restrict (Ioo b T), P t :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp htime
    have hsubset : sourcePenaltyTimeCell b k ⊆ Ioo b T := by
      intro t ht
      simp only [sourcePenaltyTimeCell, Set.mem_inter_iff, Set.mem_Ico,
        Set.mem_Ioi] at ht
      refine ⟨ht.2,?_⟩
      dsimp [T,sourcePenaltyCellHorizon]
      linarith only [ht.1.2]
    have hμ : volume.restrict (sourcePenaltyTimeCell b k) ≤
        volume.restrict (Ioo b T) := Measure.restrict_mono hsubset le_rfl
    have hfiniteGlobal : ∀ᵐ t ∂volume, t ∈ Ioo b T → P t :=
      (ae_restrict_iff' measurableSet_Ioo).mp hfinite
    have hfiniteCell : ∀ᵐ t ∂volume.restrict (sourcePenaltyTimeCell b k), P t := by
      apply (ae_restrict_iff' (measurableSet_Ico.inter measurableSet_Ioi)).2
      filter_upwards [hfiniteGlobal] with t hq ht
      exact hq (hsubset ht)
    filter_upwards [hfiniteCell,
      ae_restrict_mem (μ := volume) (measurableSet_Ico.inter measurableSet_Ioi)]
      with t hq htc
    have htime : t ∈ Ioo b T := hsubset htc
    have hzcell : z t = q.z ⟨t,htime.1,htime.2⟩ := by
      calc
        z t = sourcePenaltyFiniteRawProfile q t :=
          sourcePenalty_global_profile_eq_cell d htc
        _ = q.z ⟨t,htime.1,htime.2⟩ := by
          unfold sourcePenaltyFiniteRawProfile
          rw [dif_pos ⟨htime.1,htime.2⟩]
    have hpath := hUval T hT
      ⟨t,htime.1.le,htime.2.le⟩
    intro ht
    calc
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) =
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (q.z ⟨t,htime.1,htime.2⟩) :=
        congrArg (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp) hzcell
      _ = PParabolic.FunctionSpaces.Evolution.HPath.interior q.u ⟨t,htime.1,htime.2⟩ := hq htime
      _ = U ⟨t,le_of_lt ht⟩ := by
        have hpath' : U ⟨t,le_of_lt ht⟩ =
            q.u ⟨t,htime.1.le,htime.2.le⟩ := hpath
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hpath'.symm
  have hglobal : ∀ᵐ t ∂volume.restrict (Ioi b),
      ∃ ht : b < t,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = U ⟨t,le_of_lt ht⟩ := by
    have hall : ∀ᵐ t ∂volume, ∀ k : ℕ,
        t ∈ sourcePenaltyTimeCell b k → ∀ ht : b < t,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = U ⟨t,le_of_lt ht⟩ := by
      apply ae_all_iff.mpr
      intro k
      exact (ae_restrict_iff' (measurableSet_Ico.inter measurableSet_Ioi)).mp
        (hcell k)
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [hall] with t hallt ht
    obtain ⟨k,hkt⟩ := Set.mem_iUnion.mp (by rw [hcover]; exact ht)
    exact ⟨ht, hallt k hkt ht⟩
  exact ⟨U,z,hU,hZm,hglobal⟩

end Wiener.Evolution.Penalty
end
end




public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- A fixed cutoff pair gives the same source-mass constant for every penalty
index on one fixed finite cylinder. -/
private theorem source_penalty_fixed_cutoff_mass_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c T : ℝ) (hbc : b < c) (hcT : c < T)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ PParabolic.euclideanBall R)
    (hξ01 : ∀ x, ξ x ∈ Icc 0 1)
    (hξone : ∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport ψ), ξ x = 1)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo b c)
    (hθ01 : ∀ t, θ t ∈ Icc 0 1)
    (hθone : ∀ᶠ t in 𝓝ˢ (Prod.snd '' tsupport ψ), θ t = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R),
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R),
      ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
          0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
            (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
          (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
        ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 +
          (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
        (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
          -(∫ y, U y * ξ y.1 * deriv θ y.2.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
          ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
        (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C := by
  let D := PParabolic.euclideanBall (n := n) R
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
    infer_instance
  obtain ⟨Kgrad,hKgrad⟩ :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hξ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcξ).norm
  have hKgrad0 : 0 ≤ Kgrad :=
    (norm_nonneg _).trans (hKgrad (Set.mem_range_self (0 : PParabolic.Space n)))
  have hgradBound : ∀ x : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ξ x‖ ≤ Kgrad :=
    fun x => hKgrad (Set.mem_range_self x)
  obtain ⟨Ktheta,hKtheta⟩ :=
    (hθ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
      hcθ.deriv.norm
  have hKtheta0 : 0 ≤ Ktheta :=
    (norm_nonneg _).trans (hKtheta (Set.mem_range_self (0 : ℝ)))
  have hderivBound : ∀ t : ℝ, ‖deriv θ t‖ ≤ Ktheta :=
    fun t => hKtheta (Set.mem_range_self t)
  let V : ℝ := μ.real Set.univ
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  let α : ℝ := (p.val - 1) / p.val
  let B : ℝ := Kgrad * V ^ (1 / p.val)
  let C : ℝ := 2 * (a * Ktheta * V +
      (((p.conjugate / 2) ^ (-p.val / p.conjugate)) / p.val) *
        (B * a ^ α) ^ p.val)
  have hC0 : 0 ≤ C := by
    dsimp [C, B, V, α]
    have hα : 0 ≤ (p.val - 1) / p.val :=
      div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
    have hVpow : 0 ≤ (μ.real Set.univ) ^ (1 / p.val) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hB : 0 ≤ Kgrad * (μ.real Set.univ) ^ (1 / p.val) :=
      mul_nonneg hKgrad0 hVpow
    have haα : 0 ≤ a ^ ((p.val - 1) / p.val) := Real.rpow_nonneg ha _
    have hprod : 0 ≤ (Kgrad * (μ.real Set.univ) ^ (1 / p.val)) *
        a ^ ((p.val - 1) / p.val) := mul_nonneg hB haα
    have hconj : 0 < p.conjugate := by
      change 0 < p.val / (p.val - 1)
      exact div_pos p.pos (sub_pos.mpr p.one_lt)
    have hcoef : 0 ≤ ((p.conjugate / 2) ^ (-p.val / p.conjugate)) / p.val :=
      div_nonneg (Real.rpow_nonneg (div_nonneg hconj.le (by norm_num)) _) p.pos.le
    have hpow : 0 ≤ ((Kgrad * (μ.real Set.univ) ^ (1 / p.val)) *
        a ^ ((p.val - 1) / p.val)) ^ p.val := Real.rpow_nonneg hprod _
    have hV' : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (mul_nonneg ha hKtheta0) hV') (mul_nonneg hcoef hpow))
  refine ⟨C,hC0,?_⟩
  intro N
  obtain ⟨u,z,d,U,G,hsol,hw,hrep,hU,hG,he,hclip,hfi,hmass,henergy⟩ :=
    exists_source_penalty_finite_horizon_energy_bound n hn p hp R hR b c T hbc (lt_trans hbc hcT)
      a ha ψ hψ hcψ hsψ hψbounds N
  let qU := U
  let qG := G
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    (N : ℝ) * max (ψ (y.1,y.2.val) - qU y) 0
  have hsourceId := source_penalty_separable_test_identity hn p hp hR hbc
    (lt_trans hbc hcT) hcT
    a ha N ψ hψ hcψ hsψ hψbounds u z d qU qG hsol hw hrep hU hG
    hclip ξ hξ hcξ hsξ θ hθ hcθ hsθ
  have hmassNonneg : 0 ≤ ∫ y, f y ∂μ :=
    integral_nonneg fun y => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hcutEq : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y) =ᵐ[μ]
      (fun y => f y * ξ y.1 * θ y.2.val) := by
    filter_upwards [hclip] with y hy
    dsimp only [f]
    by_cases hys : (y.1,y.2.val) ∈ tsupport ψ
    · have hx : y.1 ∈ Prod.fst '' tsupport ψ := ⟨(y.1,y.2.val),hys,rfl⟩
      have ht : y.2.val ∈ Prod.snd '' tsupport ψ := ⟨(y.1,y.2.val),hys,rfl⟩
      rw [hξone.self_of_nhdsSet y.1 hx, hθone.self_of_nhdsSet y.2.val ht]
      ring
    · have hψ0 : ψ (y.1,y.2.val) = 0 := image_eq_zero_of_notMem_tsupport hys
      rw [hψ0, max_eq_right (sub_nonpos.mpr hy.1)]
      simp
  have hmassRewrite : (∫ y, f y ∂μ) =
      ∫ y, f y * ξ y.1 * θ y.2.val ∂μ := integral_congr_ae hcutEq
  let grad : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.FunctionSpaces.smoothSpatialGradient ξ
  let test : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y => θ y.2.val • grad y.1
  have htestMeas : AEStronglyMeasurable test μ := by
    dsimp only [test, μ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, grad]
    exact (((hθ.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hξ.of_le (by norm_num))).comp
        continuous_fst)).aestronglyMeasurable)
  have htestBound : ∀ᵐ y ∂μ, ‖test y‖ ≤ Kgrad := by
    filter_upwards with y
    dsimp only [test, grad]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |θ y.2.val| * ‖PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1‖ ≤ 1 * Kgrad :=
        mul_le_mul (abs_le.mpr ⟨by linarith [(hθ01 y.2.val).1],
          by linarith [(hθ01 y.2.val).2]⟩) (hgradBound y.1) (norm_nonneg _) (by norm_num)
      _ = Kgrad := one_mul _
  have hfluxTerm :
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (qG y)) (test y) ∂μ) =
        ∫ y, inner ℝ (PParabolic.Equation.pFlux p (qG y)) (grad y.1) * θ y.2.val ∂μ := by
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [test, grad]
    simp only [real_inner_smul_right]
    ring
  let E : ℝ := ∫ y, ‖qG y‖ ^ p.val ∂μ
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hEeq : E = ∫ τ, ∫ x, ‖qG (x,τ)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hgradInt : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ‖qG y‖ ^ p.val) μ := by
      simpa only [PParabolic.Exponent.q_toReal] using
        hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    dsimp [E, μ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
    exact integral_prod_symm _ hgradInt
  have hEbound : E ≤ a * (∫ y, f y ∂μ) := by
    rw [hEeq]
    have hu0 : 0 ≤ ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 :=
      div_nonneg (sq_nonneg _) (by norm_num)
    dsimp only [f, μ] at henergy ⊢
    linarith
  let F : ℝ := ∫ y, inner ℝ (PParabolic.Equation.pFlux p (qG y)) (grad y.1) * θ y.2.val ∂μ
  have hFbound : |F| ≤ B * E ^ α := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_flux_holder p hG htestMeas
      hKgrad0 htestBound
    rw [hfluxTerm] at hh
    dsimp [F, E, B, V, μ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] at hh ⊢
    calc
      _ ≤ Kgrad * (∫ y, ‖qG y‖ ^ p.val
          ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ^ α *
          ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).real Set.univ ^ (1 / p.val) := hh
      _ = _ := by ring
  have htempBound :
      |∫ y, qU y * ξ y.1 * deriv θ y.2.val ∂μ| ≤ a * Ktheta * V := by
    have htempAE : ∀ᵐ y ∂μ,
        |qU y * ξ y.1 * deriv θ y.2.val| ≤ a * Ktheta := by
      filter_upwards [hclip] with y hy
      rw [abs_mul, abs_mul]
      have hUy : |qU y| ≤ a := by rw [abs_of_nonneg hy.1]; exact hy.2.1
      have hxiabs : |ξ y.1| ≤ 1 := by
        exact abs_le.mpr ⟨by linarith [(hξ01 y.1).1], by linarith [(hξ01 y.1).2]⟩
      have hderivAbs : |deriv θ y.2.val| ≤ Ktheta := by
        simpa only [Real.norm_eq_abs] using hderivBound y.2.val
      calc
        (|qU y| * |ξ y.1|) * |deriv θ y.2.val| ≤ (a * 1) * |deriv θ y.2.val| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hUy hxiabs (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ ≤ (a * 1) * Ktheta := mul_le_mul_of_nonneg_left hderivAbs (by positivity)
        _ = a * Ktheta := by ring
    have htempInt := hsourceId.1
    have hconst : Integrable (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => a*Ktheta) μ :=
      (integrable_const (a*Ktheta) : Integrable (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => a*Ktheta) μ)
    calc
      _ ≤ ∫ y, |qU y * ξ y.1 * deriv θ y.2.val| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, a*Ktheta ∂μ := integral_mono_ae htempInt.abs hconst htempAE
      _ = a*Ktheta*V := by simp [V, Measure.real, mul_comm]
  have hsourceMassId : ∫ y, f y ∂μ =
      -(∫ y, qU y * ξ y.1 * deriv θ y.2.val ∂μ) + F := by
    calc
      _ = ∫ y, f y * ξ y.1 * θ y.2.val ∂μ := hmassRewrite
      _ = _ := by simpa only [F, grad, μ] using hsourceId.2.2
  have habsorbed := cutoff_flux_sublinear_absorption p a
    (∫ y, f y ∂μ) E B F ha hmassNonneg hE0 (mul_nonneg hKgrad0 (Real.rpow_nonneg hV0 _))
    hEbound hFbound
  have hsplit : ∫ y, f y ∂μ ≤ a*Ktheta*V + |F| := by
    calc
      ∫ y, f y ∂μ = |∫ y, f y ∂μ| := (abs_of_nonneg hmassNonneg).symm
      _ = |-(∫ y, qU y * ξ y.1 * deriv θ y.2.val ∂μ) + F| := by rw [hsourceMassId]
      _ ≤ |-(∫ y, qU y * ξ y.1 * deriv θ y.2.val ∂μ)| + |F| := abs_add_le _ _
      _ ≤ a*Ktheta*V + |F| := by simpa only [abs_neg] using add_le_add htempBound le_rfl
  have hmassBound : ∫ y, f y ∂μ ≤ C := by
    dsimp [C]
    linarith [habsorbed, hsplit]
  refine ⟨u,z,d,U,G,hsol,hw,hrep,hclip,hfi,henergy,?_,?_⟩
  · simpa only [f, qU, μ, F, grad] using hsourceMassId
  · simpa only [f, qU, μ] using hmassBound

/-- The obstacle support fixes the cutoff pair once; the resulting finite-cylinder
source mass bound is uniform over every penalty index. -/
private theorem exists_source_penalty_uniform_index_mass_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c T : ℝ) (hbc : b < c) (hcT : c < T)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ (ξ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧
      tsupport ξ ⊆ PParabolic.euclideanBall R ∧ (∀ x, ξ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport ψ), ξ x = 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo b c ∧
      (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Prod.snd '' tsupport ψ), θ t = 1) ∧ 0 ≤ C ∧
      ∀ N : ℕ,
      ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R),
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R),
      ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
          0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
            (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
          (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
        ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 +
          (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
        (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
          -(∫ y, U y * ξ y.1 * deriv θ y.2.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
          ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
        (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C := by
  classical
  let Kx := Prod.fst '' tsupport ψ
  let Kt := Prod.snd '' tsupport ψ
  have hKx : IsCompact Kx := hcψ.isCompact.image continuous_fst
  have hKt : IsCompact Kt := hcψ.isCompact.image continuous_snd
  have hKxD : Kx ⊆ PParabolic.euclideanBall R := by
    rintro x ⟨y,hy,rfl⟩
    exact (hsψ hy).1
  have hKtI : Kt ⊆ Ioo b c := by
    rintro t ⟨y,hy,rfl⟩
    exact (hsψ hy).2
  obtain ⟨ξ,hξ,hcξ,hsξ,hξ01,hξone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKx (PParabolic.Analysis.isOpen_euclideanBall R) hKxD
  obtain ⟨θ,hθ,hcθ,hsθ,hθ01,hθone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKt isOpen_Ioo hKtI
  obtain ⟨C,hC,hmass⟩ := source_penalty_fixed_cutoff_mass_bound hn p hp R hR b c T
    hbc hcT a ha ψ hψ hcψ hsψ hψbounds ξ hξ hcξ hsξ hξ01 hξone
    θ hθ hcθ hsθ hθ01 hθone
  exact ⟨ξ,θ,C,hξ,hcξ,hsξ,hξ01,hξone,hθ,hcθ,hsθ,hθ01,hθone,hC,hmass⟩

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- The original source mass is invariant under horizon restriction once the
short horizon lies beyond the compact obstacle support. -/
private theorem source_penalty_source_mass_horizon_invariant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R b c T₁ T₂ a : ℝ) (hR : 0 < R) (hbc : b < c)
    (hcT₁ : c < T₁) (hT : T₁ ≤ T₂)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ)
    (u₁ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T₁)
    (z₁ : PParabolic.FunctionSpaces.Evolution.Time b T₁ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (d₁ : PParabolic.FunctionSpaces.Evolution.Time b T₁ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (U₁ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₁ → ℝ) (G₁ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₁ → PParabolic.HilbertVec n)
    (hsol₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT₁) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₁)
    (hw₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₁ z₁ d₁)
    (hrep₁ : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u₁ z₁ U₁ G₁)
    (hfi₁ : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₁ =>
      (N : ℝ) * max (ψ (y.1,y.2.val) - U₁ y) 0)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₁))
    (u₂ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T₂)
    (z₂ : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (d₂ : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (U₂ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ) (G₂ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.HilbertVec n)
    (hsol₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_of_lt_of_le (lt_trans hbc hcT₁) hT)
      0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₂)
    (hw₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₂ z₂ d₂)
    (hrep₂ : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u₂ z₂ U₂ G₂)
    (hclip₂ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₂, 0 ≤ U₂ y)
    (hfi₂ : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ =>
      (N : ℝ) * max (ψ (y.1,y.2.val) - U₂ y) 0)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₂)) :
    (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U₁ y) 0
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₁) =
    (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U₂ y) 0
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₂) := by
  let D := PParabolic.euclideanBall (n := n) R
  let f₁ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₁ → ℝ := fun y =>
    (N : ℝ) * max (ψ (y.1,y.2.val) - U₁ y) 0
  let f₂ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ := fun y =>
    (N : ℝ) * max (ψ (y.1,y.2.val) - U₂ y) 0
  let m₁ : PParabolic.FunctionSpaces.Evolution.Time b T₁ → ℝ := fun t => ∫ x, f₁ (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let m₂ : PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ := fun t => ∫ x, f₂ (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hcompat := source_penalty_horizon_joint_profile_compatibility hn p hp R b T₁ T₂ a
    hR (lt_trans hbc hcT₁) hT ha ψ hψ hψbounds N
    u₁ z₁ U₁ G₁ hsol₁ d₁ hw₁ hrep₁ u₂ z₂ U₂ G₂ hsol₂ d₂ hw₂ hrep₂
  have hUeq := hcompat.2.2.1
  have hUsec := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁)
      (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hUeq)
  have hfsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f₁ (x,t) = f₂ (x,PParabolic.Existence.Evolution.horizonTimeInclusion hT t) := by
    filter_upwards [hUsec] with t ht
    filter_upwards [ht] with x hx
    have hx' : U₁ (x,t) = U₂ (x,PParabolic.Existence.Evolution.horizonTimeInclusion hT t) := by
      simpa only [Prod.swap_prod_mk] using hx
    have htimeval : (PParabolic.Existence.Evolution.horizonTimeInclusion hT t).val = t.val := rfl
    dsimp [f₁,f₂]
    rw [hx']
    rw [htimeval]
  have hmEq : m₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁]
      fun t => m₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) := by
    filter_upwards [hfsec] with t ht
    dsimp [m₁,m₂]
    exact integral_congr_ae ht
  have hfi₁' : Integrable f₁ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁)) := by
    simpa only [f₁,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using hfi₁
  have hfi₂' : Integrable f₂ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂)) := by
    simpa only [f₂,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using hfi₂
  have hm₁int : Integrable m₁ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁) := by
    dsimp [m₁]
    exact hfi₁'.integral_prod_right
  have hm₂int : Integrable m₂ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂) := by
    dsimp [m₂]
    exact hfi₂'.integral_prod_right
  have hclip₂sec := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂)
      (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hclip₂)
  have hm₂zero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂,
      ¬ t.val < T₁ → m₂ t = 0 := by
    filter_upwards [hclip₂sec] with t ht htail
    have hψzero (x : PParabolic.Space n) : ψ (x,t.val) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hy
      have htime := (hsψ hy).2
      have htT : T₁ ≤ t.val := le_of_not_gt htail
      have htime' : b < t.val ∧ t.val < c := by simpa only [Set.mem_Ioo] using htime
      linarith [htime'.2, hcT₁, htT]
    have hsourcezero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f₂ (x,t) = 0 := by
      filter_upwards [ht] with x hx
      have hx' : 0 ≤ U₂ (x,t) := by simpa only [Prod.swap_prod_mk] using hx
      dsimp [f₂]
      rw [hψzero x]
      rw [max_eq_right (sub_nonpos.mpr hx')]
      simp
    dsimp [m₂]
    exact integral_eq_zero_of_ae hsourcezero
  let m₂cut : PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ := fun t => if t.val < T₁ then m₂ t else 0
  have hm₂eq : m₂ =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂] m₂cut := by
    filter_upwards [hm₂zero] with t ht
    by_cases htime : t.val < T₁
    · simp [m₂cut,htime]
    · simp [m₂cut,htime,ht htime]
  have hm₂cutint : Integrable m₂cut (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂) := hm₂int.congr hm₂eq
  have hm₂cutzero : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T₂, ¬ t.val < T₁ → m₂cut t = 0 := by
    intro t ht
    simp [m₂cut,ht]
  have hmap := PParabolic.Existence.Internal.Evolution.integral_horizonTimeInclusion hT hm₂cutint hm₂cutzero
  have hmass₁ :
      (∫ y, f₁ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T₁) = ∫ t, m₁ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁ := by
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using integral_prod_symm _ hfi₁'
  have hmass₂ :
      (∫ y, f₂ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T₂) = ∫ t, m₂ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂ := by
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using integral_prod_symm _ hfi₂'
  calc
    (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U₁ y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T₁) = ∫ t, m₁ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁ := by
      simpa only [f₁] using hmass₁
    _ = ∫ t, m₂ (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁ := integral_congr_ae hmEq
    _ = ∫ t, m₂cut (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁ := by
      apply integral_congr_ae
      filter_upwards with t
      have hval : (PParabolic.Existence.Evolution.horizonTimeInclusion hT t).val = t.val := rfl
      simp [m₂cut, hval, t.property.2]
    _ = ∫ t, m₂cut t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂ := hmap
    _ = ∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U₂ y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T₂ := by
      calc
        _ = ∫ t, m₂ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂ := (integral_congr_ae hm₂eq).symm
        _ = _ := hmass₂.symm

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- For every horizon beyond the obstacle, the same original-data penalty
solution has the cutoff identity and one source-mass bound independent of both
horizon and penalty index. -/
private theorem exists_source_penalty_all_horizons_uniform_mass_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ (ξ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧
      tsupport ξ ⊆ PParabolic.euclideanBall R ∧ (∀ x, ξ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport ψ), ξ x = 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo b c ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Prod.snd '' tsupport ψ), θ t = 1) ∧ 0 ≤ C ∧
      ∀ N : ℕ, ∀ (T : ℝ) (hcT : c < T),
        ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
        ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
            0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
              (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 +
            (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
            a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U y * ξ y.1 * deriv θ y.2.val)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
            -(∫ y, U y * ξ y.1 * deriv θ y.2.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
            ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
          (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C := by
  let T₀ := c + 1
  have hcT₀ : c < T₀ := by dsimp [T₀]; linarith
  obtain ⟨ξ,θ,C,hξ,hcξ,hsξ,hξ01,hξone,hθ,hcθ,hsθ,hθ01,hθone,hC,hmass⟩ :=
    exists_source_penalty_uniform_index_mass_bound n hn p hp R hR b c T₀ hbc hcT₀
      a ha ψ hψ hcψ hsψ hψbounds
  refine ⟨ξ,θ,C,hξ,hcξ,hsξ,hξ01,hξone,hθ,hcθ,hsθ,hθ01,hθone,hC,?_⟩
  intro N T hcT
  obtain ⟨u₀,z₀,d₀,U₀,G₀,hsol₀,hw₀,hrep₀,hclip₀,hfi₀,_henergy₀,
    _hcut₀,hmass₀⟩ := hmass N
  obtain ⟨u,z,d,U,G,hsol,hw,hrep,hU,hG,he,hclip,hfi,hmassT,henergy⟩ :=
    exists_source_penalty_finite_horizon_energy_bound n hn p hp R hR b c T hbc
      (lt_trans hbc hcT) a ha ψ hψ hcψ hsψ hψbounds N
  have hmassEq :
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U₀ y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₀) := by
    by_cases hT₀T : T₀ ≤ T
    · exact (source_penalty_source_mass_horizon_invariant hn p hp R b c T₀ T a hR hbc
        hcT₀ hT₀T ha ψ hψ hsψ hψbounds N
        u₀ z₀ d₀ U₀ G₀ hsol₀ hw₀ hrep₀ hfi₀
        u z d U G hsol hw hrep
        (by
          filter_upwards [hclip] with y hy
          exact hy.1)
        hfi).symm
    · have hTT₀ : T ≤ T₀ := le_of_lt (lt_of_not_ge hT₀T)
      exact source_penalty_source_mass_horizon_invariant hn p hp R b c T T₀ a hR hbc
        hcT hTT₀ ha ψ hψ hsψ hψbounds N
        u z d U G hsol hw hrep hfi
        u₀ z₀ d₀ U₀ G₀ hsol₀ hw₀ hrep₀
        (by
          filter_upwards [hclip₀] with y hy
          exact hy.1)
        hfi₀
  have hsourceId := source_penalty_separable_test_identity hn p hp hR hbc
    (lt_trans hbc hcT) hcT a ha N ψ hψ hcψ hsψ hψbounds
    u z d U G hsol hw hrep hU hG hclip ξ hξ hcξ hsξ θ hθ hcθ hsθ
  have hcutEq :
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T]
      (fun y => (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0 * ξ y.1 * θ y.2.val) := by
    filter_upwards [hclip] with y hy
    by_cases hys : (y.1,y.2.val) ∈ tsupport ψ
    · have hx : y.1 ∈ Prod.fst '' tsupport ψ := ⟨(y.1,y.2.val),hys,rfl⟩
      have ht : y.2.val ∈ Prod.snd '' tsupport ψ := ⟨(y.1,y.2.val),hys,rfl⟩
      rw [hξone.self_of_nhdsSet y.1 hx, hθone.self_of_nhdsSet y.2.val ht]
      ring
    · have hψ0 : ψ (y.1,y.2.val) = 0 := image_eq_zero_of_notMem_tsupport hys
      rw [hψ0, max_eq_right (sub_nonpos.mpr hy.1)]
      simp
  have hmassRewrite :
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
      ∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0 * ξ y.1 * θ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := integral_congr_ae hcutEq
  have hsourceMassId :
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
      -(∫ y, U y * ξ y.1 * deriv θ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := by
    calc
      _ = ∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0 * ξ y.1 * θ y.2.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := hmassRewrite
      _ = _ := hsourceId.2.2
  refine ⟨u,z,d,U,G,hsol,hw,hrep,hclip,hfi,henergy,hsourceId.1,hsourceId.2.1,?_,?_⟩
  · exact hsourceMassId
  · calc
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
        (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U₀ y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T₀) := hmassEq
      _ ≤ C := hmass₀

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- The all-horizon source budget also applies to the actual countable-horizon
selector used for profile gluing. Its finite-horizon energy is therefore
bounded by one obstacle-dependent constant, uniformly in N and T. -/
private theorem source_penalty_selected_data_uniform_energy_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ) (hcT : c < T),
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) -
        (sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ
          hψbounds N T (lt_trans hbc hcT)).U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C ∧
      (∫ t, ∫ x, ‖(sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ
          hsψ hψbounds N T (lt_trans hbc hcT)).G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * C := by
  classical
  obtain ⟨ξ,θ,C,hξ,hcξ,hsξ,hξ01,hξone,hθ,hcθ,hsθ,hθ01,hθone,hC,hmass⟩ :=
    exists_source_penalty_all_horizons_uniform_mass_bound n hn p hp R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds
  refine ⟨C,hC,?_⟩
  intro N T hcT
  let q := sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
    N T (lt_trans hbc hcT)
  obtain ⟨u',z',d',U',G',hsol',hw',hrep',hclip',hfi',_,_,_,_,hmass'⟩ :=
    hmass N T hcT
  have hmassEq :
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - q.U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U' y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    exact source_penalty_source_mass_horizon_invariant hn p hp R b c T T a hR hbc
      hcT le_rfl ha ψ hψ hsψ hψbounds N
      q.u q.z q.d q.U q.G q.hsol q.hw q.hrep q.hfi
      u' z' d' U' G' hsol' hw' hrep'
      (by filter_upwards [hclip'] with y hy; exact hy.1) hfi'
  have hmassBound :
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - q.U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C := by
    rw [hmassEq]
    exact hmass'
  have hgradBound :
      (∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * C := by
    have hendpoint : 0 ≤ ‖q.u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 := by
      positivity
    calc
      (∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        ‖q.u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 +
          (∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := le_add_of_nonneg_left hendpoint
      _ ≤ a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - q.U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := q.henergy
      _ ≤ a * C := mul_le_mul_of_nonneg_left hmassBound ha
  exact ⟨hmassBound,hgradBound⟩

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

private theorem sourcePenalty_global_gradient_cell_eq_horizon
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N K : ℕ)
    (d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (j : ℕ) (hjk : j ≤ K) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d =ᵐ[volume.restrict (sourcePenaltyCell n R b j)]
      sourcePenaltyFiniteRawGradient
        (d (sourcePenaltyCellHorizon b K) (sourcePenaltyCellHorizon_gt b K)) := by
  classical
  let Tj := sourcePenaltyCellHorizon b j
  let hTj := sourcePenaltyCellHorizon_gt b j
  let TK := sourcePenaltyCellHorizon b K
  let hTK := sourcePenaltyCellHorizon_gt b K
  let qj := d Tj hTj
  let qK := d TK hTK
  have hle : Tj ≤ TK := by
    have hjk' : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjk
    dsimp [Tj, TK, sourcePenaltyCellHorizon]
    linarith
  have hcmp := source_penalty_horizon_joint_profile_compatibility hn p hp R b Tj TK a hR
    hTj hle ha ψ hψ hψbounds N qj.u qj.z qj.U qj.G qj.hsol qj.d qj.hw qj.hrep
    qK.u qK.z qK.U qK.G qK.hsol qK.d qK.hw qK.hrep
  have hraw : sourcePenaltyFiniteRawGradient qj =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b Tj]
      sourcePenaltyFiniteRawGradient qK := by
    have hrawSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b Tj,
        sourcePenaltyFiniteRawGradient qj (y.1,y.2.val) =
          sourcePenaltyFiniteRawGradient qK (y.1,y.2.val) := by
      filter_upwards [hcmp.2.2.2] with y hy
      have hinc : PParabolic.Existence.Evolution.horizonTimeInclusion hle y.2 =
          (⟨y.2.val, y.2.property.1, lt_of_lt_of_le y.2.property.2 hle⟩ : PParabolic.FunctionSpaces.Evolution.Time b TK) := by
        apply Subtype.ext
        rfl
      have hleft : sourcePenaltyFiniteRawGradient qj (y.1,y.2.val) = qj.G y := by
        change (if ht : b < y.2.val ∧ y.2.val < Tj then
          qj.G (y.1, ⟨y.2.val, ht.1, ht.2⟩) else 0) = qj.G y
        rw [dif_pos ⟨y.2.property.1, y.2.property.2⟩]
      have hright : sourcePenaltyFiniteRawGradient qK (y.1,y.2.val) =
          qK.G (y.1,PParabolic.Existence.Evolution.horizonTimeInclusion hle y.2) := by
        change (if ht : b < y.2.val ∧ y.2.val < TK then
          qK.G (y.1, ⟨y.2.val, ht.1, ht.2⟩) else 0) =
            qK.G (y.1,PParabolic.Existence.Evolution.horizonTimeInclusion hle y.2)
        rw [dif_pos ⟨y.2.property.1, lt_of_lt_of_le y.2.property.2 hle⟩]
        exact congrArg (fun τ => qK.G (y.1,τ)) hinc.symm
      exact hleft.trans (hy.trans hright.symm)
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (P := fun y => sourcePenaltyFiniteRawGradient qj y =
        sourcePenaltyFiniteRawGradient qK y)).mp hrawSub
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b Tj =
      volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b Tj) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    exact (Measure.prod_restrict (PParabolic.euclideanBall (n := n) R) (Ioo b Tj)).trans
      (congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b Tj))
        (Measure.volume_eq_prod (PParabolic.Space n) ℝ).symm)
  have hsubset : sourcePenaltyCell n R b j ⊆ PParabolic.euclideanBall (n := n) R ×ˢ Ioo b Tj :=
    sourcePenalty_cell_subset_horizon j
  have hμ : volume.restrict (sourcePenaltyCell n R b j) ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b Tj := by
    rw [hmeasure]
    exact Measure.restrict_mono hsubset le_rfl
  have hrawCell : sourcePenaltyFiniteRawGradient qj =ᵐ[
      volume.restrict (sourcePenaltyCell n R b j)] sourcePenaltyFiniteRawGradient qK :=
    Filter.Eventually.filter_mono (ae_mono hμ) hraw
  have hglobalCell : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d =ᵐ[
      volume.restrict (sourcePenaltyCell n R b j)]
      sourcePenaltyFiniteRawGradient qj := by
    have hcell : MeasurableSet (sourcePenaltyCell n R b j) := by
      simp only [sourcePenaltyCell]
      exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod
        (measurableSet_Ico.inter measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) hcell] with y hy
    exact sourcePenalty_global_gradient_eq_cell d hy
  simpa [qK, TK, hTK] using hglobalCell.trans hrawCell

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

private def sourcePenaltyCellPrefix (n : ℕ) (R b : ℝ) (K : ℕ) : Set (PParabolic.Space n × ℝ) :=
  {y | ∃ j : ℕ, j ≤ K ∧ y ∈ sourcePenaltyCell n R b j}

private theorem sourcePenalty_cellPrefix_measurable (n : ℕ) (R b : ℝ) (K : ℕ) :
    MeasurableSet (sourcePenaltyCellPrefix n R b K) := by
  rw [show sourcePenaltyCellPrefix n R b K =
      ⋃ j : ℕ, if j ≤ K then sourcePenaltyCell n R b j else ∅ by
        ext y
        simp [sourcePenaltyCellPrefix]]
  apply MeasurableSet.iUnion
  intro j
  split_ifs with hj
  · simp only [sourcePenaltyCell]
    exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod
      (measurableSet_Ico.inter measurableSet_Ioi)
  · exact MeasurableSet.empty

private theorem sourcePenalty_cellPrefix_mono (n : ℕ) (R b : ℝ) (K : ℕ) :
    sourcePenaltyCellPrefix n R b K ⊆ sourcePenaltyCellPrefix n R b (K+1) := by
  intro y hy
  rcases hy with ⟨j,hj,hy⟩
  exact ⟨j, by omega, hy⟩

private theorem sourcePenalty_cellPrefix_cover (n : ℕ) (R b : ℝ) :
    (⋃ K : ℕ, sourcePenaltyCellPrefix n R b K) = PParabolic.euclideanBall R ×ˢ Ioi b := by
  rw [← sourcePenalty_cells_cover n R b]
  ext y
  simp only [Set.mem_iUnion, sourcePenaltyCellPrefix]
  change (∃ K : ℕ, ∃ j : ℕ, j ≤ K ∧ y ∈ sourcePenaltyCell n R b j) ↔
    ∃ j : ℕ, y ∈ sourcePenaltyCell n R b j
  constructor
  · rintro ⟨K,j,hj,hy⟩
    exact ⟨j,hy⟩
  · rintro ⟨j,hy⟩
    exact ⟨j,j,le_rfl,hy⟩

private theorem sourcePenalty_global_gradient_prefix_ae
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N K : ℕ)
    (d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d =ᵐ[
      volume.restrict (sourcePenaltyCellPrefix n R b K)]
      sourcePenaltyFiniteRawGradient
        (d (sourcePenaltyCellHorizon b K) (sourcePenaltyCellHorizon_gt b K)) := by
  classical
  let TK := sourcePenaltyCellHorizon b K
  let hTK := sourcePenaltyCellHorizon_gt b K
  let qK := d TK hTK
  have hall : ∀ᵐ y ∂volume, ∀ j : ℕ,
      y ∈ sourcePenaltyCell n R b j → j ≤ K →
        PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d y = sourcePenaltyFiniteRawGradient qK y := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ≤ K
    · have hcell := sourcePenalty_global_gradient_cell_eq_horizon hn p hp R hR b c hbc
        a ha ψ hψ hcψ hsψ hψbounds N K d j hj
      have hcell' := (ae_restrict_iff'
        (by
          simp only [sourcePenaltyCell]
          exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod
            (measurableSet_Ico.inter measurableSet_Ioi))).mp hcell
      filter_upwards [hcell'] with y hy hycell hjK
      exact hy hycell
    · exact ae_of_all volume (fun y hycell hjK => False.elim (hj hjK))
  apply (ae_restrict_iff' (sourcePenalty_cellPrefix_measurable n R b K)).2
  filter_upwards [hall] with y hy hyPrefix
  obtain ⟨j,hjK,hycell⟩ := hyPrefix
  exact hy j hycell hjK

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

private theorem sourcePenalty_global_gradient_aesm
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ)
    (d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT) :
    AEStronglyMeasurable (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d)
      (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) := by
  classical
  let cells : ℕ → Set (PParabolic.Space n × ℝ) := sourcePenaltyCell n R b
  have hcover : (⋃ k, cells k) = PParabolic.euclideanBall R ×ˢ Ioi b := by
    simpa only [cells] using sourcePenalty_cells_cover n R b
  have hGc (k : ℕ) : AEStronglyMeasurable (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d)
      (volume.restrict (cells k)) := by
    let T := sourcePenaltyCellHorizon b k
    let hT := sourcePenaltyCellHorizon_gt b k
    let q := d T hT
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
    let f := sourcePenaltyFiniteRawGradient q
    have hsub : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa [f, sourcePenaltyFiniteRawGradient] using q.hG
    have hraw : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hsub
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        volume.restrict (D ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      exact (Measure.prod_restrict D (Ioo b T)).trans
        (congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict (D ×ˢ Ioo b T))
          (Measure.volume_eq_prod (PParabolic.Space n) ℝ).symm)
    have hsubset : cells k ⊆ D ×ˢ Ioo b T := by
      simpa only [cells,T,hT] using sourcePenalty_cell_subset_horizon k
    have hμ : volume.restrict (cells k) ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [hmeasure]
      exact Measure.restrict_mono hsubset le_rfl
    have hf := hraw.aestronglyMeasurable.mono_measure hμ
    have heq : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d =ᵐ[volume.restrict (cells k)] f := by
      have hcellMeas : MeasurableSet (cells k) := by
        simp only [cells, sourcePenaltyCell]
        exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod
          (measurableSet_Ico.inter measurableSet_Ioi)
      filter_upwards [ae_restrict_mem (μ := volume) hcellMeas] with y hy
      exact sourcePenalty_global_gradient_eq_cell d hy
    exact hf.congr heq.symm
  rw [← hcover]
  exact aestronglyMeasurable_iUnion_iff.mpr hGc

private theorem sourcePenalty_global_gradient_prefix_integral_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N K : ℕ)
    (d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT)
    (C : ℝ) (hC : 0 ≤ C)
    (hEnergy : ∀ T (hcT : c < T),
      ∫ t, ∫ x, ‖(d T (lt_trans hbc hcT)).G (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ≤ a*C) :
    AEStronglyMeasurable (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d)
      (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      ∫⁻ y, (sourcePenaltyCellPrefix n R b K).indicator
        (fun y => ‖PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d y‖ₑ ^ p.val) y
        ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C) := by
  classical
  let G := PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d
  have hGm : AEStronglyMeasurable G
      (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) := by
    simpa only [G] using sourcePenalty_global_gradient_aesm hn p hp R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds N d
  let m : ℕ := Nat.floor (c-b) + 1
  have hm : c < sourcePenaltyCellHorizon b m := by
    have hf := Nat.lt_floor_add_one (c-b)
    dsimp [m, sourcePenaltyCellHorizon]
    have hcast : ((Nat.floor (c-b) + 1 : ℕ) : ℝ) = (Nat.floor (c-b) : ℝ) + 1 := by norm_num
    linarith
  let J := K + m
  let T := sourcePenaltyCellHorizon b J
  let hT := sourcePenaltyCellHorizon_gt b J
  let q := d T hT
  have hcT : c < T := lt_of_lt_of_le hm (by
    have hKm : m ≤ K+m := Nat.le_add_left m K
    have hcast : ((K+m : ℕ) : ℝ) = (K : ℝ) + (m : ℝ) := by norm_num
    dsimp [T, J, sourcePenaltyCellHorizon]
    rw [hcast]
    have hKnonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith [hKm])
  have hgrad := hEnergy T hcT
  let W := sourcePenaltyCellPrefix n R b K
  let muHalf : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)
  let μW := volume.restrict W
  let qraw := sourcePenaltyFiniteRawGradient q
  have hWmeas : MeasurableSet W := sourcePenalty_cellPrefix_measurable n R b K
  have hWsubsetInf : W ⊆ PParabolic.euclideanBall R ×ˢ Ioi b := by
    rintro y ⟨j,hj,hcell⟩
    rcases hcell with ⟨hx,ht⟩
    simp only [sourcePenaltyTimeCell, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi] at ht
    exact ⟨hx,ht.2⟩
  have hμW : muHalf.restrict W = μW := by
    dsimp [muHalf, μW]
    rw [Measure.restrict_restrict hWmeas]
    congr 1
    exact Set.inter_eq_left.mpr hWsubsetInf
  have hprefixJ := sourcePenalty_global_gradient_prefix_ae hn p hp R hR b c hbc a ha
    ψ hψ hcψ hsψ hψbounds N J d
  have hWsubsetJ : W ⊆ sourcePenaltyCellPrefix n R b J := by
    rintro y ⟨j,hj,hy⟩
    exact ⟨j, le_trans hj (Nat.le_add_right K m), hy⟩
  have hμWJ : volume.restrict W ≤ volume.restrict (sourcePenaltyCellPrefix n R b J) :=
    Measure.restrict_mono hWsubsetJ le_rfl
  have hprefixW : G =ᵐ[μW] qraw := by
    have hJ : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d =ᵐ[volume.restrict
        (sourcePenaltyCellPrefix n R b J)]
        sourcePenaltyFiniteRawGradient (d (sourcePenaltyCellHorizon b J)
          (sourcePenaltyCellHorizon_gt b J)) := by simpa using hprefixJ
    have hW := Filter.Eventually.filter_mono (ae_mono hμWJ) hJ
    change PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d =ᵐ[μW]
      sourcePenaltyFiniteRawGradient (d (sourcePenaltyCellHorizon b J)
        (sourcePenaltyCellHorizon_gt b J))
    exact hW
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T =
      volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    exact (Measure.prod_restrict (PParabolic.euclideanBall (n := n) R) (Ioo b T)).trans
      (congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b T))
        (Measure.volume_eq_prod (PParabolic.Space n) ℝ).symm)
  have hWsubsetT : W ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
    intro y hy
    rcases hy with ⟨j,hj,hcell⟩
    have hJ : j ≤ J := le_trans hj (Nat.le_add_right K m)
    have hJT : sourcePenaltyCellHorizon b j ≤ T := by
      dsimp [T, sourcePenaltyCellHorizon]
      have hj' : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      linarith
    have hcellT := sourcePenalty_cell_subset_horizon j hcell
    rcases hcellT with ⟨hx,ht⟩
    exact ⟨hx,ht.1,lt_of_lt_of_le ht.2 hJT⟩
  have hμle : μW ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T := by
    rw [hmeasure]
    exact Measure.restrict_mono hWsubsetT le_rfl
  have hsub : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => qraw (y.1,y.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    have heq : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => qraw (y.1,y.2.val)) = fun y => q.G y := by
      funext y
      simp [qraw, sourcePenaltyFiniteRawGradient]
    rw [heq]
    exact q.hG
  have hrawMem : MemLp qraw p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).mp hsub
  have hrawInt : Integrable (fun y => ‖qraw y‖ ^ p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) := by
    simpa [p.q_toReal] using hrawMem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hsubInt : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ‖q.G y‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    simpa [p.q_toReal] using q.hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hrealEq :
      (∫ y, ‖qraw y‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) =
      ∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    calc
      _ = ∫ y, ‖qraw (y.1,y.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall R) b T
          (fun y => ‖qraw y‖ ^ p.val)).symm
      _ = ∫ y, ‖q.G y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := by
        apply integral_congr_ae
        filter_upwards with y
        simp [qraw, sourcePenaltyFiniteRawGradient]
      _ = ∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        exact integral_prod_symm _ hsubInt
  have hfull :
      ∫⁻ y, ‖qraw y‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T ≤
        ENNReal.ofReal (a*C) := by
    have hconv : ∫⁻ y, ‖qraw y‖ₑ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T =
        ENNReal.ofReal (∫ y, ‖qraw y‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) := by
      calc
        _ = ∫⁻ y, ENNReal.ofReal (‖qraw y‖ ^ p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T := by
          apply lintegral_congr_ae
          filter_upwards with y
          rw [show ‖qraw y‖ₑ = ENNReal.ofReal ‖qraw y‖ by simp]
          exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt p.pos)
        _ = ENNReal.ofReal (∫ y, ‖qraw y‖ ^ p.val
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) :=
          (ofReal_integral_eq_lintegral_ofReal hrawInt
            (ae_of_all _ (fun _ => by positivity))).symm
    rw [hconv, hrealEq]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hC)).2 hgrad
  have hprefixPower :
      (∫⁻ y, W.indicator (fun y => ‖G y‖ₑ ^ p.val) y ∂muHalf) =
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂μW := by
    rw [lintegral_indicator hWmeas]
    change ∫⁻ y, ‖G y‖ₑ ^ p.val ∂(muHalf.restrict W) = _
    rw [hμW]
  have hlocal :
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂μW ≤
        ∫⁻ y, ‖qraw y‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T := by
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    rw [eLpNorm'_congr_ae hprefixW]
    exact ENNReal.rpow_le_rpow
      (eLpNorm'_mono_measure qraw hμle p.pos.le) p.pos.le
  refine ⟨hGm,?_⟩
  calc
    _ = ∫⁻ y, ‖G y‖ₑ ^ p.val ∂μW := hprefixPower
    _ ≤ ∫⁻ y, ‖qraw y‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T := hlocal
    _ ≤ ENNReal.ofReal (a*C) := hfull

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- The countable-horizon selector has finite global gradient Lp energy. The
source budget is the one fixed obstacle-dependent cutoff bound; the increasing
cell exhaustion passes the finite-horizon estimates to the half-cylinder. -/
private theorem source_penalty_global_gradient_energy_at_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (C : ℝ) (hC : 0 ≤ C)
    (huniform : ∀ (N : ℕ) (T : ℝ) (hcT : c < T),
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) -
        (sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ
          hψbounds N T (lt_trans hbc hcT)).U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C ∧
      (∫ t, ∫ x, ‖(sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ
          hsψ hψbounds N T (lt_trans hbc hcT)).G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * C)
    (N : ℕ) :
      AEStronglyMeasurable
        (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient (fun (T : ℝ) (hT : b < T) =>
          sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT))
        (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp
        (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient (fun (T : ℝ) (hT : b < T) =>
          sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT))
        p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      ∫⁻ y, ‖PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient (fun (T : ℝ) (hT : b < T) =>
        sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT) y‖ₑ ^ p.val
        ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C) := by
  classical
  let d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT :=
    fun T hT => sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT
  have hEnergy (T : ℝ) (hcT : c < T) :
      ∫ t, ∫ x, ‖(d T (lt_trans hbc hcT)).G (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ≤ a*C := by
    simpa [d] using (huniform N T hcT).2
  let G := PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d
  have hGm : AEStronglyMeasurable G
      (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) := by
    simpa only [G] using sourcePenalty_global_gradient_aesm hn p hp R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds N d
  have hprefix (K : ℕ) :
      ∫⁻ y, (sourcePenaltyCellPrefix n R b K).indicator
        (fun y => ‖G y‖ₑ ^ p.val) y
        ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C) := by
    have hK := sourcePenalty_global_gradient_prefix_integral_bound hn p hp R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds N K d C hC hEnergy
    simpa [G] using hK.2
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)
  let F : ℕ → (PParabolic.Space n × ℝ) → ENNReal := fun K y =>
    (sourcePenaltyCellPrefix n R b K).indicator (fun y => ‖G y‖ₑ ^ p.val) y
  have hFmeas (K : ℕ) : AEMeasurable (F K) μ := by
    have hbase : AEMeasurable (fun y => ‖G y‖ₑ ^ p.val) μ := by
      simpa [μ] using (hGm.enorm.pow_const p.val)
    exact hbase.indicator (sourcePenalty_cellPrefix_measurable n R b K)
  have hmono : ∀ᵐ y ∂μ, Monotone (fun K => F K y) := by
    apply ae_of_all
    intro y i j hij
    have hsub : sourcePenaltyCellPrefix n R b i ⊆ sourcePenaltyCellPrefix n R b j := by
      intro z hz
      rcases hz with ⟨k,hki,hzk⟩
      exact ⟨k,le_trans hki hij,hzk⟩
    by_cases hi : y ∈ sourcePenaltyCellPrefix n R b i
    · have hj : y ∈ sourcePenaltyCellPrefix n R b j := hsub hi
      simp [F,hi,hj]
    · simp [F,hi]
  have hcover : (⋃ K : ℕ, sourcePenaltyCellPrefix n R b K) =
      PParabolic.euclideanBall R ×ˢ Ioi b := sourcePenalty_cellPrefix_cover n R b
  have hlim : (fun y => ⨆ K : ℕ, F K y) =ᵐ[μ] fun y => ‖G y‖ₑ ^ p.val := by
    have hmem : ∀ᵐ y ∂μ, y ∈ PParabolic.euclideanBall R ×ˢ Ioi b := by
      exact ae_restrict_mem (MeasurableSet.prod
        (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet measurableSet_Ioi)
    filter_upwards [hmem] with y hy
    have hycover : y ∈ ⋃ K : ℕ, sourcePenaltyCellPrefix n R b K := by
      rw [hcover]
      exact hy
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hycover
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : y ∈ sourcePenaltyCellPrefix n R b j
      · simp [F,hj]
      · simp [F,hj]
    · exact le_iSup_of_le k (by simp [F,hk])
  have hglobalBound :
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂μ ≤ ENNReal.ofReal (a*C) := by
    calc
      _ = ∫⁻ y, (⨆ K : ℕ, F K y) ∂μ := lintegral_congr_ae hlim.symm
      _ = ⨆ K : ℕ, ∫⁻ y, F K y ∂μ := lintegral_iSup' hFmeas hmono
      _ ≤ ENNReal.ofReal (a*C) := iSup_le hprefix
  have hfinite : ∫⁻ y, ‖G y‖ₑ ^ p.val ∂μ < ⊤ :=
    lt_of_le_of_lt hglobalBound ENNReal.ofReal_lt_top
  have hfinite' : ∫⁻ y, ‖G y‖ₑ ^ p.q.toReal ∂μ < ⊤ := by
    simpa [p.q_toReal] using hfinite
  have hnorm : eLpNorm G p.q μ < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero p.q_lt_top.ne hGm).2 hfinite'
  exact ⟨hGm, (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2 hnorm, hglobalBound⟩

private theorem source_penalty_global_gradient_energy_exact
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      AEStronglyMeasurable
        (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient (fun (T : ℝ) (hT : b < T) =>
          sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT))
        (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp
        (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient (fun (T : ℝ) (hT : b < T) =>
          sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT))
        p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      ∫⁻ y, ‖PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient (fun (T : ℝ) (hT : b < T) =>
        sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT) y‖ₑ ^ p.val
        ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C) := by
  obtain ⟨C,hC,huniform⟩ := source_penalty_selected_data_uniform_energy_bound
    hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  obtain ⟨hGm,hGmem,hGbound⟩ := source_penalty_global_gradient_energy_at_bound
    n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds C hC huniform N
  exact ⟨C,hC,hGm,hGmem,hGbound⟩

/-- The countable-horizon selector has finite global gradient Lp energy. The
source budget is the one fixed obstacle-dependent cutoff bound; the increasing
cell exhaustion passes the finite-horizon estimates to the half-cylinder. -/
private theorem exists_source_penalty_global_gradient_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable G (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp G p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
        ENNReal.ofReal (a*C) := by
  obtain ⟨C,hC,hGm,hGmem,hGbound⟩ := source_penalty_global_gradient_energy_exact
    n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N
  exact ⟨C,hC,_,hGm,hGmem,hGbound⟩

end Wiener.Evolution.Penalty
end
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

private theorem sourcePenalty_global_selector_sections
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ)
    (d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT) :
    ∀ᵐ t ∂volume.restrict (Ioi b),
      ∃ zt : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R),
        (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (zt.scalarLp : PParabolic.Space n → ℝ) ∧
        (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (zt.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
        sourcePenaltyGlobalDirichletProfile d t = zt ∧
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ≤ a := by
  classical
  let cells : ℕ → Set ℝ := sourcePenaltyTimeCell b
  have hcover : (⋃ k : ℕ, cells k) = Ioi b := by
    ext t
    simp only [Set.mem_iUnion, cells, sourcePenaltyTimeCell, Set.mem_inter_iff,
      Set.mem_Ico, Set.mem_Ioi]
    constructor
    · rintro ⟨k,⟨hlo,hhi⟩,ht⟩
      exact ht
    · intro ht
      let k : ℕ := Nat.floor (t-b)
      have hlo := Nat.floor_le (sub_nonneg.mpr ht.le)
      have hhi := Nat.lt_floor_add_one (t-b)
      exact ⟨k,⟨by dsimp [k]; linarith,by dsimp [k]; linarith⟩,ht⟩
  have hcell (k : ℕ) :
      ∀ᵐ t ∂volume.restrict (cells k),
        ∀ htc : t ∈ cells k,
          ∃ zt : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R),
            (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (zt.scalarLp : PParabolic.Space n → ℝ) ∧
            (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (zt.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
            sourcePenaltyGlobalDirichletProfile d t = zt ∧
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
              0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ∧
              PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ≤ a := by
    let T := sourcePenaltyCellHorizon b k
    let hT := sourcePenaltyCellHorizon_gt b k
    let q := d T hT
    let P : ℝ → Prop := fun t => ∀ ht : t ∈ Ioo b T,
      (fun x => q.U (x,⟨t,ht.1,ht.2⟩)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior q.u ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) ∧
      (fun x => q.G (x,⟨t,ht.1,ht.2⟩)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        ((q.z ⟨t,ht.1,ht.2⟩).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (q.z ⟨t,ht.1,ht.2⟩) =
        PParabolic.FunctionSpaces.Evolution.HPath.interior q.u ⟨t,ht.1,ht.2⟩ ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ q.U (x,⟨t,ht.1,ht.2⟩) ∧ q.U (x,⟨t,ht.1,ht.2⟩) ≤ a
    have hclipAB : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
        0 ≤ q.U y ∧ q.U y ≤ a := by
      filter_upwards [q.hclip] with y hy
      exact ⟨hy.1,hy.2.1⟩
    have hclipsec := PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hclipAB
    have htime : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => q.U (x,τ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior q.u τ : PParabolic.Space n → ℝ) ∧
        (fun x => q.G (x,τ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          ((q.z τ).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (q.z τ) = PParabolic.FunctionSpaces.Evolution.HPath.interior q.u τ ∧
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ q.U (x,τ) ∧ q.U (x,τ) ≤ a := by
      filter_upwards [q.hrep.2.2,q.hw.2.2.1,hclipsec] with τ hrep hw hclip
      exact ⟨hrep.1,hrep.2,hw,hclip⟩
    have hvol : ∀ᵐ t ∂volume.restrict (Ioo b T), P t := by
      have htmp : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P τ.val := by
        filter_upwards [htime] with τ hτ
        intro ht
        have hτ' : (⟨τ.val,ht.1,ht.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = τ := Subtype.ext rfl
        simpa only [hτ'] using hτ
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp htmp
    have hsubset : cells k ⊆ Ioo b T := by
      intro t ht
      simp only [cells, sourcePenaltyTimeCell, Set.mem_inter_iff,
        Set.mem_Ico, Set.mem_Ioi] at ht
      refine ⟨ht.2,?_⟩
      dsimp [T,sourcePenaltyCellHorizon]
      linarith only [ht.1.2]
    have hcellvol : ∀ᵐ t ∂volume.restrict (cells k), P t :=
      ae_restrict_of_ae_restrict_of_subset hsubset hvol
    have hmem : ∀ᵐ t ∂volume.restrict (cells k), t ∈ cells k :=
      ae_restrict_mem (measurableSet_Ico.inter measurableSet_Ioi)
    have hgood : ∀ᵐ t ∂volume.restrict (cells k), P t ∧ t ∈ cells k :=
      hcellvol.and hmem
    filter_upwards [hgood] with t hgood
    intro htc
    have ht := hgood.1
    have htcell : t ∈ cells k := hgood.2
    obtain ⟨htIlo,htIhi⟩ := hsubset htcell
    have hti : t ∈ Ioo b T := ⟨htIlo,htIhi⟩
    have hP := ht hti
    let τ : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨t,htIlo,htIhi⟩
    let zt := q.z τ
    have hsp : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), x ∈ PParabolic.euclideanBall R :=
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet
    have hU : (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (zt.scalarLp : PParabolic.Space n → ℝ) := by
      filter_upwards [hsp,hP.1,PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp zt] with x hx hqU hto
      have hpoint : (x,t) ∈ sourcePenaltyCell n R b k := ⟨hx,htc⟩
      have hselector := sourcePenalty_global_value_eq_cell d hpoint
      have hselector' : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) =
          sourcePenaltyFiniteRawValue q (x,t) := by
        simpa [T,hT,q] using hselector
      have hraw : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) = q.U (x,τ) := by
        rw [hselector']
        simp [sourcePenaltyFiniteRawValue,τ,hti]
      have hww : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp zt = PParabolic.FunctionSpaces.Evolution.HPath.interior q.u τ := by
        simpa [zt,τ] using hP.2.2.1
      have htoValue : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := zt) hp) : PParabolic.Space n → ℝ) =
          (PParabolic.FunctionSpaces.Evolution.HPath.interior q.u τ : PParabolic.Space n → ℝ) := congrArg
            (fun v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => (v : PParabolic.Space n → ℝ)) hww
      change PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) = zt.scalarLp x
      rw [hraw, hqU, ← htoValue, hto]
    have hUbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ∧
        PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ≤ a := by
      filter_upwards [hsp,hP.2.2.2] with x hx hclip
      have hpoint : (x,t) ∈ sourcePenaltyCell n R b k := ⟨hx,htc⟩
      have hselector := sourcePenalty_global_value_eq_cell d hpoint
      have hselector' : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) =
          sourcePenaltyFiniteRawValue q (x,t) := by
        simpa [T,hT,q] using hselector
      have hraw : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) = q.U (x,τ) := by
        rw [hselector']
        simp [sourcePenaltyFiniteRawValue,τ,hti]
      rw [hraw]
      exact hclip
    have hG : (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d (x,t)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (zt.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
      filter_upwards [hsp,hP.2.1] with x hx hqG
      have hpoint : (x,t) ∈ sourcePenaltyCell n R b k := ⟨hx,htc⟩
      have hselector := sourcePenalty_global_gradient_eq_cell d hpoint
      have hselector' : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d (x,t) =
          sourcePenaltyFiniteRawGradient q (x,t) := by
        simpa [T,hT,q] using hselector
      have hraw : PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d (x,t) = q.G (x,τ) := by
        rw [hselector']
        simp [sourcePenaltyFiniteRawGradient,τ,hti]
      change PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d (x,t) = zt.gradientLp x
      rw [hraw, hqG]
    have hzEq : sourcePenaltyGlobalDirichletProfile d t = zt := by
      have hprof := sourcePenalty_global_profile_eq_cell d htc
      have hraw : sourcePenaltyFiniteRawProfile q t = q.z τ := by
        unfold sourcePenaltyFiniteRawProfile
        rw [dif_pos (show b < t ∧ t < T from ⟨hti.1,hti.2⟩)]
      rw [hprof,hraw]
    exact ⟨zt,hU,hG,hzEq,hUbound⟩
  have hcell' (k : ℕ) :
      ∀ᵐ t ∂volume.restrict (cells k),
        ∃ zt : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
          (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (zt.scalarLp : PParabolic.Space n → ℝ) ∧
          (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (zt.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
          sourcePenaltyGlobalDirichletProfile d t = zt ∧
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ∧
            PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d (x,t) ≤ a := by
    filter_upwards [hcell k,ae_restrict_mem
      (measurableSet_Ico.inter measurableSet_Ioi)] with t hgood ht
    exact hgood ht
  rw [← hcover]
  exact (ae_restrict_iUnion_iff _ _).mpr hcell'

/-- The original-data countable-horizon selector has both global value and
gradient Lp energies. The value conclusion follows from the zero-trace
Poincare map applied to the glued Dirichlet profile. -/
private theorem source_penalty_global_value_and_gradient_energy_at_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (C : ℝ) (hC : 0 ≤ C)
    (CP : ℝ) (hCP : 0 ≤ CP)
    (hP : ∀ v : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
      ‖v.val.fst‖ ≤ CP * PParabolic.FunctionSpaces.vNorm (p := p) (D := PParabolic.euclideanBall R)
        (hD := PParabolic.Analysis.isOpen_euclideanBall R) v)
    (huniform : ∀ (N : ℕ) (T : ℝ) (hcT : c < T),
      (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) -
        (sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ
          hψbounds N T (lt_trans hbc hcT)).U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C ∧
      (∫ t, ∫ x, ‖(sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ
          hsψ hψbounds N T (lt_trans hbc hcT)).G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * C)
    (N : ℕ) :
    ∃ d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT,
    ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      U = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d ∧ G = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d ∧
      AEStronglyMeasurable U (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      AEStronglyMeasurable G (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp G p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
        ENNReal.ofReal (a*C) ∧
      eLpNorm U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
        ENNReal.ofReal CP * ENNReal.ofReal ((a*C) ^ p.val⁻¹) ∧
      ∀ (T : ℝ) (hT : b < T),
        ‖(d T hT).u (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
          (∫ t, ∫ x, ‖(d T hT).G (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - (d T hT).U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hGm,hGmem,hGbound⟩ := source_penalty_global_gradient_energy_at_bound
    n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds C hC huniform N
  let d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT :=
    fun T hT => sourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT
  let U : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d
  let z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) := sourcePenaltyGlobalDirichletProfile d
  let μx : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
  let ν : Measure ℝ := volume.restrict (Ioi b)
  let μhalf : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)
  have hprod : μx.prod ν = μhalf := by
    change (volume.restrict (PParabolic.euclideanBall R)).prod (volume.restrict (Ioi b)) =
      volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)
    calc
      _ = (volume.prod volume).restrict (PParabolic.euclideanBall R ×ˢ Ioi b) :=
        Measure.prod_restrict (PParabolic.euclideanBall R) (Ioi b)
      _ = _ := congrArg
        (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict (PParabolic.euclideanBall R ×ˢ Ioi b))
        (Measure.volume_eq_prod (PParabolic.Space n) ℝ).symm
  obtain ⟨hUm0,_,hZm⟩ := source_penalty_all_horizon_profiles_measurable
    hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N
  have hUm : AEStronglyMeasurable U μhalf := by
    simpa [U,d,μhalf] using hUm0
  have hZm' : AEStronglyMeasurable z ν := by
    simpa [z,d,ν] using hZm
  have hGmProd : AEStronglyMeasurable G (μx.prod ν) := by
    rw [hprod]
    exact hGm
  have hGmemProd : MemLp G p.q (μx.prod ν) := by
    rw [hprod]
    exact hGmem
  have hsections := sourcePenalty_global_selector_sections
    hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N d
  let Jg : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) →L[ℝ]
      PParabolic.FunctionSpaces.GradientLp p (PParabolic.euclideanBall R) :=
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.toContinuousLinearMap
  let Wg : ℝ → PParabolic.FunctionSpaces.GradientLp p (PParabolic.euclideanBall R) := fun t => Jg (z t)
  have hWgA : AEStronglyMeasurable Wg ν := by
    simpa [Wg,Jg,PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry_apply] using
      Jg.continuous.comp_aestronglyMeasurable hZm'
  have hsecG : ∀ᵐ t ∂ν,
      (Wg t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μx] fun x => G (x,t) := by
    filter_upwards [hsections] with t ht
    rcases ht with ⟨zt,_,hg,hzt,_⟩
    have hzt' : z t = zt := by simpa [z] using hzt
    change (Jg (z t) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μx] fun x => G (x,t)
    rw [hzt']
    simpa [G,Jg,PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry_apply] using hg.symm
  have hGprodNorm := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne hGmProd Wg hsecG
  have hWgMem : MemLp Wg p.q ν := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [← hGprodNorm]
    exact hGmemProd.eLpNorm_lt_top
  have hnormEq : eLpNorm z p.q ν = eLpNorm Wg p.q ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hZm',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hWgA]
    congr 1
  have hzMem : MemLp z p.q ν := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [hnormEq]
    exact hWgMem.eLpNorm_lt_top
  let Jv : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) →L[ℝ] Lp ℝ p.q μx :=
    LinearMap.mkContinuous PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear CP (fun w => by
      simpa [PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear,PParabolic.FunctionSpaces.DirichletSpace.scalarLp,Lp.norm_def,
        PParabolic.FunctionSpaces.DirichletSpace.Internal.norm_eq_sourceVNorm] using hP w.toClass)
  let Wv : ℝ → Lp ℝ p.q μx := fun t => Jv (z t)
  have hWvA : AEStronglyMeasurable Wv ν :=
    Jv.continuous.comp_aestronglyMeasurable hZm'
  have hWvMem : MemLp Wv p.q ν := by
    simpa [Wv,Function.comp_def] using Jv.comp_memLp' hzMem
  have hsecV : ∀ᵐ t ∂ν,
      (Wv t : PParabolic.Space n → ℝ) =ᵐ[μx] fun x => U (x,t) := by
    filter_upwards [hsections] with t ht
    rcases ht with ⟨zt,hu,_,hzt,_⟩
    have hzt' : z t = zt := by simpa [z] using hzt
    change (Jv (z t) : PParabolic.Space n → ℝ) =ᵐ[μx] fun x => U (x,t)
    rw [hzt']
    simpa [Jv,PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear] using hu.symm
  have hUmProd : AEStronglyMeasurable U (μx.prod ν) := by
    rw [hprod]
    exact hUm
  have hUprodNorm := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne hUmProd Wv hsecV
  have hUmemProd : MemLp U p.q (μx.prod ν) := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [hUprodNorm]
    exact hWvMem.eLpNorm_lt_top
  have hUmem : MemLp U p.q μhalf := by
    rw [← hprod]
    exact hUmemProd
  have hGpow : Integrable (fun y => ‖G y‖ ^ p.val) μhalf := by
    simpa [G, μhalf, PParabolic.Exponent.q_toReal] using
      hGmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
        ENNReal.ofReal_ne_top
  have hGpow0 : ∀ᵐ y ∂μhalf, 0 ≤ ‖G y‖ ^ p.val :=
    Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hGpowReal : ENNReal.ofReal (∫ y, ‖G y‖ ^ p.val ∂μhalf) =
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂μhalf := by
    rw [ofReal_integral_eq_lintegral_ofReal hGpow hGpow0]
    apply lintegral_congr_ae
    filter_upwards with y
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
  have hGreal : (∫ y, ‖G y‖ ^ p.val ∂μhalf) ≤ a*C := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hC)).mp
    rw [hGpowReal]
    exact hGbound
  have hGnorm := PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le
    p hGmem hGreal
  have hJvNorm : ‖Jv‖ ≤ CP := LinearMap.mkContinuous_norm_le _ hCP _
  have hWvPoint (t : ℝ) : ‖Wv t‖ ≤ CP * ‖z t‖ := by
    calc
      ‖Wv t‖ = ‖Jv (z t)‖ := rfl
      _ ≤ ‖Jv‖ * ‖z t‖ := Jv.le_opNorm (z t)
      _ ≤ CP * ‖z t‖ := mul_le_mul_of_nonneg_right hJvNorm (norm_nonneg _)
  have hWvBound : eLpNorm Wv p.q ν ≤ ENNReal.ofReal CP * eLpNorm z p.q ν := by
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hWvA (Eventually.of_forall hWvPoint) p.q
  have hzBound : eLpNorm z p.q ν ≤ ENNReal.ofReal ((a*C) ^ p.val⁻¹) := by
    calc
      _ = eLpNorm Wg p.q ν := hnormEq
      _ = eLpNorm G p.q (μx.prod ν) := hGprodNorm.symm
      _ = eLpNorm G p.q μhalf := by rw [hprod]
      _ ≤ ENNReal.ofReal ((a*C) ^ p.val⁻¹) := hGnorm
  have hValueBound : eLpNorm U p.q μhalf ≤
      ENNReal.ofReal CP * ENNReal.ofReal ((a*C) ^ p.val⁻¹) := by
    calc
      _ = eLpNorm Wv p.q ν := by rw [← hprod, hUprodNorm]
      _ ≤ ENNReal.ofReal CP * eLpNorm z p.q ν := hWvBound
      _ ≤ ENNReal.ofReal CP * ENNReal.ofReal ((a*C) ^ p.val⁻¹) :=
        mul_le_mul_right hzBound (ENNReal.ofReal CP)
  have hEnergyAll : ∀ (T : ℝ) (hT : b < T),
      ‖(d T hT).u (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
        (∫ t, ∫ x, ‖(d T hT).G (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - (d T hT).U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    intro T hT
    exact (d T hT).henergy
  exact ⟨d,U,G,rfl,rfl,hUm,hUmem,hGm,hGmem,hGbound,hValueBound,hEnergyAll⟩

private theorem exists_source_penalty_global_value_and_gradient_energy_all_indices
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ CP : ℝ, 0 ≤ CP ∧ ∀ N : ℕ,
    ∃ d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT,
    ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      U = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d ∧ G = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d ∧
      AEStronglyMeasurable U (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      AEStronglyMeasurable G (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp G p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
        ENNReal.ofReal (a*C) ∧
      eLpNorm U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
        ENNReal.ofReal CP * ENNReal.ofReal ((a*C) ^ p.val⁻¹) ∧
      ∀ (T : ℝ) (hT : b < T),
        ‖(d T hT).u (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
          (∫ t, ∫ x, ‖(d T hT).G (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - (d T hT).U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
  obtain ⟨C,hC,huniform⟩ := source_penalty_selected_data_uniform_energy_bound
    hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  let : NeZero n := ⟨by omega⟩
  obtain ⟨CP,hCP,hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant (n := n) p
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
  refine ⟨C,hC,CP,hCP,?_⟩
  intro N
  exact source_penalty_global_value_and_gradient_energy_at_bound
    n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds C hC CP hCP hP huniform N

/-- The original-data countable-horizon selector has both global value and
gradient Lp energies with one obstacle-dependent bound valid for every N. -/
private theorem exists_source_penalty_global_value_and_gradient_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∃ d : (T : ℝ) → (hT : b < T) →
      PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT,
    ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      U = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d ∧ G = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d ∧
      AEStronglyMeasurable U (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      AEStronglyMeasurable G (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      MemLp G p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
      ∫⁻ y, ‖G y‖ₑ ^ p.val ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
        ENNReal.ofReal (a*C) := by
  obtain ⟨C,hC,CP,hCP,hAll⟩ := exists_source_penalty_global_value_and_gradient_energy_all_indices
    n hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  obtain ⟨d,U,G,hUd,hGd,hUm,hUmem,hGm,hGmem,hGbound,_hValueBound,_hEnergyAll⟩ := hAll N
  exact ⟨C,hC,d,U,G,hUd,hGd,hUm,hUmem,hGm,hGmem,hGbound⟩

/-- For the original continuous obstacle, one cutoff and source budget work for
every finite horizon and every `N`; the glued penalty solutions have global
value and gradient `Lp` bounds uniform in `N`. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_step_four_uniform_bounds
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) :
    (∃ (ξ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧
      tsupport ξ ⊆ PParabolic.euclideanBall R ∧ (∀ x, ξ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport ψ), ξ x = 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo b c ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Prod.snd '' tsupport ψ), θ t = 1) ∧ 0 ≤ C ∧
      ∀ N : ℕ, ∀ (T : ℝ) (hcT : c < T),
        ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
        ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
            0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
              (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 +
            (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
            a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U y * ξ y.1 * deriv θ y.2.val)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
            -(∫ y, U y * ξ y.1 * deriv θ y.2.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
            ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
          (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ CP : ℝ, 0 ≤ CP ∧ ∀ N : ℕ,
      ∃ d : (T : ℝ) → (hT : b < T) →
        PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT,
      ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        U = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d ∧ G = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d ∧
        AEStronglyMeasurable U (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        MemLp U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        AEStronglyMeasurable G (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        MemLp G p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        ∫⁻ y, ‖G y‖ₑ ^ p.val ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
          ENNReal.ofReal (a*C) ∧
        eLpNorm U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
          ENNReal.ofReal CP * ENNReal.ofReal ((a*C) ^ p.val⁻¹) ∧
        ∀ (T : ℝ) (hT : b < T),
        ‖(d T hT).u (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
          (∫ t, ∫ x, ‖(d T hT).G (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - (d T hT).U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T)) := by
  exact ⟨Wiener.Evolution.Penalty.exists_source_penalty_all_horizons_uniform_mass_bound n hn p hp R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds,
    Wiener.Evolution.Penalty.exists_source_penalty_global_value_and_gradient_energy_all_indices n hn p hp
      R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds⟩

end Wiener.Evolution.Penalty
end
end

/- The main theorem returns spatial and temporal cutoffs equal to one near the obstacle-support projections, the total-source-mass identity, a source-mass constant uniform in `N` and `T > c`, and finite-horizon energy data for every `b < T`. It also gives the glued solution family, a global gradient `Lp` bound by the common source budget, and a common value bound from the zero-trace Poincaré constant. -/
