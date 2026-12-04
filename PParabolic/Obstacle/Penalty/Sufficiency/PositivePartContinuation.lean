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
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_continuations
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
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u₂ T hT) t x) = 0) ∧
      (∀ (T : ℝ) (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u₁ T hT t x ∧ u₁ T hT t x ≤ a) ∧
      (∀ (T : ℝ) (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u₂ T hT t x ∧ u₂ T hT t x ≤ a) ∧
      (∀ (T : ℝ) (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u₁ T hT) t x) =
          (N : ℝ) * max (ψ (x,t.val) - PParabolic.FunctionSpaces.Evolution.HPath.interior (u₁ T hT) t x) 0) ∧
      (∀ (T : ℝ) (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u₂ T hT) t x) =
          ((N+1 : ℕ) : ℝ) * max
            (ψ (x,t.val) - PParabolic.FunctionSpaces.Evolution.HPath.interior (u₂ T hT) t x) 0) ∧
      (∀ T hT (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v →
          v = u₁ T hT) ∧
      (∀ T hT (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) v →
          v = u₂ T hT) := by
  classical
  let u₁ : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T :=
    fun T hT => (Wiener.Evolution.Penalty.exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds N T hT).exists.choose
  let u₂ : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T :=
    fun T hT => (Wiener.Evolution.Penalty.exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds (N+1) T hT).exists.choose
  have hu₁ (T : ℝ) (hT : b < T) : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u₁ T hT) :=
    (Wiener.Evolution.Penalty.exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds N T hT).exists.choose_spec
  have hu₂ (T : ℝ) (hT : b < T) : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) (u₂ T hT) :=
    (Wiener.Evolution.Penalty.exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds (N+1) T hT).exists.choose_spec
  refine ⟨u₁, u₂, hu₁, hu₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT t
    exact Wiener.Evolution.Penalty.penalty_evolution_le_successor hn p (PParabolic.euclideanBall R)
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
    exact ⟨Wiener.Evolution.Penalty.penalty_solution_zero_on_source_free_prefix hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT
      N a ha ψ hψ hψbounds (u₁ T hT) (hu₁ T hT) t hfree,
      Wiener.Evolution.Penalty.penalty_solution_zero_on_source_free_prefix hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT
      (N+1) a ha ψ hψ hψbounds (u₂ T hT) (hu₂ T hT) t hfree⟩
  · intro T hT t
    exact (Wiener.Evolution.Penalty.penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT N a ha ψ hψ hψbounds (u₁ T hT) (hu₁ T hT)).2 t
  · intro T hT t
    exact (Wiener.Evolution.Penalty.penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT (N+1) a ha ψ hψ hψbounds (u₂ T hT) (hu₂ T hT)).2 t
  · intro T hT t
    exact (Wiener.Evolution.Penalty.penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT N a ha ψ hψ hψbounds (u₁ T hT) (hu₁ T hT)).1 t
  · intro T hT t
    exact (Wiener.Evolution.Penalty.penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT (N+1) a ha ψ hψ hψbounds (u₂ T hT) (hu₂ T hT)).1 t
  · intro T hT t
    have hb := (Wiener.Evolution.Penalty.penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT N a ha ψ hψ hψbounds (u₁ T hT) (hu₁ T hT)).1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [hb] with x hx
    have hnonneg : 0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior (u₁ T hT) t x := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hx.1
    dsimp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    rw [max_eq_left hnonneg]
  · intro T hT t
    have hb := (Wiener.Evolution.Penalty.penalty_solution_bounds_and_source_off_support hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hT (N+1) a ha ψ hψ hψbounds (u₂ T hT) (hu₂ T hT)).1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [hb] with x hx
    have hnonneg : 0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior (u₂ T hT) t x := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hx.1
    dsimp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    rw [max_eq_left hnonneg]
  · intro T hT v hv
    simpa [u₁] using (Wiener.Evolution.Penalty.exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds N T hT).unique hv (hu₁ T hT)
  · intro T hT v hv
    simpa [u₂] using (Wiener.Evolution.Penalty.exists_source_penalty_horizon n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds (N+1) T hT).unique hv (hu₂ T hT)

end Wiener.Evolution.Penalty

/- The main theorem returns the `N` and `N+1` penalty solutions at every finite horizon, their cross-index order and horizon-overlap equalities, vanishing on the source-free prefix and off the obstacle support, the bounds `0 ≤ u ≤ a`, the positive-part penalty identity, and uniqueness among energy solutions for both indices. -/
