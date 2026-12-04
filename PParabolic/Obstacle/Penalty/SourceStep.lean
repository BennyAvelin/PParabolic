/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Existence
public import PParabolic.Obstacle.Penalty.ClippedExistence
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletCompactness
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators

/-! Variational estimates and source identities for finite-horizon penalty steps. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal NNReal
namespace Wiener.Evolution.Penalty

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_on_horizon (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hbt : b < T) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b T ((N : ℝ) * a)
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) ∧
      ∃! u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u := by
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N hN T hbt

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound {n : ℕ} (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    {b T : ℝ} (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (s : ℝ) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s ≤ (N:ℝ)*a ∧
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s * s ≤ (N:ℝ)*a^2 := by
  have hk0 : 0 ≤ max (ψ (x,t.val) - max s 0) 0 := le_max_right _ _
  have hka : max (ψ (x,t.val) - max s 0) 0 ≤ a :=
    max_le ((sub_le_self _ (le_max_right s 0)).trans (hψ _).2) ha
  have h0 : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s := mul_nonneg (Nat.cast_nonneg N) hk0
  have h1 : PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s ≤ (N:ℝ)*a :=
    mul_le_mul_of_nonneg_left hka (Nat.cast_nonneg N)
  refine ⟨h0, h1, ?_⟩
  by_cases hs : s ≤ a
  · have h2 := mul_le_mul_of_nonneg_left hs h0
    have h3 := mul_le_mul_of_nonneg_right h1 ha
    nlinarith only [h2, h3]
  · have hz : max (ψ (x,t.val) - max s 0) 0 = 0 :=
      max_eq_right (by linarith only [(hψ (x,t.val)).2, le_max_left s 0, lt_of_not_ge hs])
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, hz, mul_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg N) (sq_nonneg a)

/-- On a nonnegative state, the clipped penalty has its literal positive-part
formula; its source remains between zero and the uniform obstacle bound. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_eq_of_nonneg_and_bounds
    {n : ℕ} (N : ℕ) (_hN : 1 ≤ N) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    {b T : ℝ} (x : PParabolic.Space n)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T)
    (s : ℝ) (hs : 0 ≤ s) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s =
        (N : ℝ) * max (ψ (x, t.val) - s) 0 ∧
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s ∧
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s ≤
        (N : ℝ) * a := by
  have hidentity :
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s =
        (N : ℝ) * max (ψ (x, t.val) - s) 0 := by
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    rw [max_eq_left hs]
  have hbounds :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound
      N a ha ψ hψ x t s
  exact ⟨hidentity, hbounds.1, hbounds.2.1⟩

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_energy_frame {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    DenseRange (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) ∧
    IsCompactOperator (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) ∧
    (∀ u v w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Continuous (fun t : ℝ => PParabolic.FunctionSpaces.DirichletSpace.fluxDual (u + t • v) w)) ∧
    (∀ u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      0 ≤ (PParabolic.FunctionSpaces.DirichletSpace.fluxDual u - PParabolic.FunctionSpaces.DirichletSpace.fluxDual v) (u-v)) ∧
    (∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.FunctionSpaces.DirichletSpace.fluxDual u u = ‖u‖ ^ p.val) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D),
      ‖PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb) f‖ ≤ C * ‖f‖) := by
  refine ⟨PParabolic.FunctionSpaces.DirichletSpace.denseRange_toValueContinuousLinearMap hp,
    PParabolic.FunctionSpaces.DirichletSpace.isCompactOperator_toValueContinuousLinearMap hp, ?_, ?_, ?_, ?_⟩
  · intro u v w
    apply continuous_iff_seqContinuous.mpr
    intro t a ht
    let s : ℕ → ℝ := fun k => if ‖t k - a‖ ≤ 1 then t k - a else 0
    have hs_eq : ∀ᶠ k in atTop, s k = t k - a := by
      have hh : Tendsto (fun k => ‖t k - a‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using (ht.sub_const a).norm
      filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with k hk
      exact if_pos hk.le
    have hs0 : Tendsto (fun k => t k - a) atTop (𝓝 0) := by
      simpa only [sub_self] using ht.sub_const a
    have hs : Tendsto s atTop (𝓝 0) := hs0.congr' (Filter.EventuallyEq.symm hs_eq)
    have hsbound : ∀ k, ‖s k‖ ≤ 1 := by
      intro k
      dsimp only [s]
      split_ifs with h
      · exact h
      · norm_num
    have hlim := PParabolic.Equation.Internal.tendsto_integral_pFlux_add_smul p
      (Lp.memLp (u + a • v).gradientLp) (Lp.memLp v.gradientLp) (Lp.memLp w.gradientLp) hs hsbound
    have heq (r : ℝ) :
        PParabolic.FunctionSpaces.DirichletSpace.fluxDual (u + r • v) w =
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u + a • v).gradientLp x + (r-a) • v.gradientLp x))
            (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDual_apply]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u.gradientLp (r • v.gradientLp),
        Lp.coeFn_smul r v.gradientLp,
        Lp.coeFn_add u.gradientLp (a • v.gradientLp),
        Lp.coeFn_smul a v.gradientLp] with x hadd hsm hadd' hsm'
      rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_add, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul, hadd, Pi.add_apply, hsm,
        PParabolic.FunctionSpaces.DirichletSpace.gradientLp_add, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul, hadd', Pi.add_apply, hsm']
      simp only [Pi.smul_apply]
      congr 2
      module
    have hend : PParabolic.FunctionSpaces.DirichletSpace.fluxDual (u + a • v) w =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u+a • v).gradientLp x)) (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := rfl
    change Tendsto (fun k => PParabolic.FunctionSpaces.DirichletSpace.fluxDual (u + t k • v) w) atTop
      (𝓝 (PParabolic.FunctionSpaces.DirichletSpace.fluxDual (u + a • v) w))
    rw [hend]
    apply hlim.congr'
    filter_upwards [hs_eq] with k hk
    rw [hk]
    exact (heq (t k)).symm
  · intro u v
    change 0 ≤ PParabolic.FunctionSpaces.DirichletSpace.fluxDual u (u-v) - PParabolic.FunctionSpaces.DirichletSpace.fluxDual v (u-v)
    rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDual_apply, PParabolic.FunctionSpaces.DirichletSpace.fluxDual_apply,
      ← integral_sub (PParabolic.FunctionSpaces.DirichletSpace.integrable_flux_pairing hn ho hb p u (u-v))
        (PParabolic.FunctionSpaces.DirichletSpace.integrable_flux_pairing hn ho hb p v (u-v))]
    apply integral_nonneg_of_ae
    filter_upwards [Lp.coeFn_sub u.gradientLp v.gradientLp] with x hx
    rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub, hx, Pi.sub_apply, ← inner_sub_left]
    exact PParabolic.Equation.Internal.pFlux_monotone p _ _
  · intro u
    exact PParabolic.FunctionSpaces.DirichletSpace.integral_flux_self_eq_norm hn ho hb p u
  · let J := PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
    exact ⟨‖J‖, norm_nonneg J, fun f => J.le_opNorm f⟩

end Wiener.Evolution.Penalty
