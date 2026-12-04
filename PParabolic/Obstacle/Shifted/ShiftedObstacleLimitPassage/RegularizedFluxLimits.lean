/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Obstacle.Shifted.RemovingRegularization.FluxError
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

/-- The Lp class is the zero-regularization source shifted flux. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_shiftedFluxLp_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (a z : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Obstacle.Internal.shiftedFluxLp p a z =ᵐ[μ]
      fun y => PParabolic.Existence.Internal.shiftedFlux p 0 (fun x => a x) y (z y) := by
  unfold PParabolic.Obstacle.Internal.shiftedFluxLp
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + z)) (PParabolic.Equation.Internal.pFluxLp p a),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (a + z), PParabolic.Equation.Internal.coeFn_pFluxLp p a, Lp.coeFn_add a z]
    with y hsub hsum ha hadd
  simp only [Pi.sub_apply] at hsub
  simp only [Pi.add_apply] at hadd
  rw [hsub, hsum, ha, hadd]
  simp only [PParabolic.Existence.Internal.shiftedFlux, PParabolic.Equation.Internal.regularizedFlux_zero_parameter]

/-- The right gradient argument of the unregularized shifted flux is continuous
in the exact source Lp spaces. -/
private theorem c29_continuous_shiftedFluxLp_right {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (a : Lp (PParabolic.HilbertVec n) p.q μ) : Continuous (PParabolic.Obstacle.Internal.shiftedFluxLp p a) := by
  apply continuous_iff_seqContinuous.mpr
  intro zs z hzs
  exact (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p hn (fun _ => a) zs a z
    tendsto_const_nhds hzs).2

/-- The regularization error bound for a given flux class and its source representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_shifted_flux_error {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) (hn : 1 ≤ n)
    (a z : Lp (PParabolic.HilbertVec n) p.q μ) (δ : NNReal)
    (Fδ : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hFδ : Fδ =ᵐ[μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ (fun x => a x) y (z y)) :
    (∀ y, ‖PParabolic.Existence.Internal.shiftedFlux p δ (fun x => a x) y (z y) -
      PParabolic.Existence.Internal.shiftedFlux p 0 (fun x => a x) y (z y)‖ ≤
        2 * (2 : ℝ) ^ (2 - p.val) * (δ : ℝ) ^ (p.val - 1)) ∧
    ‖Fδ - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤
      2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ : ℝ) ^ (p.val - 1) := by
  let B := 2 * (2 : ℝ) ^ (2 - p.val) * (δ : ℝ) ^ (p.val - 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (y : α) : ‖PParabolic.Existence.Internal.shiftedFlux p δ (fun x => a x) y (z y) -
      PParabolic.Existence.Internal.shiftedFlux p 0 (fun x => a x) y (z y)‖ ≤ B := by
    have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_shifted_flux_parameter_error p hp hn
      (fun x => a x) (fun x => z x) y δ 0
    simpa only [NNReal.coe_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne', add_zero]
      using h
  have hconst : ‖Lp.const p.dual.q μ (1 : ℝ)‖ = μ.real Set.univ ^ (1 / p.conjugate) := by
    rw [Lp.norm_const' p.dual.q μ (1 : ℝ) p.dual.q_ne_zero p.dual.q_lt_top.ne,
      p.dual.q_toReal, norm_one, one_mul, p.dual_val]
  have hbound : ∀ᵐ y ∂μ,
      ‖(Fδ - PParabolic.Obstacle.Internal.shiftedFluxLp p a z) y‖ ≤ |B| * ‖Lp.const p.dual.q μ (1 : ℝ) y‖ := by
    filter_upwards [hFδ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_shiftedFluxLp_ae p a z,
      Lp.coeFn_sub Fδ (PParabolic.Obstacle.Internal.shiftedFluxLp p a z), Lp.coeFn_const p.dual.q μ (1 : ℝ)]
      with y hF hZ hsub hc
    simp only [Pi.sub_apply] at hsub
    simp only [Function.const_apply] at hc
    rw [hsub, hF, hZ, hc, norm_one, mul_one, abs_of_nonneg hB]
    exact hpoint y
  have hnorm : ‖Fδ - PParabolic.Obstacle.Internal.shiftedFluxLp p a z‖ ≤ |B| * ‖Lp.const p.dual.q μ (1 : ℝ)‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul hbound
  refine ⟨hpoint, ?_⟩
  calc
    _ ≤ |B| * ‖Lp.const p.dual.q μ (1 : ℝ)‖ := hnorm
    _ = 2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ : ℝ) ^ (p.val - 1) := by
      rw [abs_of_nonneg hB, hconst]
      dsimp only [B]
      ring

/-- The background error bound and flux convergence give the regularized shifted-flux limit along ANY parameter
filter. Thus full admissible-parameter limits, as well as source diagonals,
are preserved. The flux classes are the same given source objects throughout. -/
private theorem c29_regularized_shifted_flux_tendsto {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) (hn : 1 ≤ n) (l : Filter ι)
    (a : Lp (PParabolic.HilbertVec n) p.q μ)
    (z : ι → Lp (PParabolic.HilbertVec n) p.q μ) (z0 : Lp (PParabolic.HilbertVec n) p.q μ)
    (hz : Tendsto z l (𝓝 z0))
    (δ : ι → NNReal) (hδ : Tendsto δ l (𝓝 0))
    (Fδ : ι → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hFδ : ∀ i, Fδ i =ᵐ[μ] fun y => PParabolic.Existence.Internal.shiftedFlux p (δ i) (fun x => a x) y (z i y)) :
    (∀ i, Fδ i =ᵐ[μ] fun y => PParabolic.Existence.Internal.shiftedFlux p (δ i) (fun x => a x) y (z i y)) ∧
    (∀ i, ‖Fδ i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (z i)‖ ≤
      2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ i : ℝ) ^ (p.val - 1)) ∧
    Tendsto Fδ l (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a z0)) := by
  have hbound (i : ι) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_shifted_flux_error p hp hn a (z i) (δ i)
    (Fδ i) (hFδ i)).2
  have hzero : Tendsto (fun i => PParabolic.Obstacle.Internal.shiftedFluxLp p a (z i)) l (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a z0)) :=
    ((c29_continuous_shiftedFluxLp_right p hn a).tendsto z0).comp hz
  have hδreal : Tendsto (fun i => (δ i : ℝ)) l (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hδ
  have hpow := hδreal.rpow_const (Or.inr (sub_pos.mpr p.one_lt).le)
  have hsmall : Tendsto (fun i =>
      2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ i : ℝ) ^ (p.val - 1)) l (𝓝 0) := by
    simpa only [Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero] using
      hpow.const_mul (2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate))
  refine ⟨hFδ, hbound, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε1 := hsmall.eventually_lt_const (half_pos hε)
  have hε2 := hzero.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hε1, hε2] with i hi1 hi2
  calc
    dist (Fδ i) (PParabolic.Obstacle.Internal.shiftedFluxLp p a z0) ≤
        dist (Fδ i) (PParabolic.Obstacle.Internal.shiftedFluxLp p a (z i)) +
          dist (PParabolic.Obstacle.Internal.shiftedFluxLp p a (z i)) (PParabolic.Obstacle.Internal.shiftedFluxLp p a z0) := dist_triangle _ _ _
    _ ≤ 2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ i : ℝ) ^ (p.val - 1) + dist (PParabolic.Obstacle.Internal.shiftedFluxLp p a (z i)) (PParabolic.Obstacle.Internal.shiftedFluxLp p a z0) :=
      add_le_add (by simpa only [dist_eq_norm] using hbound i) (le_refl _)
    _ < ε := by
      have hi2' : dist (PParabolic.Obstacle.Internal.shiftedFluxLp p a (z i)) (PParabolic.Obstacle.Internal.shiftedFluxLp p a z0) < ε / 2 := hi2
      linarith only [hi1, hi2']

end Wiener.Resolutivity.Obstacle
end
