/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Carrier-independent regularization error for the shifted flux. -/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The regularization error bound controls the difference of two shifted fluxes
at arbitrary source points,
with the same background and gradient argument. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_shifted_flux_parameter_error {α : Type*} {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) (hn : 1 ≤ n)
    (a z : α → PParabolic.HilbertVec n) (y : α) (δ σ : NNReal) :
    ‖PParabolic.Existence.Internal.shiftedFlux p δ a y (z y) - PParabolic.Existence.Internal.shiftedFlux p σ a y (z y)‖ ≤
      2 * (2 : ℝ) ^ (2 - p.val) *
        ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) := by
  let C : ℝ := (2 : ℝ) ^ (2 - p.val)
  have hδ (x : PParabolic.HilbertVec n) :
      ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x‖ ≤ C * (δ : ℝ) ^ (p.val - 1) := by
    simpa only [C] using
      (PParabolic.Equation.Internal.singular_uniform_regularization p hp hn δ).1 x
  have hσ (x : PParabolic.HilbertVec n) :
      ‖PParabolic.Equation.Internal.regularizedFlux p σ x - PParabolic.Equation.pFlux p x‖ ≤ C * (σ : ℝ) ^ (p.val - 1) := by
    simpa only [C] using
      (PParabolic.Equation.Internal.singular_uniform_regularization p hp hn σ).1 x
  have hpair (x : PParabolic.HilbertVec n) :
      ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.Internal.regularizedFlux p σ x‖ ≤
        C * ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) := by
    calc
      ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.Internal.regularizedFlux p σ x‖ =
          ‖(PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x) -
            (PParabolic.Equation.Internal.regularizedFlux p σ x - PParabolic.Equation.pFlux p x)‖ := by congr 1; abel
      _ ≤ ‖PParabolic.Equation.Internal.regularizedFlux p δ x - PParabolic.Equation.pFlux p x‖ +
          ‖PParabolic.Equation.Internal.regularizedFlux p σ x - PParabolic.Equation.pFlux p x‖ := norm_sub_le _ _
      _ ≤ C * (δ : ℝ) ^ (p.val - 1) + C * (σ : ℝ) ^ (p.val - 1) :=
        add_le_add (hδ x) (hσ x)
      _ = C * ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) := by ring
  change ‖(PParabolic.Equation.Internal.regularizedFlux p δ (a y + z y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y)) -
      (PParabolic.Equation.Internal.regularizedFlux p σ (a y + z y) - PParabolic.Equation.Internal.regularizedFlux p σ (a y))‖ ≤ _
  calc
    _ = ‖(PParabolic.Equation.Internal.regularizedFlux p δ (a y + z y) - PParabolic.Equation.Internal.regularizedFlux p σ (a y + z y)) -
        (PParabolic.Equation.Internal.regularizedFlux p δ (a y) - PParabolic.Equation.Internal.regularizedFlux p σ (a y))‖ := by congr 1; abel
    _ ≤ ‖PParabolic.Equation.Internal.regularizedFlux p δ (a y + z y) - PParabolic.Equation.Internal.regularizedFlux p σ (a y + z y)‖ +
        ‖PParabolic.Equation.Internal.regularizedFlux p δ (a y) - PParabolic.Equation.Internal.regularizedFlux p σ (a y)‖ := norm_sub_le _ _
    _ ≤ C * ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) +
        C * ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) :=
      add_le_add (hpair (a y + z y)) (hpair (a y))
    _ = 2 * (2 : ℝ) ^ (2 - p.val) *
        ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) := by
      dsimp [C]
      ring

/-- The regularized flux estimate gives the shifted-error bound in the
dual product space, for any given joint gradient map and its actual error class. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_shifted_error_field_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (δ σ : NNReal)
    (E : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hE : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      E y = PParabolic.Existence.Internal.shiftedFlux p δ d.aExtension y (G y) -
        PParabolic.Existence.Internal.shiftedFlux p σ d.aExtension y (G y)) :
    (∀ y, ‖PParabolic.Existence.Internal.shiftedFlux p δ d.aExtension y (G y) -
      PParabolic.Existence.Internal.shiftedFlux p σ d.aExtension y (G y)‖ ≤
        2 * (2 : ℝ) ^ (2 - p.val) *
          ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1))) ∧
    ‖E‖ ≤ 2 * (2 : ℝ) ^ (2 - p.val) *
      ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) *
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.conjugate) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let B : ℝ := 2 * (2 : ℝ) ^ (2 - p.val) *
    ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1))
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hpoint (y : PParabolic.Space n × ℝ) :
      ‖PParabolic.Existence.Internal.shiftedFlux p δ d.aExtension y (G y) -
        PParabolic.Existence.Internal.shiftedFlux p σ d.aExtension y (G y)‖ ≤ B := by
    simpa only [B] using PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_shifted_flux_parameter_error p hp d.dimension_pos
      d.aExtension (fun y => G y) y δ σ
  have hconst : ‖Lp.const p.dual.q μ (1 : ℝ)‖ =
      μ.real Set.univ ^ (1 / p.conjugate) := by
    rw [Lp.norm_const' p.dual.q μ (1 : ℝ)
      p.dual.q_ne_zero p.dual.q_lt_top.ne,
      p.dual.q_toReal, norm_one, one_mul, p.dual_val]
  have hpointLp : ∀ᵐ y ∂μ,
      ‖E y‖ ≤ |B| * ‖Lp.const p.dual.q μ (1 : ℝ) y‖ := by
    filter_upwards [hE, Lp.coeFn_const p.dual.q μ (1 : ℝ)] with y hy hc
    change Lp.const p.dual.q μ (1 : ℝ) y = 1 at hc
    change E y = _ at hy
    rw [hy, hc]
    rw [norm_one, mul_one, abs_of_nonneg hB]
    exact hpoint y
  have hnorm : ‖E‖ ≤ |B| * ‖Lp.const p.dual.q μ (1 : ℝ)‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul hpointLp
  refine ⟨?_, ?_⟩
  · intro y
    simpa only [B] using hpoint y
  · calc
      ‖E‖ ≤ |B| * ‖Lp.const p.dual.q μ (1 : ℝ)‖ := hnorm
      _ = 2 * (2 : ℝ) ^ (2 - p.val) *
          ((δ : ℝ) ^ (p.val - 1) + (σ : ℝ) ^ (p.val - 1)) *
          μ.real Set.univ ^ (1 / p.conjugate) := by
        rw [abs_of_nonneg hB, hconst]

end Wiener.Resolutivity.Obstacle
end
