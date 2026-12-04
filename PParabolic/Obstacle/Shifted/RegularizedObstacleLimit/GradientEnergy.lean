/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_gradient_energy_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (gradSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hWG : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (gradSeq k)) atTop (𝓝 (L grad)))
    (hWX : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (xiSeq k)) atTop (𝓝 (L xi))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k,
      ‖∫ y, inner ℝ (xiSeq k y) (gradSeq k y-grad y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d‖ ≤ B := by
  obtain ⟨Cg, hCg, hGk⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded gradSeq grad hWG
  obtain ⟨Cx, hCx, hXk⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded xiSeq xi hWX
  let F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →L[ℝ] ℝ := PParabolic.Analysis.Internal.fluxLpPairing p
  refine ⟨(‖F‖ * Cx) * (Cg+‖grad‖),
    mul_nonneg (mul_nonneg (norm_nonneg F) hCx) (add_nonneg hCg (norm_nonneg grad)), ?_⟩
  intro k
  have hPair : (∫ y, inner ℝ (xiSeq k y) (gradSeq k y-grad y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      F (xiSeq k) (gradSeq k-grad) := by
    calc
      _ = ∫ y, inner ℝ (xiSeq k y) ((gradSeq k-grad) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (gradSeq k) grad] with y hy
        exact congrArg (inner ℝ (xiSeq k y)) hy.symm
      _ = _ := (PParabolic.Analysis.Internal.fluxLpPairing_apply p _ _).symm
  have hg : ‖gradSeq k-grad‖ ≤ Cg+‖grad‖ :=
    (norm_sub_le _ _).trans (add_le_add (hGk k) le_rfl)
  have hx : ‖F (xiSeq k)‖ ≤ ‖F‖ * Cx :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hXk k) (norm_nonneg _))
  exact (le_of_eq (congrArg norm hPair)).trans
    (((F (xiSeq k)).le_opNorm _).trans
      (mul_le_mul hx hg (norm_nonneg _) (mul_nonneg (norm_nonneg F) hCx)))

end Wiener.Resolutivity.Obstacle
end
