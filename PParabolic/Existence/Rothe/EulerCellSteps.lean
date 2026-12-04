/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellOperator
public import PParabolic.Analysis.Monotone.Surjectivity
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Coercivity estimates for the generic source Euler operator. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- The graph space of the evolution domain is reflexive and separable. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ d.V) ∧
    Nonempty (TopologicalSpace.SeparableSpace d.V) := by
  have h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
  exact ⟨h.2.2.1, ⟨h.2.1⟩⟩

/-- Solve one abstract stationary step once its averaged nonlinear part has the
usual continuity, monotonicity, boundedness-on-balls and coercivity properties.
In Euler applications, `L` is the scaled pivot and `B` is the cell average of
the penalized operator. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_stationary_with_pivot {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (L : V →L[ℝ] StrongDual ℝ V) (B : V → StrongDual ℝ V)
    (hL : ∀ v, 0 ≤ L v v)
    (hmono : ∀ v w, 0 ≤ (B v - B w) (v-w))
    (hcont : Continuous B)
    (hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖B v‖ ≤ C)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : V, R ≤ ‖v‖ →
      M ≤ ((L v + B v) v) / ‖v‖) :
    ∀ f : StrongDual ℝ V, ∃ v : V, L v + B v = f := by
  apply PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_monotone_solution href (fun v => L v + B v)
  · intro v w
    have h1 := hL (v-w)
    have h2 := hmono v w
    have hLdiff : L v - L w = L (v-w) := (L.map_sub v w).symm
    have heq : (L v + B v - (L w + B w)) (v-w) =
        L (v-w) (v-w) + (B v - B w) (v-w) := by
      rw [show L v + B v - (L w + B w) = (L v - L w) + (B v - B w) by abel,
        hLdiff, add_apply]
    rw [heq]
    linarith only [h1, h2]
  · exact L.continuous.add hcont
  · intro R hR
    obtain ⟨C, hC⟩ := hbounded R hR
    refine ⟨‖L‖ * R + C, ?_⟩
    intro v hv
    calc
      ‖L v + B v‖ ≤ ‖L v‖ + ‖B v‖ := norm_add_le _ _
      _ ≤ ‖L‖ * R + C := add_le_add
        ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))) (hC v hv)
  · exact hcoercive

/-- Almost everywhere, structural coercivity absorbs the capped penalty's
negative contribution. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_pointwise_lower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
      d.c * ‖z‖ ^ p.val - d.C * d.B - d.coefficient (x,t) * |a| ≤
        inner ℝ (PParabolic.RotheData.fullF d (x,t) z) z +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient (x,t) s * a := by
  rcases ht with ⟨_, _, _, _, _, _, _, hcoercive⟩
  filter_upwards [hcoercive] with x hx
  intro z s a
  have hcoef : 0 ≤ d.coefficient (x,t) := d.coefficient_nonneg (x,t)
  have hpen := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_bounds (epsilon := epsilon)
    (h := d.coefficient (x,t)) (s := s) he hcoef
  have hβ : -d.coefficient (x,t) * |a| ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient (x,t) s * a := by
    have habs := abs_le.mpr ⟨hpen.1, by linarith [hpen.2, hcoef]⟩
    have hprod : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient (x,t) s * a| ≤
        d.coefficient (x,t) * |a| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right habs (abs_nonneg a)
    simpa only [neg_mul] using neg_le_of_abs_le hprod
  have hco := hx z
  nlinarith [hβ]

end Wiener.Existence.Rothe
end
