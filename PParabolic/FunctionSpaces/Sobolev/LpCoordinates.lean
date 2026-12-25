/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Finite-coordinate convergence in the actual Euclidean-valued Lp carrier. -/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
namespace Wiener
end Wiener


/-! Coordinatewise Lp convergence and the Euclidean vector norm. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- The Euclidean norm is bounded by the sum of coordinate absolute values. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.hilbertVec_norm_le_sum {n : ℕ} (v : PParabolic.HilbertVec n) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have hv : v = ∑ i : Fin n, PiLp.single (β := fun _ : Fin n => ℝ) 2 i (v i) := by
    apply PiLp.ext
    intro j
    change v j = (PParabolic.FunctionSpaces.Internal.sobolevCoordinate j) (∑ i : Fin n, PiLp.single (β := fun _ : Fin n => ℝ) 2 i (v i))
    rw [map_sum]
    simp only [PParabolic.FunctionSpaces.Internal.sobolevCoordinate, PiLp.proj_apply, PiLp.single_apply]
    simp
  calc
    ‖v‖ = ‖∑ i : Fin n, PiLp.single (β := fun _ : Fin n => ℝ) 2 i (v i)‖ := congrArg norm hv
    _ ≤ ∑ i : Fin n, ‖PiLp.single (β := fun _ : Fin n => ℝ) 2 i (v i)‖ := norm_sum_le _ _
    _ = _ := by simp only [PiLp.norm_single]

/-- Euclidean Lp errors are controlled by the finite sum of scalar coordinate errors. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.eLpNorm_hilbertVec_le_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) {F : α → PParabolic.HilbertVec n} (hF : AEStronglyMeasurable F μ) :
    eLpNorm F p.q μ ≤ ∑ i : Fin n, eLpNorm (fun x => F x i) p.q μ := by
  have hsum : (fun x => ∑ i : Fin n, ‖F x i‖) = ∑ i : Fin n, (fun x => ‖F x i‖) := by
    funext x
    rw [Finset.sum_apply]
  calc
    eLpNorm F p.q μ ≤ eLpNorm (fun x => ∑ i : Fin n, ‖F x i‖) p.q μ :=
      eLpNorm_mono hF (fun x => (PParabolic.FunctionSpaces.Internal.hilbertVec_norm_le_sum (F x)).trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))).symm)
    _ ≤ ∑ i : Fin n, eLpNorm (fun x => ‖F x i‖) p.q μ := by
      rw [hsum]
      exact eLpNorm_sum_le (inferInstance : Fact (1 ≤ p.q)).out
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact eLpNorm_norm _ ((PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).continuous.comp_aestronglyMeasurable hF)

/-- Coordinate errors tending to zero force the actual Euclidean vector error to zero. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {F : ℕ → α → PParabolic.HilbertVec n}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ)
    (hcoord : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm (fun x => F k x i) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) p.q μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k => ∑ i : Fin n, eLpNorm (fun x => F k x i) p.q μ)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun k => PParabolic.FunctionSpaces.Internal.eLpNorm_hilbertVec_le_sum p (hF k))

end Wiener
