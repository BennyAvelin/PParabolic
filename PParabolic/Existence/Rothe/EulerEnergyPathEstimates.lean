/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerKnotEstimates
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Interpolation bounds and graph-energy budgets for one abstract evolution record. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

/-- A graph-energy estimate with budgets uniform over every penalty parameter
and time mesh for one evolution record. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceGraphEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ K B C : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ s : PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B,
        (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖s.u k.succ‖ ^ p.val) ≤
          C * ((d.T * (B + K)) / (d.c / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
  obtain ⟨K, B, hK, hB, hfamily⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAfterCoercivity d
  obtain ⟨C, hC, hpoint⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPowerControl d
  refine ⟨K, B, C, hK, hB, hC, ?_⟩
  intro epsilon he N hN
  obtain ⟨s⟩ := hfamily epsilon he N hN
  refine ⟨s, ?_⟩
  have htau : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hknots (j : Fin (N + 1)) :
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (s.u j)‖ ^ 2 ≤
        2 * (d.T * (B + K)) := by
    have h := s.knotBudget j
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf at h
    linarith only [h]
  have hW := PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedKnotPowerBound d N hN s.u
    (2 * (d.T * (B + K))) hknots
  have hG := PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedGradientBound d d.c (d.T * (B + K)) d.c_pos N hN s.u
    s.gradientBudget
  have hGraph := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPowerWeightedSum d C (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) htau N s.u hpoint
  exact hGraph.trans
    (mul_le_mul_of_nonneg_left (add_le_add hG hW) hC)

/-- If the initial knot is zero, the sum of both adjacent knot powers is
bounded by twice the sum over right knots. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAdjacentZeroKnots {E : Type*} [NormedAddCommGroup E]
    (p : PParabolic.Exponent) {N : ℕ} (u : Fin (N + 1) → E) (hu0 : u 0 = 0) :
    (∑ k : Fin N, (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val)) ≤
      2 * ∑ k : Fin N, ‖u k.succ‖ ^ p.val := by
  let f : Fin (N + 1) → ℝ := fun i => ‖u i‖ ^ p.val
  have hzero : f 0 = 0 := by simp [f, hu0, p.pos.ne']
  have hbal : (∑ k : Fin N, f k.castSucc) + f (Fin.last N) =
      f 0 + ∑ k : Fin N, f k.succ := by
    calc
      _ = ∑ i : Fin (N + 1), f i := (Fin.sum_univ_castSucc _).symm
      _ = _ := Fin.sum_univ_succ _
  have hleft : (∑ k : Fin N, f k.castSucc) ≤ ∑ k : Fin N, f k.succ := by
    rw [hzero] at hbal
    have hlast : 0 ≤ f (Fin.last N) := Real.rpow_nonneg (norm_nonneg _) _
    linarith only [hbal, hlast]
  change (∑ k : Fin N, (f k.castSucc + f k.succ)) ≤ 2 * ∑ k : Fin N, f k.succ
  rw [Finset.sum_add_distrib]
  linarith only [hleft]

/-- The `p`-power of the affine graph interpolant is bounded by the right
knots when its initial knot vanishes. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGraphAffineBoundByRightKnots {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu0 : u 0 = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  have htau : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphAffineConvexity d N hN u
  have hsum := PParabolic.Existence.Internal.Existence.Rothe.eulerAdjacentZeroKnots p u hu0
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (div_nonneg htau (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ ≤ _ := h
    _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 2 *
        (2 * ∑ k : Fin N, ‖u k.succ‖ ^ p.val) := hscaled
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The affine segment written as a base point plus an increment is the
usual convex combination of its endpoint values. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAffineAlgebra {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (theta : ℝ) :
    x + theta • (y - x) = (1 - theta) • x + theta • y := by
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- The piecewise affine Euler path is the graph inclusion of the continuous
affine profile on the time interval. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN t
  have hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val ≤
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val := by
    have h := hk.1.le
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, zero_add,
      PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero,
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau] using h
  have hr : (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    have h := hk.2
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_succ, zero_add,
      PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero,
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau] using h
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_cell d N hN u k t.val hk t.property.2,
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell d.T_pos hN u k _ hl hr]
  simp only [PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment, PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, zero_add,
    PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero,
    PParabolic.Existence.Internal.Existence.Rothe.eulerTau, map_add, map_smul]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerAffineAlgebra _ _ _

end Wiener.Existence.Rothe
end
