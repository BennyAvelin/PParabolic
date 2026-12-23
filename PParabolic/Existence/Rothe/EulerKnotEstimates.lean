/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerSpatialAbsorption
public import PParabolic.Existence.Rothe.EulerCellSolver
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform Euler energy budgets and graph power estimates for one evolution record. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

/-! A packaged Euler path with the cell and prefix estimates proved from the
scheme, physical-load, and background providers. -/
set_option linter.dupNamespace false in
structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N)
    (K B : ℝ) where
  u : Fin (N + 1) → d.V
  initial : u 0 = 0
  step : ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k
  cellBudget : ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d d.c N hN u k ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K
  knotBudget : ∀ j : Fin (N + 1), PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ d.T * (B + K)
  jumpBudget : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K)
  gradientBudget :
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d d.c N hN u k) ≤ d.T * (B + K)

private theorem eulerT23Production {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
      Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B) := by
  obtain ⟨K, hK, hload⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorptionCell d d.c d.c_pos
  obtain ⟨B, hB, hbackground⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerBackgroundCellBound d
  obtain ⟨u, hu0, hstep⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_exists_scheme d epsilon he N hN
  have hcell : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d d.c N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K := by
    intro k
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedCellEstimate d K epsilon he N hN u k (hstep k)
      (by simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad] using hload (u k.succ) N hN k)
  have hloadSeq : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
        ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K
            ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    intro k
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad] using hload (u k.succ) N hN k
  have hbudgets := PParabolic.Existence.Internal.Existence.Rothe.eulerSequenceBudgets d K B hK hB epsilon he N hN u hstep
    hloadSeq (fun k => hbackground N hN k) hu0
  exact ⟨K, B, hK, hB, ⟨⟨u, hu0, hstep, hcell, hbudgets.1,
    hbudgets.2.1, hbudgets.2.2⟩⟩⟩

set_option linter.dupNamespace false in
/-- Produce an actual Euler scheme and its common cell and prefix budgets by
combining the scheme, load, and coercivity-defect providers. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBudgetsFromProviders {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
      Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B) := by
  exact Wiener.Existence.Rothe.eulerT23Production d epsilon he N hN

set_option linter.dupNamespace false in
/-- The `p`-power of the affine graph interpolant is controlled by the
adjacent knot values. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGraphAffineConvexity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 2 *
        ∑ k : Fin N, (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
  have h := PParabolic.Existence.Internal.Evolution.integral_rpow_affineProfile_le_adjacent_sharp
    p d.T_pos hN u
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau] using h

set_option linter.dupNamespace false in
/-- The actual production sequence carries its cell estimate and its prefix
budgets, with all provider estimates discharged internally. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBudgetsForProductionSequence {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
      Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B) := by
  exact Wiener.Existence.Rothe.eulerT23Production d epsilon he N hN

set_option linter.dupNamespace false in
/-- One choice of source and background budgets works for every time mesh and
every positive penalty parameter for a fixed evolution record. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAfterCoercivity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B) := by
  obtain ⟨K, hK, hload⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorptionCell d d.c d.c_pos
  obtain ⟨B, hB, hbackground⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerBackgroundCellBound d
  refine ⟨K, B, hK, hB, ?_⟩
  intro epsilon he N hN
  obtain ⟨u, hu0, hstep⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_exists_scheme d epsilon he N hN
  have hloadSeq : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
        ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K
            ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    intro k
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad] using hload (u k.succ) N hN k
  have hbudgets := PParabolic.Existence.Internal.Existence.Rothe.eulerSequenceBudgets d K B hK hB epsilon he N hN u hstep
    hloadSeq (fun k => hbackground N hN k) hu0
  have hcell (k : Fin N) := PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedCellEstimate d K epsilon he N hN u k
    (hstep k) (by
      simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad] using hload (u k.succ) N hN k)
  exact ⟨⟨u, hu0, hstep, hcell, hbudgets.1, hbudgets.2.1, hbudgets.2.2⟩⟩

set_option linter.dupNamespace false in
/-- For fixed evolution data, all actual Euler schemes satisfy a uniform
cellwise energy inequality and the corresponding prefix bounds. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformControlledEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAfterCoercivity d

set_option linter.dupNamespace false in
/-- The source-energy bounds for one abstract record, with the record's
coercivity constants exposed for downstream graph estimates. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ cp Cp K B : ℝ, cp = d.c ∧ Cp = d.C ∧ 0 < cp ∧ 0 < Cp ∧
      0 ≤ K ∧ 0 ≤ B ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B) := by
  obtain ⟨K, B, hK, hB, hfamily⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAfterCoercivity d
  refine ⟨d.c, d.C, K, B, rfl, rfl, d.c_pos, d.C_pos, hK, hB, ?_⟩
  exact hfamily

set_option linter.dupNamespace false in
/-- A scalar power estimate for a sum of two nonnegative terms. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerRpowSum (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r :=
      Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

set_option linter.dupNamespace false in
/-- The graph power is controlled by the gradient and source components. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPowerControl {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V,
      ‖v‖ ^ p.val ≤ C * (‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ p.val) := by
  obtain ⟨A, hA, hgraph⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_graph_gradient_bound d
  let C : ℝ := (2 : ℝ) ^ p.val * max (A ^ p.val) 1
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (le_trans zero_le_one (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro v
  let g := ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖
  let h := ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖
  have hg : 0 ≤ g := norm_nonneg _
  have hh : 0 ≤ h := norm_nonneg _
  have hb : ‖v‖ ^ p.val ≤ (A * g + h) ^ p.val :=
    Real.rpow_le_rpow (norm_nonneg _) (hgraph v) p.pos.le
  have hs := PParabolic.Existence.Internal.Existence.Rothe.eulerRpowSum p.val (A * g) h p.pos (mul_nonneg hA.le hg) hh
  have hmul : (A * g) ^ p.val = A ^ p.val * g ^ p.val :=
    Real.mul_rpow hA.le hg
  rw [hmul] at hs
  have hleft := mul_le_mul_of_nonneg_right (le_max_left (A ^ p.val) 1)
    (Real.rpow_nonneg hg p.val)
  have hright := mul_le_mul_of_nonneg_right (le_max_right (A ^ p.val) 1)
    (Real.rpow_nonneg hh p.val)
  have hparts : A ^ p.val * g ^ p.val + h ^ p.val ≤
      max (A ^ p.val) 1 * (g ^ p.val + h ^ p.val) := by
    nlinarith only [hleft, hright]
  have htwo : 0 ≤ (2 : ℝ) ^ p.val := Real.rpow_nonneg (by norm_num) _
  have hscale := mul_le_mul_of_nonneg_left hparts htwo
  dsimp [C]
  calc
    _ ≤ (A * g + h) ^ p.val := hb
    _ ≤ (2 : ℝ) ^ p.val * (A ^ p.val * g ^ p.val + h ^ p.val) := hs
    _ ≤ (2 : ℝ) ^ p.val * (max (A ^ p.val) 1 * (g ^ p.val + h ^ p.val)) := hscale
    _ = _ := by ring

set_option linter.dupNamespace false in
/-- Summing a pointwise graph power estimate with a nonnegative weight. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPowerWeightedSum {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (C tau : ℝ) (htau : 0 ≤ tau)
    (N : ℕ) (u : Fin (N + 1) → d.V)
    (hpoint : ∀ v : d.V,
      ‖v‖ ^ p.val ≤ C * (‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ p.val)) :
    (∑ k : Fin N, tau * ‖u k.succ‖ ^ p.val) ≤
      C * ((∑ k : Fin N, tau * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) +
        ∑ k : Fin N, tau * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ p.val) := by
  have hs : (∑ k : Fin N, tau * ‖u k.succ‖ ^ p.val) ≤
      ∑ k : Fin N, tau * (C * (‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)‖ ^ p.val)) := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (hpoint (u k.succ)) htau
  calc
    _ ≤ _ := hs
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

set_option linter.dupNamespace false in
/-- Raising a square bound to a nonnegative real power. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPowerFromSquare (r x W : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hbound : x ^ 2 ≤ W) :
    x ^ r ≤ W ^ (r / 2) := by
  have hrdiv : 0 ≤ r / 2 := div_nonneg hr (by norm_num : (0 : ℝ) ≤ 2)
  have h := Real.rpow_le_rpow (sq_nonneg x) hbound hrdiv
  have he : (x ^ 2) ^ (r / 2) = x ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    ring
  rw [he] at h
  exact h

set_option linter.dupNamespace false in
/-- A uniform time-weighted bound on the source norm from its knot square
bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedKnotPowerBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (W : ℝ)
    (hbound : ∀ j : Fin (N + 1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖ ^ 2 ≤ W) :
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ)‖ ^ p.val) ≤ d.T * W ^ (p.val / 2) := by
  have htau : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hs : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ)‖ ^ p.val) ≤
      ∑ _k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * W ^ (p.val / 2) := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left
      (PParabolic.Existence.Internal.Existence.Rothe.eulerPowerFromSquare p.val _ W p.pos.le (norm_nonneg _) (hbound k.succ)) htau
  have hNτ : (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T := by
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp [PParabolic.Existence.Internal.Existence.Rothe.eulerTau]
    field_simp
  calc
    _ ≤ _ := hs
    _ = (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * W ^ (p.val / 2) := by simp [mul_assoc]
    _ = _ := by rw [hNτ]

set_option linter.dupNamespace false in
/-- The time-weighted gradient power is bounded by the accumulated coercive
gradient budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedGradientBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp W : ℝ) (hcp : 0 < cp)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hgrad : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ W) :
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
      W / (cp / 2) := by
  have ha : 0 < cp / 2 := by linarith
  apply (le_div_iff₀ ha).2
  calc
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) *
        (cp / 2) = ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      unfold PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell
      ring
    _ ≤ W := hgrad

set_option linter.dupNamespace false in
/-- The time-weighted graph power is controlled by the knot and gradient
energy budgets. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGraphWeightedBudget {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp W : ℝ)
    (hcp : 0 < cp) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V)
    (hknots : ∀ j : Fin (N + 1), PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ W)
    (hgrad : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
        C * (W / (cp / 2) + d.T * (2 * W) ^ (p.val / 2)) := by
  obtain ⟨C, hC, hpoint⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPowerControl d
  have htau : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hk (j : Fin (N + 1)) :
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖ ^ 2 ≤
        2 * W := by
    have h := hknots j
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf at h
    linarith only [h]
  have hh := PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedKnotPowerBound d N hN u (2 * W) hk
  have hg := PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedGradientBound d cp W hcp N hN u hgrad
  have hs := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPowerWeightedSum d C (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) htau N u hpoint
  exact ⟨C, hC,
    hs.trans (mul_le_mul_of_nonneg_left (add_le_add hg hh) hC)⟩

end Wiener.Existence.Rothe
end
