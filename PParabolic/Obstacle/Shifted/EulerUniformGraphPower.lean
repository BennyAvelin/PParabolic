/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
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
open scoped ENNReal
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphPowerNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphPowerNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

private theorem eulerRpowSum (r a b : ℝ) (hr : 0 < r)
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
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

/-- The mixed graph power is bounded using one domain-dependent constant. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphPowerControl {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      ∀ v : d.V, ‖v‖ ^ p.val ≤ C * (‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ p.val) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hb : Bornology.IsBounded (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataDomain_eq_translate_ball]
    exact (LipschitzWith.mk_one (fun x y : PParabolic.Space n => by simp)).isBounded_image
      (PParabolic.Analysis.isBounded_euclideanBall radius)
  obtain ⟨A, hA, hgraph0⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound p
    (D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen center radius) hb
  let C : ℝ := (2 : ℝ) ^ p.val * max ((A + 1) ^ p.val) 1
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_trans zero_le_one (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro d hc hr
  subst center
  subst radius
  have hgraph : ∀ v : d.V, ‖v‖ ≤ (A + 1) * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by
    intro v
    have hv := hgraph0 v.val.fst
    have hgrad : 0 ≤ ‖v.val.fst.val.snd‖ := norm_nonneg _
    have hvnorm : ‖v‖ = ‖v.val.fst‖ + ‖v.val.snd‖ :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
    change ‖v‖ ≤ (A + 1) * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖
    calc
      _ = ‖v.val.fst‖ + ‖v.val.snd‖ := hvnorm
      _ ≤ A * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := add_le_add hv le_rfl
      _ ≤ (A + 1) * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := by nlinarith only [hgrad]
  have hA : 0 < A + 1 := by linarith
  let A := A + 1
  intro v
  let g := ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖
  let h := ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖
  have hg : 0 ≤ g := norm_nonneg _
  have hh : 0 ≤ h := norm_nonneg _
  have hb : ‖v‖ ^ p.val ≤ (A*g+h) ^ p.val :=
    Real.rpow_le_rpow (norm_nonneg _) (hgraph v) p.pos.le
  have hs := Wiener.Resolutivity.Obstacle.eulerRpowSum p.val (A*g) h p.pos (mul_nonneg hA.le hg) hh
  have hmul : (A*g) ^ p.val = A ^ p.val * g ^ p.val := Real.mul_rpow hA.le hg
  rw [hmul] at hs
  have hmax0 : 0 ≤ max (A ^ p.val) 1 := le_trans zero_le_one (le_max_right _ _)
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
    _ ≤ (A*g+h) ^ p.val := hb
    _ ≤ (2 : ℝ) ^ p.val * (A ^ p.val * g ^ p.val + h ^ p.val) := hs
    _ ≤ (2 : ℝ) ^ p.val * (max (A ^ p.val) 1 * (g ^ p.val + h ^ p.val)) := hscale
    _ = _ := by ring


end Wiener.Resolutivity.Obstacle
end
