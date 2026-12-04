/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Wiener.Necessity
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.growthLambda (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * (p-2)+p
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.growthNu (n : ℕ) (p : ℝ) : ℝ := PParabolic.Capacity.Internal.Necessity.growthLambda n p / (p-2)
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.growthDelta (p : ℝ) : ℝ := 1/(p-2)
/-- The possibly infinite origin-centered growth norm; no finiteness assertion. -/
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.originGrowthNorm {n : ℕ} (p : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ≥0) (t : ℝ) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // 0 < R}, ENNReal.ofReal (R.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p)) *
    ∫⁻ x in PParabolic.euclideanBall R.val, (u (x,t) : ℝ≥0∞)
theorem _root_.PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm (n : ℕ) (p : ℝ) (hp : 2 < p) :
    PParabolic.Capacity.Internal.Necessity.growthNu n p = (n : ℝ)+p/(p-2) ∧
    PParabolic.Capacity.Internal.Necessity.growthNu n p * (p-2) = PParabolic.Capacity.Internal.Necessity.growthLambda n p ∧
    PParabolic.Capacity.Internal.Necessity.growthNu n p * (1+(p-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p) = PParabolic.Capacity.Internal.Necessity.growthNu n p+1 ∧
    PParabolic.Capacity.Internal.Necessity.growthDelta p = 1/(p-2) ∧
    (∀ (u : PParabolic.Space n × ℝ → ℝ≥0) (t : ℝ), PParabolic.Capacity.Internal.Necessity.originGrowthNorm p u t =
      ⨆ R : {R : ℝ // 0 < R}, ENNReal.ofReal (R.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p)) *
        ∫⁻ x in PParabolic.euclideanBall R.val, (u (x,t) : ℝ≥0∞)) := by
  have hne : p-2 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hlam : PParabolic.Capacity.Internal.Necessity.growthLambda n p ≠ 0 := by
    apply ne_of_gt
    dsimp only [PParabolic.Capacity.Internal.Necessity.growthLambda]
    positivity
  refine ⟨?_, ?_, ?_, rfl, fun _ _ => rfl⟩
  · dsimp only [PParabolic.Capacity.Internal.Necessity.growthNu, PParabolic.Capacity.Internal.Necessity.growthLambda]; field_simp
  · exact div_mul_cancel₀ _ hne
  · dsimp only [PParabolic.Capacity.Internal.Necessity.growthNu]; field_simp
end Wiener.Necessity
