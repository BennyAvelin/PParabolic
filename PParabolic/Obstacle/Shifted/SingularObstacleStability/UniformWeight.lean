/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Regularity.Resolutivity.Flux.WeightedHolder
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.SingularObstacleStability.SingularStabilityInputs
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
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

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RN196dUniformXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RN196dUniformXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private def c22C20Terminal {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (Cp : ℝ) : Prop :=
  (∫ y, ‖G u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖d.aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (d.delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)

private def c22C20TerminalChanged {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (Cp : ℝ) : Prop :=
  (∫ y, ‖G u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖b y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (σ : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)

private def c22WeightK {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (Cp B : ℝ) : ℝ :=
  1 + (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.val) + 2 * B +
    2 * (Cp * (B ^ p.val + (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) ^ (1 / p.val)

private def c22WeightBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (Cp B : ℝ) : Prop :=
  (eLpNorm (fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ +
    ‖d.aExtension y + G u2 y‖) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤
    c22WeightK d Cp B

private theorem c22_weight_from_terminal_energy {n : ℕ} {p : PParabolic.Exponent}
    (hp : p.val ≤ 2) (Cp : ℝ) (hCp : 0 ≤ Cp) (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hbmem : MemLp b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (σ : NNReal) (hσ : σ ≤ 1)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
      (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B)
    (hEnergy1 : c22C20Terminal d G u1 Cp)
    (hEnergy2 : c22C20TerminalChanged d b σ G u2 Cp) : c22WeightBound d G u1 u2 Cp B := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
    infer_instance
  have hδ : d.delta ≤ 1 := by
    have h := d.delta_range
    rw [if_pos hp] at h
    exact h.2
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d
  have hg1 : MemLp (fun y => G u1 y) p.q μ := Lp.memLp (G u1)
  have hg2 : MemLp (fun y => G u2 y) p.q μ := Lp.memLp (G u2)
  obtain ⟨K, hKeq, _hK, hbound⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_uniform_from_energy (μ := μ)
    p Cp d.T ‖d.q‖ B hCp d.T_pos.le hB0
  unfold c22C20Terminal at hEnergy1
  unfold c22C20TerminalChanged at hEnergy2
  have hweight := hbound d.delta σ hδ hσ d.aExtension b (G u1) (G u2)
    ha hbmem hg1 hg2 hB hEnergy1 hEnergy2
  unfold c22WeightBound
  exact hweight.trans_eq hKeq

private theorem c22_weight_k_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Cp B m T Q : ℝ) (hmass : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m)
    (htime : d.T = T) (hq : ‖d.q‖ = Q) :
    c22WeightK d Cp B =
      1 + m ^ (1 / p.val) + 2 * B + 2 * (Cp * (B ^ p.val + m + T * Q ^ 2 * m)) ^ (1 / p.val) := by
  unfold c22WeightK
  rw [hmass, hq, htime]

private theorem c22_weight_transfer {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (Cp B K : ℝ) (h : c22WeightBound d G u1 u2 Cp B)
    (heq : c22WeightK d Cp B = K) :
    (eLpNorm (fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ +
      ‖d.aExtension y + G u2 y‖) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K := by
  unfold c22WeightBound at h
  exact h.trans_eq heq

/-- Uniform singular-weight estimate for a pair of terminal energy bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_uniform_weight_of_terminal_energy {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (Cp m T Q B : ℝ) (hCp : 0 ≤ Cp) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
      ∀ (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), MemLp b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      ∀ (σ : NNReal), σ ≤ 1 →
      ∀ (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
        (u1 u2 : d.X),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      (∫ y, ‖G u1 y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
        Cp * ((∫ y, ‖d.aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          (d.delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
          d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) →
      (∫ y, ‖G u2 y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
        Cp * ((∫ y, ‖b y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          (σ : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
          d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) →
      (eLpNorm (fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ +
        ‖d.aExtension y + G u2 y‖) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K := by
  let R : ℝ := Cp * (B ^ p.val + m + T * Q ^ 2 * m)
  let K : ℝ := 1 + m ^ (1 / p.val) + 2 * B + 2 * R ^ (1 / p.val)
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    have hmroot := Real.rpow_nonneg hm (1 / p.val)
    have hRroot := Real.rpow_nonneg hR (1 / p.val)
    linarith only [hmroot, hRroot, hB0]
  refine ⟨K, hK, ?_⟩
  intro d hmass htime hq b hbmem σ hσ G u1 u2 hB h1 h2
  have he1 : Wiener.Resolutivity.Obstacle.c22C20Terminal d G u1 Cp := h1
  have he2 : Wiener.Resolutivity.Obstacle.c22C20TerminalChanged d b σ G u2 Cp := h2
  have hweight := Wiener.Resolutivity.Obstacle.c22_weight_from_terminal_energy hp Cp hCp d b hbmem σ hσ G
    u1 u2 B hB0 hB he1 he2
  have heq : Wiener.Resolutivity.Obstacle.c22WeightK d Cp B = K := Wiener.Resolutivity.Obstacle.c22_weight_k_eq d Cp B m T Q hmass htime hq
  exact Wiener.Resolutivity.Obstacle.c22_weight_transfer d G u1 u2 Cp B K hweight heq

end Wiener.Resolutivity.Obstacle

end
