/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Regularity.Resolutivity.Flux.WeightedHolder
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RN196cWrapperXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RN196cWrapperXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private def c22C21Source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : Prop :=
  let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => G u1 y - G u2 y
  let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y) -
      PParabolic.Existence.Internal.shiftedFlux p σ b y (G u2 y)
  let ν : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → Measure (PParabolic.Space n × ℝ) :=
    fun t => (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val)
  ∀ t, (1 / 2 : ℝ) * ‖U1 t - U2 t‖ ^ 2 +
    (∫ y, inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + G u1 y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + G u2 y)) (D y) ∂ν t) ≤
    ∫ y, ‖E y‖ * ‖D y‖ ∂ν t

private def c22SourceOutcomeCore {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (K C : ℝ) : Prop :=
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => G u1 y - G u2 y
  let S : PParabolic.Space n × ℝ → ℝ := fun y =>
    (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ + ‖d.aExtension y + G u2 y‖
  let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y) -
      PParabolic.Existence.Internal.shiftedFlux p σ b y (G u2 y)
  let I : ℝ := ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ
  let cp : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
  let e : ℝ := (eLpNorm E p.dual.q μ).toReal
  let z : ℝ := (eLpNorm D p.q μ).toReal
  MemLp S p.q μ ∧ (∀ᵐ y ∂μ, ‖D y‖ ≤ S y) ∧
  Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)) μ ∧
  (eLpNorm S p.q μ).toReal ≤ K ∧ 0 ≤ I ∧ 0 < cp ∧ cp * I ≤ e * z ∧
  z ^ 2 ≤ K ^ (2 - p.val) * I ∧
  (z = 0 → z ≤ cp⁻¹ * K ^ (2 - p.val) * e) ∧
  z ≤ cp⁻¹ * K ^ (2 - p.val) * e ∧
  (∀ t, (1 / 2 : ℝ) * ‖U1 t - U2 t‖ ^ 2 ≤ e * z) ∧
  (p.val = 2 → K ^ (2 - p.val) = 1 ∧ ∀ y, S y ^ (2 - p.val) = 1 ∧
    PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) = ‖D y‖ ^ 2) ∧
  sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) + z ^ 2 ≤ C * e ^ 2

private def c22SourceOutcome {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (K C : ℝ) : Prop :=
  (fun y => G u1 y - G u2 y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2) ∧
    c22SourceOutcomeCore d b σ G u1 u2 U1 U2 K C

private theorem c22_outcome_core_of_weight {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContinuousOn b (closure d.Q)) (σ : NNReal)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (K : ℝ) (hK : 0 < K)
    (hWeight : (eLpNorm (fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ +
      ‖d.aExtension y + G u2 y‖) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K)
    (hC21 : c22C21Source d b σ G u1 u2 U1 U2) :
    c22SourceOutcomeCore d b σ G u1 u2 U1 U2 K
      (2 * (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) +
        (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) ^ 2) := by
  unfold c22SourceOutcomeCore
  intro μ D S E I cp e z
  let ν : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → Measure (PParabolic.Space n × ℝ) :=
    fun t => (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
    infer_instance
  have hδ : 0 < d.delta := by
    have h := d.delta_range
    rw [if_pos hp] at h
    exact h.1
  have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => (d.delta : ℝ)) p.q μ := memLp_const _
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d
  have hbmem := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp d b hb
  have hg1 : MemLp (fun y => G u1 y) p.q μ := Lp.memLp (G u1)
  have hg2 : MemLp (fun y => G u2 y) p.q μ := Lp.memLp (G u2)
  have hF1 := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta
    (fun h => False.elim ((not_lt_of_ge hp) h)) d.aExtension (G u2) ha hg2 0 0).1
  have hF2 := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p σ
    (fun h => False.elim ((not_lt_of_ge hp) h)) b (G u2) hbmem hg2 0 0).1
  have hE : MemLp E p.dual.q μ := hF1.sub hF2
  have hν : ∀ t, ν t ≤ μ := by
    intro t
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1, lt_of_lt_of_le hs.2 t.property.2⟩
  have hT : ν (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) = μ := rfl
  unfold c22C21Source at hC21
  have hcore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_stability_from_weight_and_comparison p hp d.dimension_pos d.delta
    hδ hconst d.aExtension (G u1) (G u2) E ha hg1 hg2 hE K hK hWeight
    ν hν (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) hT
    (fun t => ‖U1 t - U2 t‖) hC21
  obtain ⟨Sbar, _hmeas, hae, hdom, hS, _hbar, _hnorm, _hDpow, _hSpow,
      _hbarpow, hI, _hIbar, _hint⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_core p hp (d.delta : ℝ)
    d.delta.coe_nonneg hconst d.aExtension ha (G u1) (G u2) hg1 hg2
  have hdomS : ∀ᵐ y ∂μ, ‖D y‖ ≤ S y := by
    filter_upwards [hdom, hae] with y hy heq
    change ‖D y‖ ≤ Sbar y at hy
    change S y = Sbar y at heq
    rw [heq]
    exact hy
  have hI0 : 0 ≤ I := by
    apply integral_nonneg
    intro y
    change 0 ≤ ‖D y‖ ^ (2 : ℝ) / (max (S y) 0) ^ (2 - p.val)
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)
  rcases hcore with ⟨hcp, hcoercive, hweighted, hzero, hgrad, htime, hp2, hfinal⟩
  refine ⟨hS, hdomS, hI, hWeight, hI0, hcp, hcoercive, hweighted,
    hzero, hgrad, htime, ?_, hfinal⟩
  intro h2
  refine ⟨hp2 h2, ?_⟩
  intro y
  constructor
  · rw [h2, sub_self, Real.rpow_zero]
  · rw [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_two p h2, Real.rpow_two]

private theorem c22_outcome_of_weight {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContinuousOn b (closure d.Q)) (σ : NNReal)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (K : ℝ) (hK : 0 < K)
    (hWeight : (eLpNorm (fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ +
      ‖d.aExtension y + G u2 y‖) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K)
    (hC21 : c22C21Source d b σ G u1 u2 U1 U2) :
    c22SourceOutcome d b σ G u1 u2 U1 U2 K
      (2 * (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) +
        (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) ^ 2) := by
  refine ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_gradient_of_difference p G u1 u2, ?_⟩
  exact c22_outcome_core_of_weight d hp b hb σ G u1 u2 U1 U2 K hK hWeight hC21

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_analysis_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContinuousOn b (closure d.Q)) (σ : NNReal)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 : d.X) (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (K : ℝ) (hK : 0 < K)
    (hWeight : (eLpNorm (fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ +
      ‖d.aExtension y + G u2 y‖) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K) :
  let C21 : Prop :=
    let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => G u1 y - G u2 y
    let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y) -
        PParabolic.Existence.Internal.shiftedFlux p σ b y (G u2 y)
    let ν : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → Measure (PParabolic.Space n × ℝ) :=
      fun t => (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val)
    ∀ t, (1 / 2 : ℝ) * ‖U1 t - U2 t‖ ^ 2 +
      (∫ y, inner ℝ
        (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + G u1 y) -
          PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + G u2 y)) (D y) ∂ν t) ≤
      ∫ y, ‖E y‖ * ‖D y‖ ∂ν t
  C21 →
  (fun y => G u1 y - G u2 y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2) ∧
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => G u1 y - G u2 y
  let S : PParabolic.Space n × ℝ → ℝ := fun y =>
    (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ + ‖d.aExtension y + G u2 y‖
  let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y) -
      PParabolic.Existence.Internal.shiftedFlux p σ b y (G u2 y)
  let I : ℝ := ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ
  let cp : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
  let e : ℝ := (eLpNorm E p.dual.q μ).toReal
  let z : ℝ := (eLpNorm D p.q μ).toReal
  MemLp S p.q μ ∧ (∀ᵐ y ∂μ, ‖D y‖ ≤ S y) ∧
  Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)) μ ∧
  (eLpNorm S p.q μ).toReal ≤ K ∧ 0 ≤ I ∧ 0 < cp ∧ cp * I ≤ e * z ∧
  z ^ 2 ≤ K ^ (2 - p.val) * I ∧
  (z = 0 → z ≤ cp⁻¹ * K ^ (2 - p.val) * e) ∧
  z ≤ cp⁻¹ * K ^ (2 - p.val) * e ∧
  (∀ t, (1 / 2 : ℝ) * ‖U1 t - U2 t‖ ^ 2 ≤ e * z) ∧
  (p.val = 2 → K ^ (2 - p.val) = 1 ∧ ∀ y, S y ^ (2 - p.val) = 1 ∧
    PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) = ‖D y‖ ^ 2) ∧
  sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) + z ^ 2 ≤ (2 * (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) +
    (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) ^ 2) * e ^ 2
 := by
  intro C21 hC21
  have h := Wiener.Resolutivity.Obstacle.c22_outcome_of_weight d hp b hb σ G u1 u2 U1 U2 K hK hWeight hC21
  unfold Wiener.Resolutivity.Obstacle.c22SourceOutcome Wiener.Resolutivity.Obstacle.c22SourceOutcomeCore at h
  exact h

end Wiener.Resolutivity.Obstacle

end
