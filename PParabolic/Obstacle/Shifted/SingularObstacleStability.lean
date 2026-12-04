/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.WeightedEnergyEstimate
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolComparison
import PParabolic.Obstacle.Shifted.SingularObstacleStability.Analysis
import PParabolic.Obstacle.Shifted.SingularObstacleStability.SingularStabilityInputs
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.CylinderMeasure
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Equation.Operator.Flux.Singular
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private def C22TerminalEnergyAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u : d.X) (Cp : ℝ) : Prop :=
  (∫ y, ‖G u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖d.aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (d.delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)

private def C22Step1At {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X) (Cp K : ℝ) : Prop :=
  C22TerminalEnergyAt d G u1 Cp ∧
  (∫ y, ‖G u2 y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖b y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (σ : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) ∧
  MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y‖ ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) ∧
  (eLpNorm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K ∧
  Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) =
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y‖ ^ (2 : ℝ) /
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) ^ (2 - p.val)) ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2)

private def C22Step1Statement {n : ℕ} (p : PParabolic.Exponent) (m T Q B : ℝ) : Prop :=
    ∃ Cp : ℝ, 0 < Cp ∧
      (∀ {k : ℕ} (d : PParabolic.ShiftedObstacleData k p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
        C22TerminalEnergyAt d s.maps.G s.lim.u Cp) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
      ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
        (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
        (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
        (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
        (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      r1.maps.G r2.lim.u = r2.maps.G r2.lim.u ∧
      C22Step1At d b σ r1.maps.G r1.lim.u r2.lim.u Cp K

/-- The complete restricted-time comparison for the fixed joint gradients. -/
private def C22ComparisonForGradients {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : Prop :=
  let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => g1 y - g2 y
  let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) - PParabolic.Existence.Internal.shiftedFlux p σ b y (g2 y)
  let ν : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → Measure (PParabolic.Space n × ℝ) :=
    fun t => (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val)
  ∀ t, (1 / 2 : ℝ) * ‖U1 t - U2 t‖ ^ 2 +
    (∫ y, inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g1 y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g2 y)) (D y) ∂ν t) ≤
      ∫ y, ‖E y‖ * ‖D y‖ ∂ν t

/-- The complete time-spliced comparison statement for the same two canonical solutions,
gradients, and unique continuous representatives. -/
private def C22C21SourceAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)) : Prop :=
  ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
    let u₂ : d.X := r2.lim.u
    let U₂ : ℝ → d.H := r2.ULimit
    let g₀ := r1.maps.G r1.lim.u
    let g₁ := r1.maps.G u₂
    let E := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₁ y) - PParabolic.Existence.Internal.shiftedFlux p σ b y (g₁ y)
    (1 / 2 : ℝ) * ‖r1.ULimit t.val-U₂ t.val‖ ^ 2 +
      (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then
        inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₀ y) -
          PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₁ y)) (g₀ y-g₁ y) else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then ‖E y‖ * ‖g₀ y-g₁ y‖ else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private theorem c22_c21_landed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)) :
    C22C21SourceAt d N hN b hb hNc σ hσ r1 r2 := by
  unfold C22C21SourceAt
  intro t
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison n p d N hN b hb hNc σ hσ r1 r2 t

/-- The scalar stability constant obtained from the one uniform weight bound. -/
private def c22StabilityConstant (p : PParabolic.Exponent) (K : ℝ) : ℝ :=
  2 * (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) +
    (K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) ^ 2

/-- Every displayed assertion of the singular stability calculation, at the
same source joint gradients, path difference, weight and error. -/
private def C22AnalysisAssertions {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (K C : ℝ) : Prop :=
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => g1 y - g2 y
  let S : PParabolic.Space n × ℝ → ℝ := fun y =>
    (d.delta : ℝ) + ‖d.aExtension y + g1 y‖ + ‖d.aExtension y + g2 y‖
  let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
      PParabolic.Existence.Internal.shiftedFlux p σ b y (g2 y)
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


/-- Flux-monotonicity nonnegativity at every restricted time, including both endpoints. -/
private def C22FluxNonnegativeAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
    0 ≤ ∫ y, inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g1 y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g2 y)) (g1 y - g2 y)
      ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val))

/-- The stability inequality for the source difference and error. -/
private def C22StabilityAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (C : ℝ) : Prop :=
  sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) +
    (eLpNorm (fun y => g1 y - g2 y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
  C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
    PParabolic.Existence.Internal.shiftedFlux p σ b y (g2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2

attribute [local irreducible] C22AnalysisAssertions C22ComparisonForGradients
  C22C21SourceAt C22FluxNonnegativeAt C22StabilityAt

private theorem c22_analysis_from_comparison {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContinuousOn b (closure d.Q)) (σ : NNReal)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X)
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (K : ℝ) (hK : 0 < K)
    (hWeight : (eLpNorm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K)
    (hC21 : C22ComparisonForGradients d b σ (G u1) (G u2) U1 U2) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2) ∧
    C22AnalysisAssertions d b σ (G u1) (G u2) U1 U2 K (c22StabilityConstant p K) := by
  unfold C22AnalysisAssertions c22StabilityConstant
  unfold C22ComparisonForGradients at hC21
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight at hWeight
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_analysis_source n p d hp b hb σ G u1 u2 U1 U2 K hK hWeight hC21

private theorem c22_step1_weight {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X) (Cp K : ℝ)
    (h : C22Step1At d b σ G u1 u2 Cp K) :
    (eLpNorm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K := h.2.2.2.2.1

private theorem c22_slice_indicator_integral {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then f y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, f y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val)) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let S : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioo (0 : ℝ) t.val}
  let R : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioc (0 : ℝ) t.val}
  have hS : MeasurableSet S := measurableSet_preimage measurable_snd measurableSet_Ioo
  have hR : MeasurableSet R := measurableSet_preimage measurable_snd measurableSet_Ioc
  have htime : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (r ∈ Set.Ioo (0 : ℝ) t.val) ↔ (r ∈ Set.Ioc (0 : ℝ) t.val) := by
    have h : Set.Ioo (0 : ℝ) t.val =ᵐ[(volume : Measure ℝ)] Set.Ioc (0 : ℝ) t.val :=
      Ioo_ae_eq_Ioc
    have h' : Set.Ioo (0 : ℝ) t.val =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] Set.Ioc (0 : ℝ) t.val :=
      Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) h
    filter_upwards [h'] with r hr
    exact Iff.of_eq hr
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      (y.2 ∈ Set.Ioo (0 : ℝ) t.val) ↔ (y.2 ∈ Set.Ioc (0 : ℝ) t.val)} := hS.iff hR
  have hprod : ∀ᵐ y ∂μ,
      (y.2 ∈ Set.Ioo (0 : ℝ) t.val) ↔ (y.2 ∈ Set.Ioc (0 : ℝ) t.val) :=
    (Measure.ae_prod_iff_ae_ae hm).mpr (Filter.Eventually.of_forall (fun _ => htime))
  have hsets : S =ᵐ[μ] R := hprod.mono (fun _ h => propext h)
  have hOpen := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_initial_cylinder_measure d t.val t.property.2
  have hProduct : volume.restrict (d.D ×ˢ Set.Ioo (0 : ℝ) t.val) =
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val) := by
    change volume.restrict (d.D ×ˢ Set.Ioo (0 : ℝ) t.val) =
      (volume.restrict d.D).prod (volume.restrict (Set.Ioo (0 : ℝ) t.val))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hMeasure : μ.restrict R = (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val) :=
    (Measure.restrict_congr_set hsets.symm).trans (hOpen.trans hProduct)
  have hfun : (fun y : PParabolic.Space n × ℝ =>
      if y.2 ∈ Set.Ioc (0 : ℝ) t.val then f y else 0) = R.indicator f := by
    funext y
    by_cases hy : y.2 ∈ Set.Ioc (0 : ℝ) t.val
    · simp only [if_pos hy, Set.indicator_of_mem (show y ∈ R from hy)]
    · simp only [Set.indicator, R, Set.mem_ofPred_eq, if_neg hy]
  calc
    (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then f y else 0) ∂μ) =
        ∫ y, R.indicator f y ∂μ :=
      congrArg (fun g : PParabolic.Space n × ℝ → ℝ => ∫ y, g y ∂μ) hfun
    _ = ∫ y in R, f y ∂μ := integral_indicator hR
    _ = ∫ y, f y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure t.val)) :=
      congrArg (fun ν : Measure (PParabolic.Space n × ℝ) => ∫ y, f y ∂ν) hMeasure

private def c22IndicatorComparison {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : Prop :=
  ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
    (1 / 2 : ℝ) * ‖U1 t-U2 t‖ ^ 2 +
      (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then
        inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g1 y) -
          PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g2 y)) (g1 y-g2 y) else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then
        ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) - PParabolic.Existence.Internal.shiftedFlux p σ b y (g2 y)‖ *
          ‖g1 y-g2 y‖ else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

attribute [local irreducible] c22IndicatorComparison

private theorem c22_comparison_slice_transport {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (h : c22IndicatorComparison d b σ g1 g2 U1 U2) :
    C22ComparisonForGradients d b σ g1 g2 U1 U2 := by
  unfold c22IndicatorComparison at h
  unfold C22ComparisonForGradients
  intro _D _E _ν t
  have hLeft := c22_slice_indicator_integral d t (fun y => inner ℝ
    (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g1 y) -
      PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g2 y)) (g1 y-g2 y))
  have hRight := c22_slice_indicator_integral d t (fun y =>
    ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) - PParabolic.Existence.Internal.shiftedFlux p σ b y (g2 y)‖ * ‖g1 y-g2 y‖)
  exact ((congrArg (fun J : ℝ => (1 / 2 : ℝ) * ‖U1 t-U2 t‖ ^ 2 + J) hLeft).symm.trans_le
    (h t)).trans_eq hRight

private theorem c22_common_comparison {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ))
    (hC21 : C22C21SourceAt d N hN b hb hNc σ hσ r1 r2) :
    C22ComparisonForGradients d b σ (r1.maps.G r1.lim.u) (r1.maps.G r2.lim.u)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) := by
  unfold C22C21SourceAt at hC21
  have hIndicator : c22IndicatorComparison d b σ
      (r1.maps.G r1.lim.u) (r1.maps.G r2.lim.u)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) := by
    unfold c22IndicatorComparison
    exact hC21
  exact @c22_comparison_slice_transport n p d b σ
    (r1.maps.G r1.lim.u) (r1.maps.G r2.lim.u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) hIndicator

private theorem c22_comparison_gradient_transport {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 g2' : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (hG : g2 = g2')
    (h : C22ComparisonForGradients d b σ g1 g2 U1 U2) :
    C22ComparisonForGradients d b σ g1 g2' U1 U2 :=
  Eq.mp (congrArg (fun g => C22ComparisonForGradients d b σ g1 g U1 U2) hG) h

private theorem c22_analysis_transport {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 g2' : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (K C : ℝ) (hG : g2 = g2')
    (h : C22AnalysisAssertions d b σ g1 g2 U1 U2 K C) :
    C22AnalysisAssertions d b σ g1 g2' U1 U2 K C :=
  Eq.mp (congrArg (fun g => C22AnalysisAssertions d b σ g1 g U1 U2 K C) hG) h

private theorem c22_difference_transport {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X)
    (g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hG : G u2 = g2)
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2)) :
    (fun y => G u1 y - g2 y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2) :=
  Eq.mp (congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
    (fun y => G u1 y - g y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2)) hG) h

private theorem c22_flux_nonnegative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    C22FluxNonnegativeAt d g1 g2 := by
  unfold C22FluxNonnegativeAt
  intro t
  have hpoint (y : PParabolic.Space n × ℝ) : (0 : ℝ) ≤ inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g1 y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g2 y)) (g1 y - g2 y) := by
    have h := PParabolic.Equation.Internal.singular_weighted_monotonicity p hp d.dimension_pos d.delta
      (d.aExtension y + g1 y) (d.aExtension y + g2 y)
    have hbase : 0 ≤ (d.delta : ℝ) + ‖d.aExtension y + g1 y‖ + ‖d.aExtension y + g2 y‖ := by positivity
    have hnn := (mul_nonneg h.1.le (div_nonneg
      (sq_nonneg ‖(d.aExtension y + g1 y) - (d.aExtension y + g2 y)‖)
      (Real.rpow_nonneg hbase (2 - p.val)))).trans h.2
    have hd : (d.aExtension y + g1 y) - (d.aExtension y + g2 y) = g1 y - g2 y := by abel
    exact hnn.trans_eq (congrArg (fun z : PParabolic.HilbertVec n =>
      inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g1 y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g2 y)) z) hd)
  exact integral_nonneg hpoint

private theorem c22_error_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContinuousOn b (closure d.Q)) (σ : NNReal)
    (g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
      PParabolic.Existence.Internal.shiftedFlux p σ b y (g2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d
  have hbmem := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp d b hb
  have hg := Lp.memLp g2
  have h1 := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta
    (fun h => False.elim ((not_lt_of_ge hp) h)) d.aExtension g2 ha hg 0 0).1
  have h2 := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p σ
    (fun h => False.elim ((not_lt_of_ge hp) h)) b g2 hbmem hg 0 0).1
  exact h1.sub h2

private theorem c22_constant_pos (p : PParabolic.Exponent) (K : ℝ) (hK : 0 < K) :
    0 < c22StabilityConstant p K := by
  have hcp : 0 < (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) :=
    mul_pos (sub_pos.mpr p.one_lt) (Real.rpow_pos_of_pos (by norm_num) _)
  have hr : 0 < K ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)) :=
    div_pos (Real.rpow_pos_of_pos hK _) hcp
  unfold c22StabilityConstant
  positivity

private theorem c22_analysis_final {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (K C : ℝ)
    (h : C22AnalysisAssertions d b σ g1 g2 U1 U2 K C) :
    C22StabilityAt d b σ g1 g2 U1 U2 C := by
  unfold C22AnalysisAssertions at h
  unfold C22StabilityAt
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFinal⟩
  exact hFinal

/-- The complete calculation at the same canonical source solutions. -/
private def C22Step2At {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)) (Cp K C : ℝ) : Prop :=
  r1.maps.G r2.lim.u = r2.maps.G r2.lim.u ∧
  C22Step1At d b σ r1.maps.G r1.lim.u r2.lim.u Cp K ∧
  C22C21SourceAt d N hN b hb hNc σ hσ r1 r2 ∧
  C22ComparisonForGradients d b σ (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) ∧
  MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (r2.maps.G r2.lim.u y) -
    PParabolic.Existence.Internal.shiftedFlux p σ b y (r2.maps.G r2.lim.u y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  C22FluxNonnegativeAt d (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u) ∧
  (fun y => r1.maps.G r1.lim.u y - r2.maps.G r2.lim.u y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
    r1.maps.G (r1.lim.u - (show d.X from r2.lim.u)) ∧
  C22AnalysisAssertions d b σ (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) K C

attribute [local irreducible] C22Step2At

private theorem c22_step2_at_of_step1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ))
    (Cp K : ℝ) (hK : 0 < K)
    (h1 : r1.maps.G r2.lim.u = r2.maps.G r2.lim.u ∧
      C22Step1At d b σ r1.maps.G r1.lim.u r2.lim.u Cp K)
    (hC21 : C22C21SourceAt d N hN b hb hNc σ hσ r1 r2) :
    C22Step2At d N hN b hb hNc σ hσ r1 r2 Cp K (c22StabilityConstant p K) := by
  have hG : r1.maps.G r2.lim.u = r2.maps.G r2.lim.u := h1.1
  have hWeight := c22_step1_weight d b σ r1.maps.G r1.lim.u r2.lim.u Cp K h1.2
  have hCommon := c22_common_comparison d N hN b hb hNc σ hσ r1 r2 hC21
  have hbcont : ContinuousOn b (closure d.Q) := hb.continuousOn.mono hNc
  have hAnalysis := c22_analysis_from_comparison d hp b hbcont σ r1.maps.G
    r1.lim.u r2.lim.u (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) K hK hWeight hCommon
  have hId := c22_difference_transport d r1.maps.G r1.lim.u r2.lim.u
    (r2.maps.G r2.lim.u) hG hAnalysis.1
  have hCore := c22_analysis_transport d b σ (r1.maps.G r1.lim.u)
    (r1.maps.G r2.lim.u) (r2.maps.G r2.lim.u) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2)
    K (c22StabilityConstant p K) hG hAnalysis.2
  have hRestricted := c22_comparison_gradient_transport d b σ
    (r1.maps.G r1.lim.u) (r1.maps.G r2.lim.u) (r2.maps.G r2.lim.u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) hG hCommon
  have hMem := c22_error_memLp d hp b hbcont σ (r2.maps.G r2.lim.u)
  have hNonneg := c22_flux_nonnegative d hp (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u)
  unfold C22Step2At
  exact ⟨hG, h1.2, hC21, hRestricted, hMem, hNonneg, hId, hCore⟩

/-- Uniform constants and every source assertion, assuming the complete time-spliced comparison
statement at the same canonical objects. -/
private def C22Step2Statement {n : ℕ} (p : PParabolic.Exponent) (m T Q B : ℝ) : Prop :=
  ∃ Cp : ℝ, 0 < Cp ∧
    (∀ {k : ℕ} (d : PParabolic.ShiftedObstacleData k p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
      C22TerminalEnergyAt d s.maps.G s.lim.u Cp) ∧
    ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 < C ∧ C = c22StabilityConstant p K ∧
    ∀ (d : PParabolic.ShiftedObstacleData n p),
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
    ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
      (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
      (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
      (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
      (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
      (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)),
    (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
      (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
    C22Step2At d N hN b hb hNc σ hσ r1 r2 Cp K C

attribute [local irreducible] C22Step2Statement

/-- The monotonicity integral estimate, time-spliced comparison, and quadratic endpoint estimate
for the same source difference, including zero
norms, all time slices, p=2 and the final supremum estimate. -/
private theorem c22_step2_source_folded {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    C22Step2Statement (n := n) p m T Q B := by
  have h1 : C22Step1Statement (n := n) p m T Q B := by
    unfold C22Step1Statement C22Step1At C22TerminalEnergyAt
    exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_step1_source n p hp m T Q B hm hT hB0
  unfold C22Step1Statement at h1
  obtain ⟨Cp, hCp, hEnergy, K, hK, hFamily⟩ := h1
  let C := c22StabilityConstant p K
  have hC : 0 < C := c22_constant_pos p K hK
  unfold C22Step2Statement
  refine ⟨Cp, hCp, @hEnergy, K, hK, C, hC, rfl, ?_⟩
  intro d hMass hTime hQ N hN b hb hNc σ hσ r1 r2 hB
  have hC21 : C22C21SourceAt d N hN b hb hNc σ hσ r1 r2 :=
    @c22_c21_landed n p d N hN b hb hNc σ hσ r1 r2
  have hFirst : r1.maps.G r2.lim.u = r2.maps.G r2.lim.u ∧
      C22Step1At d b σ r1.maps.G r1.lim.u r2.lim.u Cp K :=
    @hFamily d hMass hTime hQ N hN b hb hNc σ hσ r1 r2 hB
  exact @c22_step2_at_of_step1 n p d hp N hN b hb hNc σ hσ r1 r2 Cp K hK hFirst hC21

private theorem c22_step2_final {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)) (Cp K C : ℝ)
    (h : C22Step2At d N hN b hb hNc σ hσ r1 r2 Cp K C) :
    C22StabilityAt d b σ (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) C := by
  unfold C22Step2At at h
  exact @c22_analysis_final n p d b σ (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2)
    K C h.2.2.2.2.2.2.2

/-- The singular stability estimate with C fixed from p, |Q|, T, ||q|| and B before all
obstacle, background and regularization data. -/
private def C22StabilityStatement {n : ℕ} (p : PParabolic.Exponent) (m T Q B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
    ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
      (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
      (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
      (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
      (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
      (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)),
    (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
      (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
    C22StabilityAt d b σ (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2) C

attribute [local irreducible] C22StabilityStatement

/-- Singular stability for two given canonical regularized solutions. -/
private theorem c22_singular_stability_source_folded {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    C22StabilityStatement (n := n) p m T Q B := by
  have h2 := @c22_step2_source_folded n p hp m T Q B hm hT hB0
  unfold C22Step2Statement at h2
  obtain ⟨Cp, _, _, K, _, C, hC, _, hFamily⟩ := h2
  unfold C22StabilityStatement
  refine ⟨C, hC, ?_⟩
  intro d hMass hTime hQ N hN b hb hNc σ hσ r1 r2 hB
  have hSource : C22Step2At d N hN b hb hNc σ hσ r1 r2 Cp K C :=
    @hFamily d hMass hTime hQ N hN b hb hNc σ hσ r1 r2 hB
  exact @c22_step2_final n p d N hN b hb hNc σ hσ r1 r2 Cp K C hSource
/-- The singular stability statement written out in full. -/
private theorem c22_step2_source {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    (
    ∃ Cp : ℝ, 0 < Cp ∧
      (∀ {k : ℕ} (d : PParabolic.ShiftedObstacleData k (p)) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
        (
        (∫ y, ‖(s.maps.G) (s.lim.u) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) ≤
          (Cp) * ((∫ y, ‖(d).aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) +
            ((d).delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ +
            (d).T * ‖(d).q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ)
      )) ∧
      ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 < C ∧ C = c22StabilityConstant (p) K ∧
      ∀ (d : PParabolic.ShiftedObstacleData n (p)),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = (m) → d.T = (T) → ‖d.q‖ = (Q) →
      ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
        (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
        (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
        (σ : NNReal) (hσ : if (p).val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
        (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)),
      (eLpNorm d.aExtension (p).q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b (p).q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ (B) →
      (
        (r1).maps.G (r2).lim.u = (r2).maps.G (r2).lim.u ∧
        (
            (
                (∫ y, ‖(((r1).maps.G)) (((show ((d)).X from (r1).lim.u))) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (((d)))) ≤
                  (((Cp))) * ((∫ y, ‖(((d))).aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (((d)))) +
                    ((((d))).delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (((d)))).real Set.univ +
                    (((d))).T * ‖(((d))).q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (((d)))).real Set.univ)
              ) ∧
            (∫ y, ‖((r1).maps.G) ((show ((d)).X from (r2).lim.u)) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))) ≤
              ((Cp)) * ((∫ y, ‖((b)) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))) +
                (((σ)) : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))).real Set.univ +
                ((d)).T * ‖((d)).q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))).real Set.univ) ∧
            MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u))) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))) ∧
            (∀ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y‖ ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y) ∧
            (eLpNorm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u))) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d)))).toReal ≤ ((K)) ∧
            Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
              (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))) ∧
            (∀ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
              (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y) =
                ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y‖ ^ (2 : ℝ) /
                  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) y) ^ (2 - p.val)) ∧
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference ((d)) ((r1).maps.G) ((show ((d)).X from (r1).lim.u)) ((show ((d)).X from (r2).lim.u)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))] ((r1).maps.G) (((show ((d)).X from (r1).lim.u)) - ((show ((d)).X from (r2).lim.u)))
          ) ∧
        (
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 ((d)).T,
              let u₂ : ((d)).X := ((r2)).lim.u
              let U₂ : ℝ → ((d)).H := ((r2)).ULimit
              let g₀ := ((r1)).maps.G ((r1)).lim.u
              let g₁ := ((r1)).maps.G u₂
              let E := fun y => PParabolic.Existence.Internal.shiftedFlux p ((d)).delta ((d)).aExtension y (g₁ y) - PParabolic.Existence.Internal.shiftedFlux p ((σ)) ((b)) y (g₁ y)
              (1 / 2 : ℝ) * ‖((r1)).ULimit t.val-U₂ t.val‖ ^ 2 +
                (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then
                  inner ℝ (PParabolic.Equation.Internal.regularizedFlux p ((d)).delta (((d)).aExtension y+g₀ y) -
                    PParabolic.Equation.Internal.regularizedFlux p ((d)).delta (((d)).aExtension y+g₁ y)) (g₀ y-g₁ y) else 0)
                  ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))) ≤
                ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t.val then ‖E y‖ * ‖g₀ y-g₁ y‖ else 0)
                  ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))
          ) ∧
        (
            let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => (((r1).maps.G (r1).lim.u)) y - (((r2).maps.G (r2).lim.u)) y
            let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
              PParabolic.Existence.Internal.shiftedFlux p ((d)).delta ((d)).aExtension y ((((r2).maps.G (r2).lim.u)) y) - PParabolic.Existence.Internal.shiftedFlux p ((σ)) ((b)) y ((((r2).maps.G (r2).lim.u)) y)
            let ν : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 ((d)).T → Measure (PParabolic.Space n × ℝ) :=
              fun t => (PParabolic.FunctionSpaces.spatialMeasure ((d)).D).prod (PParabolic.FunctionSpaces.timeMeasure t.val)
            ∀ t, (1 / 2 : ℝ) * ‖((show PParabolic.FunctionSpaces.Evolution.HPath ((d)).D 0 ((d)).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (d) (r1)))) t - ((show PParabolic.FunctionSpaces.Evolution.HPath ((d)).D 0 ((d)).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData (d) (N) (hN) (b) (hb) (hNc) (σ) (hσ)) (r2)))) t‖ ^ 2 +
              (∫ y, inner ℝ
                (PParabolic.Equation.Internal.regularizedFlux p ((d)).delta (((d)).aExtension y + (((r1).maps.G (r1).lim.u)) y) -
                  PParabolic.Equation.Internal.regularizedFlux p ((d)).delta (((d)).aExtension y + (((r2).maps.G (r2).lim.u)) y)) (D y) ∂ν t) ≤
                ∫ y, ‖E y‖ * ‖D y‖ ∂ν t
          ) ∧
        MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p (d).delta (d).aExtension y ((r2).maps.G (r2).lim.u y) -
          PParabolic.Existence.Internal.shiftedFlux p (σ) (b) y ((r2).maps.G (r2).lim.u y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) ∧
        (
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 ((d)).T,
              0 ≤ ∫ y, inner ℝ
                (PParabolic.Equation.Internal.regularizedFlux p ((d)).delta (((d)).aExtension y + (((r1).maps.G (r1).lim.u)) y) -
                  PParabolic.Equation.Internal.regularizedFlux p ((d)).delta (((d)).aExtension y + (((r2).maps.G (r2).lim.u)) y)) ((((r1).maps.G (r1).lim.u)) y - (((r2).maps.G (r2).lim.u)) y)
                ∂((PParabolic.FunctionSpaces.spatialMeasure ((d)).D).prod (PParabolic.FunctionSpaces.timeMeasure t.val))
          ) ∧
        (fun y => (r1).maps.G (r1).lim.u y - (r2).maps.G (r2).lim.u y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)]
          (r1).maps.G ((r1).lim.u - (show (d).X from (r2).lim.u)) ∧
        (
            let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))
            let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => (((r1).maps.G (r1).lim.u)) y - (((r2).maps.G (r2).lim.u)) y
            let S : PParabolic.Space n × ℝ → ℝ := fun y =>
              (((d)).delta : ℝ) + ‖((d)).aExtension y + (((r1).maps.G (r1).lim.u)) y‖ + ‖((d)).aExtension y + (((r2).maps.G (r2).lim.u)) y‖
            let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
              PParabolic.Existence.Internal.shiftedFlux p ((d)).delta ((d)).aExtension y ((((r2).maps.G (r2).lim.u)) y) -
                PParabolic.Existence.Internal.shiftedFlux p ((σ)) ((b)) y ((((r2).maps.G (r2).lim.u)) y)
            let I : ℝ := ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ
            let cp : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
            let e : ℝ := (eLpNorm E p.dual.q μ).toReal
            let z : ℝ := (eLpNorm D p.q μ).toReal
            MemLp S p.q μ ∧ (∀ᵐ y ∂μ, ‖D y‖ ≤ S y) ∧
            Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)) μ ∧
            (eLpNorm S p.q μ).toReal ≤ ((K)) ∧ 0 ≤ I ∧ 0 < cp ∧ cp * I ≤ e * z ∧
            z ^ 2 ≤ ((K)) ^ (2 - p.val) * I ∧
            (z = 0 → z ≤ cp⁻¹ * ((K)) ^ (2 - p.val) * e) ∧
            z ≤ cp⁻¹ * ((K)) ^ (2 - p.val) * e ∧
            (∀ t, (1 / 2 : ℝ) * ‖((show PParabolic.FunctionSpaces.Evolution.HPath ((d)).D 0 ((d)).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (d) (r1)))) t - ((show PParabolic.FunctionSpaces.Evolution.HPath ((d)).D 0 ((d)).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData (d) (N) (hN) (b) (hb) (hNc) (σ) (hσ)) (r2)))) t‖ ^ 2 ≤ e * z) ∧
            (p.val = 2 → ((K)) ^ (2 - p.val) = 1 ∧ ∀ y, S y ^ (2 - p.val) = 1 ∧
              PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) = ‖D y‖ ^ 2) ∧
            sSup (Set.range (fun t => ‖((show PParabolic.FunctionSpaces.Evolution.HPath ((d)).D 0 ((d)).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (d) (r1)))) t - ((show PParabolic.FunctionSpaces.Evolution.HPath ((d)).D 0 ((d)).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData (d) (N) (hN) (b) (hb) (hNc) (σ) (hσ)) (r2)))) t‖ ^ 2)) + z ^ 2 ≤ ((C)) * e ^ 2
          )
      )
  ) := by
  have h := @c22_step2_source_folded n p hp m T Q B hm hT hB0
  unfold C22Step2Statement C22Step2At C22Step1At C22TerminalEnergyAt C22ComparisonForGradients C22C21SourceAt C22FluxNonnegativeAt C22AnalysisAssertions at h
  exact h

/-- The singular stability statement written out in full. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_singular_stability_source {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    (
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.ShiftedObstacleData n (p)),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = (m) → d.T = (T) → ‖d.q‖ = (Q) →
      ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
        (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
        (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
        (σ : NNReal) (hσ : if (p).val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
        (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)),
      (eLpNorm d.aExtension (p).q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b (p).q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ (B) →
      (
        sSup (Set.range (fun t => ‖((show PParabolic.FunctionSpaces.Evolution.HPath (d).D 0 (d).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1))) t - ((show PParabolic.FunctionSpaces.Evolution.HPath (d).D 0 (d).T from (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2))) t‖ ^ 2)) +
          (eLpNorm (fun y => ((r1.maps.G r1.lim.u)) y - ((r2.maps.G r2.lim.u)) y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d))).toReal ^ 2 ≤
        (C) * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p (d).delta (d).aExtension y (((r2.maps.G r2.lim.u)) y) -
          PParabolic.Existence.Internal.shiftedFlux p (σ) (b) y (((r2.maps.G r2.lim.u)) y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d))).toReal ^ 2
      )
  ) := by
  have h := @Wiener.Resolutivity.Obstacle.c22_singular_stability_source_folded n p hp m T Q B hm hT hB0
  unfold Wiener.Resolutivity.Obstacle.C22StabilityStatement Wiener.Resolutivity.Obstacle.C22StabilityAt at h
  exact h

end Wiener.Resolutivity.Obstacle
end
