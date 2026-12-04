/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Obstacle.Shifted.SingularObstacleStability.Analysis
import PParabolic.Obstacle.Shifted.SingularObstacleStability.SingularStabilityInputs
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolComparison
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolCommonMaps
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.CylinderMeasure
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

/- These slice lemmas express time-restricted comparisons for the fixed
gradients and canonical solutions. -/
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

/-- The comparison statement for the two canonical solutions, their gradients,
and their unique continuous representatives. -/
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

private def c29UniformStabilityConstant (p : PParabolic.Exponent) (W : ℝ) : ℝ :=
  2 * (W ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) +
    (W ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2))) ^ 2

private def c29AnalysisAssertions {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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


private def C22StabilityAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (C : ℝ) : Prop :=
  sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) +
    (eLpNorm (fun y => g1 y - g2 y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
  C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
    PParabolic.Existence.Internal.shiftedFlux p σ b y (g2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2

private theorem c29_analysis_final_projection {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (K C : ℝ)
    (h : c29AnalysisAssertions d b σ g1 g2 U1 U2 K C) :
    C22StabilityAt d b σ g1 g2 U1 U2 C := by
  unfold c29AnalysisAssertions at h
  unfold C22StabilityAt
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFinal⟩
  exact hFinal

private theorem c29_final_from_weight {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContinuousOn b (closure d.Q)) (σ : NNReal)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X)
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (W : ℝ) (hW : 0 < W)
    (hw : (eLpNorm (fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ +
      ‖d.aExtension y + G u2 y‖) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ W)
    (hc : C22ComparisonForGradients d b σ (G u1) (G u2) U1 U2) :
    sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) +
      (eLpNorm (fun y => G u1 y - G u2 y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
    c29UniformStabilityConstant p W *
      (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y) -
        PParabolic.Existence.Internal.shiftedFlux p σ b y (G u2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 := by
  have h : (fun y => G u1 y - G u2 y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2) ∧
      c29AnalysisAssertions d b σ (G u1) (G u2) U1 U2 W (c29UniformStabilityConstant p W) := by
    unfold c29AnalysisAssertions c29UniformStabilityConstant
    unfold C22ComparisonForGradients at hc
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_analysis_source d hp b hb σ G u1 u2 U1 U2 W hW hw hc
  exact c29_analysis_final_projection d b σ (G u1) (G u2) U1 U2 W
    (c29UniformStabilityConstant p W) h.2

private def c29EnergyAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (Cp : ℝ) : Prop :=
  (∫ y, ‖z.maps.G z.lim.u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖d.aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (d.delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)

private def c29EnergyFamily (p : PParabolic.Exponent) : Prop :=
  ∃ Cp : ℝ, 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
    c29EnergyAt d z Cp

private theorem c29_energy_family (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    c29EnergyFamily p := by
  unfold c29EnergyFamily c29EnergyAt
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_terminal_energy_family p hp

attribute [local irreducible] c29EnergyAt c29EnergyFamily c29AnalysisAssertions

/-- One singular stability constant works uniformly over every source with
||q|| ≤ K, both smooth backgrounds, both regularization parameters, and both
canonical solutions. -/
private theorem c29_weight_from_energies {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (Cp T K B : ℝ) (hCp : 0 ≤ Cp) (hT : 0 ≤ T) (hB0 : 0 ≤ B)
    (δ σ : NNReal) (hδ : δ ≤ 1) (hσ : σ ≤ 1)
    (a b g1 g2 : α → PParabolic.HilbertVec n)
    (ha : MemLp a p.q μ) (hb : MemLp b p.q μ)
    (hg1 : MemLp g1 p.q μ) (hg2 : MemLp g2 p.q μ)
    (hB : (eLpNorm a p.q μ).toReal + (eLpNorm b p.q μ).toReal ≤ B)
    (hE1 : (∫ y, ‖g1 y‖ ^ p.val ∂μ) ≤ Cp *
      ((∫ y, ‖a y‖ ^ p.val ∂μ) + (δ : ℝ) ^ p.val * μ.real Set.univ +
        T * K ^ 2 * μ.real Set.univ))
    (hE2 : (∫ y, ‖g2 y‖ ^ p.val ∂μ) ≤ Cp *
      ((∫ y, ‖b y‖ ^ p.val ∂μ) + (σ : ℝ) ^ p.val * μ.real Set.univ +
        T * K ^ 2 * μ.real Set.univ)) :
    (eLpNorm (fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖) p.q μ).toReal ≤
      1 + μ.real Set.univ ^ (1 / p.val) + 2 * B +
        2 * (Cp * (B ^ p.val + μ.real Set.univ + T * K ^ 2 * μ.real Set.univ)) ^ (1 / p.val) := by
  obtain ⟨W, hWeq, _, hAll⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_uniform_from_energy (μ := μ)
    p Cp T K B hCp hT hB0
  exact (hAll δ σ hδ hσ a b g1 g2 ha hb hg1 hg2 hB hE1 hE2).trans_eq hWeq

private def c29UniformRegularizedStatement {n : ℕ}
    (p : PParabolic.Exponent) (m T K B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ ≤ K →
      ∀ (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (σ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (b.data σ)),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      let g1 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r1.lim.u
      let g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r2.lim.u
      let U1 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1
      let U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (b.data σ) r2
      g2 = r2.maps.G r2.lim.u ∧
      sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) +
        (eLpNorm (fun y => g1 y - g2 y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
      C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val b.field y (g2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2

attribute [local irreducible] c29UniformRegularizedStatement

private theorem c29_uniform_regularized_folded {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) (m T K B : ℝ)
    (hm : 0 ≤ m) (hT : 0 ≤ T) (hK : 0 ≤ K) (hB0 : 0 ≤ B) :
    c29UniformRegularizedStatement (n := n) p m T K B := by
  have hAll := c29_energy_family p hp
  unfold c29EnergyFamily at hAll
  obtain ⟨Cp, hCp, hEnergy⟩ := hAll
  let V := Cp * (B ^ p.val + m + T * K ^ 2 * m)
  let W := 1 + m ^ (1 / p.val) + 2 * B + 2 * V ^ (1 / p.val)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 < W := by
    have hmroot := Real.rpow_nonneg hm (1 / p.val)
    have hVroot := Real.rpow_nonneg hV (1 / p.val)
    dsimp only [W]
    linarith only [hmroot, hVroot, hB0]
  let C := c29UniformStabilityConstant p W
  have hcp : 0 < (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) :=
    mul_pos (sub_pos.mpr p.one_lt) (Real.rpow_pos_of_pos (by norm_num) _)
  have hratio : 0 < W ^ (2 - p.val) / ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)) :=
    div_pos (Real.rpow_pos_of_pos hW _) hcp
  have hC : 0 < C := by dsimp [C, c29UniformStabilityConstant]; positivity
  unfold c29UniformRegularizedStatement
  refine ⟨C, hC, ?_⟩
  intro d hmass htime hq b σ r1 r2 hB
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hG := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_gradient_maps_agree d b.neighborhood
    b.isOpen_neighborhood b.field b.smooth b.covers σ.val σ.property r1 r2 r2.lim.u
  have hE1 := hEnergy d r1
  unfold c29EnergyAt at hE1
  have hE2 := hEnergy (b.data σ) r2
  unfold c29EnergyAt at hE2
  change (∫ y, ‖r2.maps.G r2.lim.u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖b.field y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (σ.val : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) at hE2
  have hE2eq := congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
    (∫ y, ‖g y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      Cp * ((∫ y, ‖b.field y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        (σ.val : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
        d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) hG
  have hE2common := Eq.mpr hE2eq hE2
  have hq2 : ‖d.q‖ ^ 2 ≤ K ^ 2 := (sq_le_sq₀ (norm_nonneg _) hK).2 hq
  have hqterm : d.T * ‖d.q‖ ^ 2 * μ.real Set.univ ≤ T * K ^ 2 * μ.real Set.univ := by
    calc
      d.T * ‖d.q‖ ^ 2 * μ.real Set.univ ≤ d.T * K ^ 2 * μ.real Set.univ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 d.T_pos.le) measureReal_nonneg
      _ = T * K ^ 2 * μ.real Set.univ :=
        congrArg (fun t : ℝ => t * K ^ 2 * μ.real Set.univ) htime
  have hE1bound : (∫ y, ‖r1.maps.G r1.lim.u y‖ ^ p.val ∂μ) ≤
      Cp * ((∫ y, ‖d.aExtension y‖ ^ p.val ∂μ) +
        (d.delta : ℝ) ^ p.val * μ.real Set.univ + T * K ^ 2 * μ.real Set.univ) :=
    hE1.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hqterm) hCp.le)
  have hE2bound : (∫ y, ‖r1.maps.G r2.lim.u y‖ ^ p.val ∂μ) ≤
      Cp * ((∫ y, ‖b.field y‖ ^ p.val ∂μ) +
        (σ.val : ℝ) ^ p.val * μ.real Set.univ + T * K ^ 2 * μ.real Set.univ) :=
    hE2common.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hqterm) hCp.le)
  have hδle : d.delta ≤ 1 := (show 0 < d.delta ∧ d.delta ≤ 1 from
    by simpa only [if_pos hp] using d.delta_range).2
  have hσle : σ.val ≤ 1 := (show 0 < σ.val ∧ σ.val ≤ 1 from
    by simpa only [if_pos hp] using σ.property).2
  have hw := c29_weight_from_energies (μ := μ) p Cp T K B hCp.le hT hB0
    d.delta σ.val hδle hσle d.aExtension b.field
    (r1.maps.G r1.lim.u) (r1.maps.G r2.lim.u) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d) b.memLp
    (Lp.memLp _) (Lp.memLp _) hB hE1bound hE2bound
  have heq : 1 + μ.real Set.univ ^ (1 / p.val) + 2 * B +
      2 * (Cp * (B ^ p.val + μ.real Set.univ + T * K ^ 2 * μ.real Set.univ)) ^ (1 / p.val) = W := by
    change 1 + (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.val) + 2 * B +
      2 * (Cp * (B ^ p.val + (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
        T * K ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) ^ (1 / p.val) = W
    rw [hmass]
  have hWeight : (eLpNorm (fun y => (d.delta : ℝ) +
      ‖d.aExtension y + r1.maps.G r1.lim.u y‖ +
      ‖d.aExtension y + r1.maps.G r2.lim.u y‖) p.q μ).toReal ≤ W := hw.trans_eq heq
  have hC21 := c22_common_comparison d b.neighborhood b.isOpen_neighborhood
    b.field b.smooth b.covers σ.val σ.property r1 r2
    (c22_c21_landed d b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers σ.val σ.property r1 r2)
  have hf := c29_final_from_weight d hp b.field (b.smooth.continuousOn.mono b.covers)
    σ.val r1.maps.G r1.lim.u r2.lim.u (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (b.data σ) r2) W hW hWeight hC21
  exact ⟨hG, hf⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_uniform_regularized_singular_stability {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) (m T K B : ℝ)
    (hm : 0 ≤ m) (hT : 0 ≤ T) (hK : 0 ≤ K) (hB0 : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ ≤ K →
      ∀ (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (σ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (b.data σ)),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      let g1 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r1.lim.u
      let g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r2.lim.u
      let U1 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1
      let U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (b.data σ) r2
      g2 = r2.maps.G r2.lim.u ∧
      sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) +
        (eLpNorm (fun y => g1 y - g2 y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
      C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val b.field y (g2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 := by
  have h := @Wiener.Resolutivity.Obstacle.c29_uniform_regularized_folded n p hp m T K B hm hT hK hB0
  unfold Wiener.Resolutivity.Obstacle.c29UniformRegularizedStatement at h
  exact h

end Wiener.Resolutivity.Obstacle
end
