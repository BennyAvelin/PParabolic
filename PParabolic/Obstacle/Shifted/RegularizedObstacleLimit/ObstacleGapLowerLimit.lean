/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.TimeFluxSupport
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.WeakReactionDual
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cXStarSpace d)

private def c14RN168cC12Output {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (epsilon : ℕ → ℝ) (subseq : ℕ → ℕ) (uSeq : ℕ → d.X) (u : d.X) (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hProduct : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  let C12Output : Prop := (
      (∀ k, hProduct k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => muSeq k y * (P (uSeq k) y - d.psiExtension y)) ∧
      (∀ k, ‖hProduct k‖ ≤ epsilon (subseq k) *
        ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      Tendsto (fun k => epsilon (subseq k) *
        ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖hProduct k‖) atTop (𝓝 0) ∧
      Filter.limsup
        (fun k => ((∫ y, inner ℝ (xiSeq k y)
          (Gm (uSeq k) y - Gm u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d : ℝ) : EReal)) atTop ≤ 0);
      C12Output

private def c14RN168cC7Source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (epsilon : ℕ → ℝ) (uSource : ℕ → d.X) (duSource : ℕ → d.XStar) (USource : ℕ → ℝ → d.H) : Prop :=
  ∀ j,
      ContinuousOn (USource j) (Set.Icc 0 d.T) ∧ USource j 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        USource j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uSource j) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, duSource j t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (uSource j) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, duSource j t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y)) (Gm w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (uSource j) y - d.psiExtension y) * P w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private theorem c14RN168c_selected_penalty_equation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (subseq : ℕ → ℕ)
    (uSource : ℕ → d.X) (duSource : ℕ → d.XStar)
    (muSource : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (USource : ℕ → ℝ → d.H)
    (xiSource : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hSourceFlux : ∀ j, xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y))
    (hC7Source : c14RN168cC7Source d P Gm epsilon uSource duSource USource)
    (hSourceMu : ∀ j, muSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uSource j) y - d.psiExtension y))
    (_hSelectedU : ∀ k, uSeq k = uSource (subseq k))
    (hSelectedDu : ∀ k, duSeq k = duSource (subseq k))
    (hSelectedMu : ∀ k, muSeq k = muSource (subseq k))
    (hSelectedXi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiSource (subseq k)) :
    ∀ k,
      (∫ t, duSeq k t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm (uSeq k-u)) -
          ∫ y, muSeq k y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  intro k
  let j := subseq k
  let w : d.X := uSeq k-u
  let rawBeta : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
      (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P (uSource j) y - d.psiExtension y)
  let D : ℝ := ∫ t, duSource j t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let Q : ℝ := ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let rawFlux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y)
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hxi : xiSeq k =ᵐ[μ] rawFlux := by
    filter_upwards [hSelectedXi k, hSourceFlux j] with y hselected hsource
    calc
      xiSeq k y = xiSource j y := hselected
      _ = rawFlux y := hsource
  have hrho : muSeq k =ᵐ[μ] fun y => -rawBeta y := by
    have hselectedAE : muSeq k =ᵐ[μ] muSource j :=
      Lp.ext_iff.mp (hSelectedMu k)
    filter_upwards [hselectedAE, hSourceMu j] with y hselected hsource
    calc
      muSeq k y = muSource j y := hselected
      _ = -rawBeta y := by simpa only [rawBeta] using hsource
  have hsourceEquation := (hC7Source j).2.2.2.2 w
  have hsourceEquation' :
      D + (∫ y, (inner ℝ (rawFlux y) (Gm w y) + rawBeta y * P w y)
        ∂μ) = Q := by
    simpa only [D, Q, rawFlux, rawBeta, μ] using hsourceEquation
  have hp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_source_test_equation_top μ p (xiSeq k)
    (Gm w) (muSeq k) (P w) rawFlux rawBeta hxi hrho D Q hsourceEquation'
  have hD :
      (∫ t, duSeq k t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) = D := by
    dsimp [D]
    exact congrArg (fun z : d.XStar =>
      ∫ t, z t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) (hSelectedDu k)
  calc
    (∫ t, duSeq k t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm w) -
          ∫ y, muSeq k y * P w y ∂μ =
      D + PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm w) -
        ∫ y, muSeq k y * P w y ∂μ := by
          exact congrArg (fun z : ℝ =>
            z + PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm w) -
              ∫ y, muSeq k y * P w y ∂μ) hD
    _ = Q := hp

private def c14RN168cC11ContactOutput
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (du : d.XStar)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : Prop :=
  (∀ L : StrongDual ℝ d.X,
    Tendsto (fun k => L (uSeq k)) atTop (𝓝 (L u)))
  ∧ (∀ g : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    Tendsto (fun k => ∫ y, (muSeq k) y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
      (𝓝 (∫ y, mu y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)))
  ∧ (
    ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
        Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => if ht : t ∈ Set.Ioo 0 d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
  ∧ (∀ (w : d.V) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
  ∧ (U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
  ∧ (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ d.psiExtension y)
  ∧ (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
  ∧ (∀ v : d.X,
    (∫ t, (du).1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (xi y) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
    ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)


private def c14RN168cPenaltyEquation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X) (duSeq : ℕ → d.XStar)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ k,
    (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm (uSeq k-u)) -
        ∫ y, muSeq k y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
    ∫ y, d.q y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private def c14RN168cLimitEquation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (du : d.XStar)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ v : d.X,
    (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (xi y) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
    ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private def c14RN168cReactionIdentity
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar) (du : d.XStar)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ k,
    ((∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    ∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
    ∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private theorem c14RN168c_reactionPointwise
    (a b c z : ℝ) (hz : z = c) :
    (a-b) * c = a*z-b*z := by
  rw [hz]
  ring

private theorem c14RN168c_limitPairingSplit
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v : d.X) (du : d.XStar)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hq : Integrable (fun y => d.q y * P v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmu : Integrable (fun y => mu y * P v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hEq : (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (xi y) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Analysis.Internal.fluxLpPairing p xi (Gm v) =
      (∫ y, d.q y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        ∫ y, mu y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  have hsplit :
      (∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ y, d.q y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, mu y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    calc
      (∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, (d.q y * P v y + mu y * P v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := integral_add hq hmu
  calc
    (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Analysis.Internal.fluxLpPairing p xi (Gm v) =
      (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xi y) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
          exact congrArg (fun z : ℝ =>
            (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z)
            (PParabolic.Analysis.Internal.fluxLpPairing_apply p xi (Gm v))
    _ = (∫ y, d.q y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, mu y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hEq.trans hsplit

private theorem c14RN168c_reactionIntegral
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (k : ℕ)
    (hPSub : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      P (uSeq k-u) y = P (uSeq k) y - P u y)
    (hmuSeq : Integrable (fun y => muSeq k y * P (uSeq k-u) y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmu : Integrable (fun y => mu y * P (uSeq k-u) y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, muSeq k y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        ∫ y, mu y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hAE :
      (fun y => (muSeq k y-mu y) * (P (uSeq k) y-P u y)) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => muSeq k y * P (uSeq k-u) y - mu y * P (uSeq k-u) y) := by
    filter_upwards [hPSub] with y hy
    exact c14RN168c_reactionPointwise (muSeq k y) (mu y)
      (P (uSeq k) y-P u y) (P (uSeq k-u) y) hy
  calc
    (∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (muSeq k y * P (uSeq k-u) y - mu y * P (uSeq k-u) y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae hAE
    _ = _ := integral_sub hmuSeq hmu

private theorem c14RN168c_fluxTermPair
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSeq xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq u : d.X) :
    (∫ y, inner ℝ (xiSeq y-xi y) (Gm uSeq y-Gm u y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq-xi) (Gm (uSeq-u)) := by
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  have hgradSub : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Gm (uSeq-u) y = Gm uSeq y-Gm u y := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_map_sub_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) Gm uSeq u
  calc
    (∫ y, inner ℝ (xiSeq y-xi y) (Gm uSeq y-Gm u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, inner ℝ ((xiSeq-xi) y) (Gm uSeq y-Gm u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub xiSeq xi] with y hy
      exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (Gm uSeq y-Gm u y))
        hy.symm
    _ = ∫ y, inner ℝ ((xiSeq-xi) y) (Gm (uSeq-u) y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      apply integral_congr_ae
      filter_upwards [hgradSub] with y hy
      exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ ((xiSeq-xi) y) z)
        hy.symm
    _ = PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq-xi) (Gm (uSeq-u)) :=
      (PParabolic.Analysis.Internal.fluxLpPairing_apply p (xiSeq-xi) (Gm (uSeq-u))).symm

private theorem c14RN168c_subtractEquations
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar) (du : d.XStar)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqIntegrable : ∀ k,
      Integrable (fun y => d.q y * P (uSeq k-u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hPenEq : c14RN168cPenaltyEquation d P Gm uSeq u duSeq xiSeq muSeq)
    (hLimitEq : c14RN168cLimitEquation d P Gm du xi mu) :
    c14RN168cReactionIdentity d P Gm uSeq u duSeq du xiSeq xi muSeq mu := by
  intro k
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let w : d.X := uSeq k-u
  let qInt : ℝ := ∫ y, d.q y * P w y ∂μ
  let muSeqInt : ℝ := ∫ y, muSeq k y * P w y ∂μ
  let muInt : ℝ := ∫ y, mu y * P w y ∂μ
  let pairSeq : ℝ := PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm w)
  let pairLimit : ℝ := PParabolic.Analysis.Internal.fluxLpPairing p xi (Gm w)
  have hqInt : Integrable (fun y => d.q y * P w y) μ := by
    simpa only [μ, w] using hqIntegrable k
  have hmuSeqDual : MemLp (muSeq k : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    (Lp.memLp (muSeq k)).mono_exponent le_top
  have hmuDual : MemLp (mu : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    (Lp.memLp mu).mono_exponent le_top
  have hmuSeqInt : Integrable (fun y => muSeq k y * P w y) μ :=
    hmuSeqDual.integrable_mul (Lp.memLp (P w))
  have hmuInt : Integrable (fun y => mu y * P w y) μ :=
    hmuDual.integrable_mul (Lp.memLp (P w))
  have hLimitEquation :
      (∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + pairLimit = qInt + muInt := by
    simpa only [qInt, muInt, pairLimit, μ, w] using
      c14RN168c_limitPairingSplit d P Gm w du xi mu hqInt hmuInt (hLimitEq w)
  have hSeqInt :
      (∫ t, duSeq k t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + pairSeq - muSeqInt = qInt := by
    simpa only [qInt, muSeqInt, pairSeq, μ, w] using hPenEq k
  have hPSub : ∀ᵐ y ∂μ, P w y = P (uSeq k) y - P u y := by
    change ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      P (uSeq k-u) y = P (uSeq k) y - P u y
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_map_sub_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) P (uSeq k) u
  have hReaction := c14RN168c_reactionIntegral d P uSeq u muSeq mu k hPSub
    hmuSeqInt hmuInt
  have hpairSub := congrArg (fun F : Lp (PParabolic.HilbertVec n) p.q μ →L[ℝ] ℝ =>
    F (Gm w)) (map_sub (PParabolic.Analysis.Internal.fluxLpPairing p) (xiSeq k) xi)
  have hFluxMap : pairSeq-pairLimit =
      PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k-xi) (Gm w) := hpairSub.symm
  have hFluxTerm :
      (∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y) ∂μ) =
        PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k-xi) (Gm w) := by
    simpa only [μ, w] using c14RN168c_fluxTermPair d Gm (xiSeq k) xi
      (uSeq k) u
  have hFluxTerm' :
      (∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y) ∂μ) =
        pairSeq-pairLimit := by
    calc
      _ = PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k-xi) (Gm w) := hFluxTerm
      _ = pairSeq-pairLimit := hFluxMap.symm
  calc
    ((∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y) ∂μ =
        ((∫ t, duSeq k t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
          ∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (pairSeq-pairLimit) := by
            exact congrArg (fun z : ℝ =>
              (∫ t, duSeq k t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
                ∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T + z) hFluxTerm'
    _ = muSeqInt-muInt := by
      dsimp [qInt, muSeqInt, muInt] at hSeqInt hLimitEquation
      linarith [hSeqInt, hLimitEquation]
    _ = ∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y) ∂μ := hReaction.symm

private theorem c14RN168c_psiMemLp
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.psiExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hpsiContinuous : ContinuousOn d.psiExtension (closure d.Q) :=
    d.psiExtension_smooth.continuous.continuousOn
  obtain ⟨Cpsi, _, hpsiBound⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d d.psiExtension hpsiContinuous
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hself : ∀ᵐ y ∂μ, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  apply MemLp.of_bound d.psiExtension_smooth.continuous.measurable.aestronglyMeasurable Cpsi
  filter_upwards [hself] with y hy
  exact hpsiBound y (subset_closure hy)

private theorem c14RN168c_obstacleGapMemLpQ
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) :
    MemLp (fun y => P u y-d.psiExtension y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let psiLp : Lp ℝ p.q μ := (c14RN168c_psiMemLp d).toLp d.psiExtension
  have hpsiLp : (psiLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] d.psiExtension :=
    (c14RN168c_psiMemLp d).coeFn_toLp
  let gapLp : Lp ℝ p.q μ := P u-psiLp
  have hgapAE : (gapLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ]
      fun y => P u y-d.psiExtension y := by
    filter_upwards [Lp.coeFn_sub (P u) psiLp, hpsiLp] with y hsub hpsi
    calc
      gapLp y = P u y-psiLp y := hsub
      _ = P u y-d.psiExtension y := congrArg (fun z : ℝ => P u y-z) hpsi
  exact (memLp_congr_ae hgapAE).mp (Lp.memLp gapLp)

private theorem c14RN168c_obstacleGapMemLpOne
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) :
    MemLp (fun y => P u y-d.psiExtension y) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  exact (c14RN168c_obstacleGapMemLpQ d P u).mono_exponent
    (show 1 ≤ p.q from p.q_one_lt.le)

private theorem c14RN168c_liminf_nonneg
    (a : ℕ → ℝ)
    (hEventually : ∀ ε, 0 < ε → ∀ᶠ k in atTop, a k > -ε) :
    (0 : EReal) ≤ Filter.liminf (fun k => (a k : EReal)) atTop := by
  apply (Filter.le_liminf_iff).2
  intro z hz
  obtain ⟨s, hzs, hsz⟩ := EReal.exists_between_coe_real hz
  have hs : s < 0 := EReal.coe_lt_coe_iff.mp hsz
  have he := hEventually (-s) (by linarith)
  filter_upwards [he] with k hk
  have hsk : s ≤ a k := by linarith
  exact hzs.trans_le (EReal.coe_le_coe_iff.mpr hsk)


/-- The selected penalized equation, stated directly in the source carriers. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_selected_penalty_equation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (subseq : ℕ → ℕ)
    (uSource : ℕ → d.X) (duSource : ℕ → d.XStar)
    (muSource : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (USource : ℕ → ℝ → d.H)
    (xiSource : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hSourceFlux : ∀ j, xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y))
    (hC7Source : ∀ j,
      ContinuousOn (USource j) (Set.Icc 0 d.T) ∧ USource j 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        USource j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uSource j) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, duSource j t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (uSource j) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, duSource j t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y)) (Gm w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (uSource j) y - d.psiExtension y) * P w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hSourceMu : ∀ j, muSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uSource j) y - d.psiExtension y))
    (_hSelectedU : ∀ k, uSeq k = uSource (subseq k))
    (hSelectedDu : ∀ k, duSeq k = duSource (subseq k))
    (hSelectedMu : ∀ k, muSeq k = muSource (subseq k))
    (hSelectedXi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiSource (subseq k)) :
    ∀ k,
      (∫ t, duSeq k t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm (uSeq k-u)) -
          ∫ y, muSeq k y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hC7 : Wiener.Resolutivity.Obstacle.c14RN168cC7Source d P Gm epsilon uSource duSource USource := by
    change ∀ j, _
    exact hC7Source
  have h := Wiener.Resolutivity.Obstacle.c14RN168c_selected_penalty_equation d P Gm epsilon subseq
    uSource duSource muSource USource xiSource uSeq u duSeq xiSeq muSeq
    hSourceFlux hC7 hSourceMu _hSelectedU hSelectedDu hSelectedMu hSelectedXi
  change ∀ k,
      (∫ t, duSeq k t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm (uSeq k-u)) -
          ∫ y, muSeq k y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d at h
  exact h

/-- Subtracting the two weak equations gives the stated reaction identity. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_subtract_equations
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar) (du : d.XStar)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqIntegrable : ∀ k,
      Integrable (fun y => d.q y * P (uSeq k-u) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hPenEq : ∀ k,
      (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (Gm (uSeq k-u)) -
          ∫ y, muSeq k y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P (uSeq k-u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hLimitEq : ∀ v : d.X,
      (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xi y) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∀ k,
      ((∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (muSeq k y-mu y) * (P (uSeq k) y-P u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hPen : Wiener.Resolutivity.Obstacle.c14RN168cPenaltyEquation d P Gm uSeq u duSeq xiSeq muSeq :=
    hPenEq
  have hLim : Wiener.Resolutivity.Obstacle.c14RN168cLimitEquation d P Gm du xi mu :=
    hLimitEq
  have h := Wiener.Resolutivity.Obstacle.c14RN168c_subtractEquations d P Gm uSeq u duSeq du xiSeq xi
    muSeq mu hqIntegrable hPen hLim
  change Wiener.Resolutivity.Obstacle.c14RN168cReactionIdentity d P Gm uSeq u duSeq du xiSeq xi muSeq mu at h
  exact h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_q
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) :
    MemLp (fun y => P u y - d.psiExtension y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  Wiener.Resolutivity.Obstacle.c14RN168c_obstacleGapMemLpQ d P u

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_one
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) :
    MemLp (fun y => P u y - d.psiExtension y) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  Wiener.Resolutivity.Obstacle.c14RN168c_obstacleGapMemLpOne d P u

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_liminf_nonneg
    (a : ℕ → ℝ)
    (hEventually : ∀ ε, 0 < ε → ∀ᶠ k in atTop, a k > -ε) :
    (0 : EReal) ≤ Filter.liminf (fun k => (a k : EReal)) atTop :=
  Wiener.Resolutivity.Obstacle.c14RN168c_liminf_nonneg a hEventually

end Wiener.Resolutivity.Obstacle
end
