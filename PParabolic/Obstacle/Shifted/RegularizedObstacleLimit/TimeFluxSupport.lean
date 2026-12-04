/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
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
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.Equation.Operator.VectorMinty
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualLipschitzEstimate
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.FluxCore
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.SourceFlux
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cAuxXStarSpace d)

private theorem c14RN168c_pointwise_flux_monotone {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (delta : NNReal)
    (hs : p.val ≤ 2 → 0 < delta) (hd : 2 < p.val → delta = 0)
    (a z w : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z -
        PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () w) (z - w) := by
  by_cases h : z = w
  · subst w
    simp
  · exact (PParabolic.Existence.Internal.shiftedFlux_strict_mono hn p delta hs hd a z w h).le

private theorem c14RN168c_pointwise_flux_monotone_on {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (delta : NNReal)
    (hs : p.val ≤ 2 → 0 < delta) (hd : 2 < p.val → delta = 0)
    {α : Type*} (a : α → PParabolic.HilbertVec n) (y : α) (z w : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p delta a y z - PParabolic.Existence.Internal.shiftedFlux p delta a y w) (z - w) := by
  simpa only [PParabolic.Existence.Internal.shiftedFlux] using
    c14RN168c_pointwise_flux_monotone hn p delta hs hd (a y) z w

private theorem c14RN168c_time_pairing_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar) (du : d.XStar)
    (USeq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hExpansion : ∀ k,
      (∫ t, duSeq k t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (1 / 2 : ℝ) * ‖USeq k (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) -
          U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
        ∫ t, du t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    ∀ k,
      (∫ t, duSeq k t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T =
      (1 / 2 : ℝ) * ‖USeq k (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) -
        U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 := by
  intro k
  exact (sub_eq_iff_eq_add).2 (hExpansion k)

private def c14RN168c_closedPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : ℝ → d.H :=
  fun t => if ht : t ∈ Set.Icc 0 d.T then U ⟨t, ht.1, ht.2⟩ else 0

private theorem c14RN168c_closedPath_continuousOn {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    ContinuousOn (c14RN168c_closedPath d U) (Set.Icc 0 d.T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (Set.Icc 0 d.T).domRestrict (c14RN168c_closedPath d U) = U := by
    funext t
    simp [c14RN168c_closedPath]
  rw [heq]
  exact U.continuous

private theorem c14RN168c_closedPath_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    c14RN168c_closedPath d U 0 = U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) := by
  simp [c14RN168c_closedPath, PParabolic.FunctionSpaces.Evolution.initialTime, d.T_pos.le]

private theorem c14RN168c_closedPath_terminal {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    c14RN168c_closedPath d U d.T = U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) := by
  simp [c14RN168c_closedPath, PParabolic.FunctionSpaces.Evolution.terminalTime, d.T_pos.le]

private theorem c14RN168c_closedPath_interior {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (t : ℝ) (ht : t ∈ Set.Ioo 0 d.T) :
    c14RN168c_closedPath d U t =
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) := by
  have hIcc : t ∈ Set.Icc 0 d.T := ⟨ht.1.le, ht.2.le⟩
  have hsub : (⟨t, hIcc.1, hIcc.2⟩ : Set.Icc 0 d.T) =
      PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩ := by
    apply Subtype.ext
    rfl
  simp only [c14RN168c_closedPath, dif_pos hIcc]
  exact congrArg U hsub

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168c_integral_tendsto_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → Lp ℝ 1 μ)
    (hf : Tendsto (fun k => ‖f k‖) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, f k y ∂μ) atTop (𝓝 0) := by
  let I : Lp ℝ 1 μ →L[ℝ] ℝ := MeasureTheory.L1.integralCLM' ℝ
  have hf' : Tendsto f atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using hf
  have hmap : Tendsto (fun k => I (f k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (I.continuous.tendsto 0).comp hf'
  have hL1 : Tendsto (fun k => MeasureTheory.L1.integral (f k)) atTop
      (𝓝 0) := by
    simpa only [I, ← MeasureTheory.L1.integral_eq'] using hmap
  simpa only [← MeasureTheory.L1.integral_eq_integral] using hL1

/- The selected-limit and tested-equation limit conclusions are instantiated at their source subsequence. -/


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

private theorem c14RN168c_timeExpansion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (subseq : ℕ → ℕ) (uSource : ℕ → d.X)
    (duSource : ℕ → d.XStar) (USource : ℕ → ℝ → d.H)
    (uSeq : ℕ → d.X) (u : d.X) (duSeq : ℕ → d.XStar) (du : d.XStar)
    (USeq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (epsilon : ℕ → ℝ)
    (hC7Source : c14RN168cC7Source d P Gm epsilon uSource duSource USource)
    (hSelectedU : ∀ k, uSeq k = uSource (subseq k))
    (hSelectedDu : ∀ k, duSeq k = duSource (subseq k))
    (hSelectedPath : ∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
      USeq k t = USource (subseq k) t.val)
    (hRepLimit :
      ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
          Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo 0 d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
    (hDistLimit : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hInitial : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0) :
    ∀ k,
      (∫ t, duSeq k t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (1 / 2 : ℝ) * ‖USeq k (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) -
          U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
        ∫ t, du t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  intro k
  have hcSeq : ContinuousOn (USource (subseq k)) (Set.Icc 0 d.T) :=
    (hC7Source (subseq k)).1
  have hzSeq : USource (subseq k) 0 = 0 :=
    (hC7Source (subseq k)).2.1
  have haeSeq : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      USource (subseq k) t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uSource (subseq k)) t :=
    (hC7Source (subseq k)).2.2.1
  have hDistSeq : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duSource (subseq k) t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (uSource (subseq k)) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) :=
    (hC7Source (subseq k)).2.2.2.1
  have haeSeqSelected : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      USource (subseq k) t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uSeq k) t := by
    filter_upwards [haeSeq] with t ht
    have hsource : PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uSource (subseq k)) t =
        PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uSeq k) t :=
      congrArg (fun z : d.X => PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z t) (hSelectedU k).symm
    exact ht.trans hsource
  have haeU : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      c14RN168c_closedPath d U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t := by
    have hinside : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo 0 d.T :=
      self_mem_ae_restrict measurableSet_Ioo
    filter_upwards [hinside, hRepLimit] with t ht hrep
    have hpath := c14RN168c_closedPath_interior d U t ht
    have hconditional :
        (if h : t ∈ Set.Ioo 0 d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, h⟩) else 0) =
        c14RN168c_closedPath d U t := by
      rw [dif_pos ht]
      exact hpath.symm
    exact hconditional.symm.trans hrep.symm
  have hzeroU : c14RN168c_closedPath d U 0 = 0 := by
    rw [c14RN168c_closedPath_zero]
    exact hInitial
  have hdistSeqSelected : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duSeq k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (uSeq k) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
    intro w φ hφ hcompact hsupport
    calc
      (∫ t, duSeq k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ t, duSource (subseq k) t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
        exact congrArg (fun z : d.XStar =>
          ∫ t, z t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) (hSelectedDu k)
      _ = -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (uSource (subseq k)) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) :=
        hDistSeq w φ hφ hcompact hsupport
      _ = -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (uSeq k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
        let rhs : d.X → ℝ := fun z =>
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)
        exact congrArg rhs (hSelectedU k).symm
  have hexpand := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_difference_expansion d
    (uSeq k) u (duSeq k) du (USource (subseq k)) (c14RN168c_closedPath d U)
    hcSeq (c14RN168c_closedPath_continuousOn d U)
    hzSeq hzeroU haeSeqSelected haeU hdistSeqSelected hDistLimit
  have hendpointSeq :
      USource (subseq k) d.T =
        USeq k (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) := by
    exact (hSelectedPath k (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)).symm
  have hendpointU : c14RN168c_closedPath d U d.T =
      U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) :=
    c14RN168c_closedPath_terminal d U
  have hexpand' :
      (∫ t, duSeq k t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (1 / 2 : ℝ) * ‖USeq k (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) -
          U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
        ∫ t, du t ((uSeq k - u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    simpa only [hendpointSeq, hendpointU] using hexpand
  exact hexpand'

private theorem c14RN168c_timeFluxNonneg
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (subseq : ℕ → ℕ)
    (uSource : ℕ → d.X) (duSource : ℕ → d.XStar)
    (USource : ℕ → ℝ → d.H)
    (uSeq : ℕ → d.X) (u : d.X)
    (duSeq : ℕ → d.XStar) (du : d.XStar)
    (xiSource : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (USeq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hSourceFlux : ∀ j, xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y))
    (hC7Source : c14RN168cC7Source d P Gm epsilon uSource duSource USource)
    (hSelectedU : ∀ k, uSeq k = uSource (subseq k))
    (hSelectedDu : ∀ k, duSeq k = duSource (subseq k))
    (hSelectedPath : ∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
      USeq k t = USource (subseq k) t.val)
    (hSelectedXi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiSource (subseq k))
    (hFlux : xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y))
    (hRepLimit :
      ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
          Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo 0 d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
    (hDistLimit : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hInitial : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0) :
    (∀ k, 0 ≤
      (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    (∀ k, 0 ≤ ∫ y,
      inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hTimeExpansion := c14RN168c_timeExpansion d P Gm subseq
    uSource duSource USource uSeq u duSeq du USeq U epsilon hC7Source
    hSelectedU hSelectedDu hSelectedPath hRepLimit hDistLimit hInitial
  have hTime := c14RN168c_time_pairing_identity d uSeq u duSeq du USeq U hTimeExpansion
  have hTimeNonneg (k : ℕ) : 0 ≤
      (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [hTime k]
    positivity
  have hδsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hδdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hd := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hd
    exact hd
  have hxiSeqFlux (k : ℕ) : xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSeq k) y) := by
    filter_upwards [hSelectedXi k, hSourceFlux (subseq k)] with y hξ hsource
    calc
      xiSeq k y = xiSource (subseq k) y := hξ
      _ = PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (Gm (uSource (subseq k)) y) := hsource
      _ = PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSeq k) y) := by
        exact congrArg (fun z : d.X => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm z y))
          (hSelectedU k).symm
  have hFluxNonneg (k : ℕ) : 0 ≤
      ∫ y, inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_nonneg_of_ae
    have hFluxDiff : (fun y => xiSeq k y-xi y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSeq k) y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y)) := by
      filter_upwards [hxiSeqFlux k, hFlux] with y hySeq hyLimit
      calc
        xiSeq k y - xi y =
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSeq k) y) - xi y :=
          congrArg (fun z : PParabolic.HilbertVec n => z - xi y) hySeq
        _ = PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSeq k) y) -
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y) :=
          congrArg (fun z : PParabolic.HilbertVec n =>
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSeq k) y) - z) hyLimit
    filter_upwards [hFluxDiff] with y hy
    calc
      0 ≤ inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSeq k) y) -
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y))
          (Gm (uSeq k) y - Gm u y) :=
        c14RN168c_pointwise_flux_monotone_on d.dimension_pos p d.delta
          hδsing hδdeg d.aExtension y (Gm (uSeq k) y) (Gm u y)
      _ = inner ℝ (xiSeq k y - xi y) (Gm (uSeq k) y - Gm u y) := by
        exact congrArg (fun z : PParabolic.HilbertVec n =>
          inner ℝ z (Gm (uSeq k) y - Gm u y)) hy.symm
  exact ⟨hTimeNonneg, hFluxNonneg⟩



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_time_flux_support
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (subseq : ℕ → ℕ)
    (uSource : ℕ → d.X) (duSource : ℕ → d.XStar)
    (USource : ℕ → ℝ → d.H)
    (uSeq : ℕ → d.X) (u : d.X) (duSeq : ℕ → d.XStar) (du : d.XStar)
    (xiSource : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (USeq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hSourceFlux : ∀ j, xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm (uSource j) y))
    (_hC7Source : ∀ j,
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
    (hSelectedU : ∀ k, uSeq k = uSource (subseq k))
    (hSelectedDu : ∀ k, duSeq k = duSource (subseq k))
    (hSelectedPath : ∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
      USeq k t = USource (subseq k) t.val)
    (hSelectedXi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiSource (subseq k))
    (hFlux : xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm u y))
    (hRepLimit :
      ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
          Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo 0 d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
    (hDistLimit : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hInitial : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0) :
    (∀ k,
      (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (1/2 : ℝ) * ‖USeq k (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) -
          U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖^2 +
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    (∀ k, 0 ≤
      (∫ t, duSeq k t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du t ((uSeq k-u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    (∀ k, 0 ≤ ∫ y,
      inner ℝ (xiSeq k y-xi y) (Gm (uSeq k) y-Gm u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hC7 : Wiener.Resolutivity.Obstacle.c14RN168cC7Source d P Gm epsilon uSource duSource USource :=
    _hC7Source
  have hExpansion := Wiener.Resolutivity.Obstacle.c14RN168c_timeExpansion d P Gm subseq
    uSource duSource USource uSeq u duSeq du USeq U epsilon hC7
    hSelectedU hSelectedDu hSelectedPath hRepLimit hDistLimit hInitial
  have hTerms := Wiener.Resolutivity.Obstacle.c14RN168c_timeFluxNonneg d P Gm epsilon subseq
    uSource duSource USource uSeq u duSeq du xiSource xiSeq xi USeq U
    hSourceFlux hC7 hSelectedU hSelectedDu hSelectedPath hSelectedXi hFlux
    hRepLimit hDistLimit hInitial
  exact ⟨hExpansion, hTerms.1, hTerms.2⟩

end Wiener.Resolutivity.Obstacle
end
