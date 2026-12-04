/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Normed.Module.Basic
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cDualDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_weak_reaction_cross_and_dual
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hWeakU : ∀ L : StrongDual ℝ d.X,
      Tendsto (fun k => L (uSeq k)) atTop (𝓝 (L u))) :
    (∃ L : StrongDual ℝ d.X,
      ∀ v : d.X,
        L v = ∫ y, mu y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Tendsto
      (fun k => ∫ y, mu y * (P (uSeq k) y - P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 0) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let hFactDual : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let hFactValue : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let hHolder : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let muPrimeMem : MemLp (mu : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    (Lp.memLp mu).mono_exponent le_top
  let muPrime : Lp ℝ p.dual.q μ := muPrimeMem.toLp (mu : PParabolic.Space n × ℝ → ℝ)
  have hmuPrime : (muPrime : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ]
      (mu : PParabolic.Space n × ℝ → ℝ) := muPrimeMem.coeFn_toLp
  let scalarPairing : Lp ℝ p.q μ →L[ℝ] ℝ :=
    (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.q p.dual.q).flip muPrime)
  let reactionFunctional : StrongDual ℝ d.X := scalarPairing.comp P
  have hScalarPairing (f : Lp ℝ p.q μ) : scalarPairing f =
      ∫ y, mu y * f y ∂μ := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.q p.dual.q
      f muPrime = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hmuPrime] with y hy
    rw [hy]
    exact mul_comm _ _
  have hReactionFunctional (v : d.X) : reactionFunctional v =
      ∫ y, mu y * P v y ∂μ := by
    change scalarPairing (P v) = _
    exact hScalarPairing (P v)
  have hReactionWeak : Tendsto
      (fun k => reactionFunctional (uSeq k-u)) atTop (𝓝 0) := by
    have h := (hWeakU reactionFunctional).sub_const (reactionFunctional u)
    have h0 : Tendsto
        (fun k => reactionFunctional (uSeq k) - reactionFunctional u) atTop
          (𝓝 0) := by
      simpa only [sub_self] using h
    have hmap (k : ℕ) : reactionFunctional (uSeq k-u) =
        reactionFunctional (uSeq k) - reactionFunctional u :=
      map_sub reactionFunctional (uSeq k) u
    exact Tendsto.congr' (Eventually.of_forall fun k => (hmap k).symm) h0
  have hReactionPair (k : ℕ) : reactionFunctional (uSeq k-u) =
      ∫ y, mu y * (P (uSeq k) y-P u y) ∂μ := by
    change scalarPairing (P (uSeq k-u)) = _
    calc
      scalarPairing (P (uSeq k-u)) =
          ∫ y, mu y * P (uSeq k-u) y ∂μ := hScalarPairing _
      _ = ∫ y, mu y * (P (uSeq k) y-P u y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_map_sub_ae μ P (uSeq k) u] with y hy
        exact congrArg (fun z : ℝ => mu y*z) hy
  refine ⟨⟨reactionFunctional, hReactionFunctional⟩, ?_⟩
  exact Tendsto.congr' (Eventually.of_forall hReactionPair) hReactionWeak


end Wiener.Resolutivity.Obstacle
end
