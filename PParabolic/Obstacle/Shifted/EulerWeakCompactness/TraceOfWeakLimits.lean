/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Analysis.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import PParabolic.FunctionSpaces.ParabolicSobolev.Reflexive
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny

public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TailBundle
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.EpsilonTail
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.PreservationOfObstacleBarrier
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations

import PParabolic.Obstacle.Shifted.EulerWeakCompactness.AbstractEnergyPathConstruction
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TraceDerivativeRestriction
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.SourcePathFamily
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.AbstractWeakLimits
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ExtendWeakLimit
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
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
open scoped ENNReal Topology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Core_CDataXModule
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Core_SourceMixedGraphNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Core_SourceMixedGraphNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD


@[instance_reducible] private def c11CoreEvoDualNormed {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 T) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD) ⟨p.dual.q_one_lt.le⟩

@[instance_reducible] private def c11CoreEvoDualScalar {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 T) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD) ⟨p.dual.q_one_lt.le⟩

@[instance_reducible] private def c11CoreEvoDualScalarModule {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) :=
  @NormedSpace.toModule ℝ _ inferInstance
    (c11CoreEvoDualNormed p hD T).toSeminormedAddCommGroup (c11CoreEvoDualScalar p hD T)

@[instance_reducible] private def c11CoreSourceDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedSpace d)

private def c11CoreRestrictV {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T u

private def c11CoreRestrictDual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (du : d.XStar) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T du

private theorem c11CoreDerivative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, c11CoreRestrictDual d du t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (c11CoreRestrictV d u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_derivative_restriction d u du (c11CoreRestrictV d u)
    (c11CoreRestrictDual d du) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_v_restriction_rep d u).symm
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_dual_restriction_rep d du).symm hderiv

private theorem c11CoreAeMap {α β γ : Type*} {f : Filter α} {a b : α → β}
    (h : a =ᶠ[f] b) (J : β → γ) :
    (fun t => J (a t)) =ᶠ[f] (fun t => J (b t)) :=
  h.mono (fun _ ht => congrArg J ht)

private theorem c11CoreValueWeak {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (uLimit : d.X)
    (huWeak : ∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L uLimit))) :
    (fun {P : Prop} (_proof : P) => P) (
@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_weak_restriction d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T u uLimit huWeak
    ) :=
@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_weak_restriction d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T u uLimit huWeak

private theorem c11CoreDualWeak {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (du : ℕ → d.XStar) (duLimit : d.XStar)
    (hduWeak : ∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun j => L (du j)) atTop (𝓝 (L duLimit))) :
    (fun {P : Prop} (_proof : P) => P) (
@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_weak_restriction (StrongDual ℝ d.V)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T du duLimit hduWeak
    ) :=
@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_weak_restriction (StrongDual ℝ d.V)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T du duLimit hduWeak

private theorem c11CoreSourceRep {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (uLimit : d.X) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (c11CoreRestrictV d uLimit t)) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hs : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T uLimit t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => J (uLimit.1 t.val)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T uLimit)
  have hv : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (uLimit.1 t.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => J (c11CoreRestrictV d uLimit t)) :=
    c11CoreAeMap (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_v_restriction_rep d uLimit).symm J
  exact hs.trans hv

private theorem c11CoreApply {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (uLimit : d.X) (duLimit : d.XStar)
    (A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H)) (B : ℝ) :
    (fun {P : Prop} (_proof : P) => P) (
@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_abstract_source_limits d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) p d.T d.T_pos
    (c11CoreRestrictV d uLimit) (c11CoreRestrictDual d duLimit)
    (fun j => c11CoreRestrictV d (u j)) (fun j => c11CoreRestrictDual d (du j))
    A B U (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit : ℝ → d.H)
    ) :=
@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_abstract_source_limits d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) p d.T d.T_pos
    (c11CoreRestrictV d uLimit) (c11CoreRestrictDual d duLimit)
    (fun j => c11CoreRestrictV d (u j)) (fun j => c11CoreRestrictDual d (du j))
    A B U (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit : ℝ → d.H)

private def c11CoreStatement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  ∀    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (U : ℕ → ℝ → d.H)
    (uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (B : ℝ)
    (_hCont : ∀ j, ContinuousOn (U j) (Set.Icc 0 d.T))
    (_hZero : ∀ j, U j 0 = 0)
    (_hRep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t)
    (_hDerivative : ∀ j (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, (du j).1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (_huWeak : ∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L uLimit)))
    (_hduWeak : ∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun j => L (du j)) atTop (𝓝 (L duLimit)))
    (_hLimitDerivative : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duLimit.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (_hBound : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), ‖U j t.val‖ ≤ B) ,
    ∃ ULimit : ℝ → d.H,
      ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
        Tendsto (fun j => L (U j t)) atTop (𝓝 (L (ULimit t))))

private theorem c11CoreProof {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    c11CoreStatement d := by
  unfold c11CoreStatement
  intro u du U uLimit duLimit B hCont hZero hRep hDerivative huWeak hduWeak hLimitDerivative hBound
  have hFamily := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_source_path_family d u du U B hCont hZero hRep hDerivative hBound
  let A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H) := Classical.choose hFamily
  have hs := Classical.choose_spec hFamily
  have hV := c11CoreValueWeak d u uLimit huWeak
  have hD := c11CoreDualWeak d du duLimit hduWeak
  have hDeriv := c11CoreDerivative d uLimit duLimit hLimitDerivative
  have hRep := c11CoreSourceRep d uLimit
  exact c11CoreApply d u du U uLimit duLimit A B
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hV hD hDeriv hRep

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_of_source_limits {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (U : ℕ → ℝ → d.H)
    (uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (B : ℝ)
    (hCont : ∀ j, ContinuousOn (U j) (Set.Icc 0 d.T))
    (hZero : ∀ j, U j 0 = 0)
    (hRep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t)
    (hDerivative : ∀ j (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, (du j).1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (huWeak : ∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L uLimit)))
    (hduWeak : ∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun j => L (du j)) atTop (𝓝 (L duLimit)))
    (hLimitDerivative : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duLimit.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hBound : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), ‖U j t.val‖ ≤ B) :
    ∃ ULimit : ℝ → d.H,
      ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
        Tendsto (fun j => L (U j t)) atTop (𝓝 (L (ULimit t)))) := by
  exact Wiener.Resolutivity.Obstacle.c11CoreProof d u du U uLimit duLimit B hCont hZero hRep hDerivative
    huWeak hduWeak hLimitDerivative hBound

end Wiener.Resolutivity.Obstacle
end
