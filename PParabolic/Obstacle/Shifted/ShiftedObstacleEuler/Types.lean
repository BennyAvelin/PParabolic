/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.Analysis.Monotone.Surjectivity
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.Legacy.CDataEvolutionNorms
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.Types
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import PParabolic.FunctionSpaces.Sobolev.Energy.Space
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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

/-- The full cell operator, including the pivot term. -/
private def cDataEulerFullCellOperator {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (k : Fin N) : d.V → StrongDual ℝ d.V :=
  fun v => (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k

/-- The source shifted flux evaluated at the gradient of the actual piecewise
constant Euler interpolant. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
  PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6DataMatch {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius T : ℝ)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) (d : PParabolic.ShiftedObstacleData n p) where
  center_eq : d.center = center
  radius_eq : d.radius = radius
  time_eq : d.T = T
  coefficient_eq : ∀ y : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T},
    d.aExtension y.1 = aQ y
  delta_eq : d.delta = delta
  q_norm_eq : ‖d.q‖ = qNorm
  h_norm_eq : ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ = hNorm

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : d.V → PParabolic.FunctionSpaces.ValueLp d.D :=
  PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The dual carrier is named to keep its source path identities folded. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Type :=
  d.XStar

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualSpace d) : ℝ → StrongDual ℝ d.V :=
  (show d.XStar from z)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualSpace d) : ℝ :=
  ‖(show d.XStar from z)‖

/-- The source time-dual element associated with the original forcing `q`. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  initial_eq : u 0 = 0
  cell_eq : ∀ k : Fin N,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k

/-- The literal CData discrete equations are equivalent to the adapted
evolution-data equations. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerC6Relation_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u ↔
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation
        (↑d : PParabolic.RotheData n p) epsilon he N hN u := by
  constructor
  · intro h
    exact ⟨h.initial_eq, fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_step d epsilon he N hN u k (h.cell_eq k)⟩
  · intro h
    refine ⟨h.initial_eq, ?_⟩
    intro k
    have hl := congrArg₂ (fun a b : StrongDual ℝ d.V => a + b)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell_eq_eulerDCell d N hN u k)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerBCellAverage_toEvolutionData d epsilon he N hN u k)
    exact hl.trans ((h.cell_eq k).trans (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_qCellAverage d N hN k).symm)

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (barX : d.X) where
  holds : (↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hatX : d.X) where
  holds : (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotMaximum {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : ℝ :=
  Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
    (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (u : Fin (N + 1) → d.V) : ℝ :=
  ∑ k : Fin N,
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantPathStage (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (CI : ℝ) where
  estimate :
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u →
      ∃ (barX hatX : d.X),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u barX ∧
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u hatX ∧
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CI

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerBPathOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  value : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualSpace d
  path : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun d value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDPathOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  value : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualSpace d
  stepPath : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun d value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDDecompositionOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (value : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualSpace d) where
  path : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun d value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t)

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDualOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerBPathOutput d epsilon he N hN u
  dOutput : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDPathOutput d epsilon he N hN u
  dDecomposition : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDDecompositionOutput d epsilon he N hN u dOutput.value

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerFluxOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (CI : ℝ)
    (dual : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDualOutput d epsilon he N hN u) where
  flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  path : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u
  norm_bound : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm d dual.b.value +
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm d dual.dOutput.value + ‖flux‖ ≤ CI

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerErrorOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) where
  err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)
  path : (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t))
  exact_error : ‖err‖ ^ 2 = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (CI : ℝ) where
  dual : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDualOutput d epsilon he N hN u
  flux : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerFluxOutput d epsilon he N hN u CI dual
  error : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerErrorOutput d N hN u

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxEstimateType (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (CI : ℝ) : Type :=
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u →
      ∀ (barX hatX : d.X),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u barX →
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u hatX →
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxOutput d epsilon he N hN u CI

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxStage (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (CI : ℝ) where
  estimate : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxEstimateType p d CI

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantWitness (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (CI : ℝ) where
  pathStage : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantPathStage p d CI
  fluxStage : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxStage p d CI

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6Constants (p : PParabolic.Exponent) {n : ℕ}
    (center : PParabolic.Space n) (radius T : ℝ)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) where
  interpolantConstant : {CI : ℝ // 0 ≤ CI}


end Wiener.Resolutivity.Obstacle

end
