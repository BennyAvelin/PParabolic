/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
open MeasureTheory
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6GraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6GraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualSpaceInstance {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The full abstract field evaluated along the right-continuous Euler path. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
  PParabolic.RotheData.fullF d y
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : d.V → PParabolic.FunctionSpaces.ValueLp d.D :=
  PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d v =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v := rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion_sub {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (v - w) = PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d v - PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d w := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion_apply, PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion_apply, PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion_apply]
  exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_sub v w

/-- The dual carrier is named to keep its source path identities folded. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Type :=
  d.XStar

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualToFun {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (z : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualSpace d) : ℝ → StrongDual ℝ d.V :=
  (show d.XStar from z)

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (z : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualSpace d) : ℝ :=
  ‖(show d.XStar from z)‖

/-- The source time-dual element associated with the original forcing `q`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  initial_eq : u 0 = 0
  cell_eq : ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (barX : d.X) where
  holds : (↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hatX : d.X) where
  holds : (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotMaximum {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : ℝ :=
  Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
    (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2)

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ)
    (u : Fin (N + 1) → d.V) : ℝ :=
  ∑ k : Fin N,
    ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantPathStage (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) (CI : ℝ) where
  estimate :
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V),
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u →
      ∃ (barX hatX : d.X),
        PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX ∧
        PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX ∧
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CI

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerBPathOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  value : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualSpace d
  path : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualToFun d value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDPathOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  value : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualSpace d
  stepPath : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualToFun d value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDDecompositionOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (value : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualSpace d) where
  path : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualToFun d value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN
        (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t -
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t)

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDualOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) where
  b : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerBPathOutput d epsilon he N hN u
  dOutput : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDPathOutput d epsilon he N hN u
  dDecomposition : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDDecompositionOutput d epsilon he N hN u dOutput.value

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerFluxOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (CI : ℝ)
    (dual : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDualOutput d epsilon he N hN u) where
  flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d)
  path : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u
  norm_bound : PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm d dual.b.value +
    PParabolic.Existence.Internal.Existence.Rothe.eulerC6DualNorm d dual.dOutput.value + ‖flux‖ ≤ CI

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerErrorOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) where
  err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)
  path : (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
      PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t))
  exact_error : ‖err‖ ^ 2 = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
    PParabolic.Existence.Internal.Existence.Rothe.eulerC6KnotIncrements d N u

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (CI : ℝ) where
  dual : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerDualOutput d epsilon he N hN u
  flux : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerFluxOutput d epsilon he N hN u CI dual
  error : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerErrorOutput d N hN u

def _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxEstimateType (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) (CI : ℝ) : Type :=
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V),
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u →
      ∀ (barX hatX : d.X),
        PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6BarPathID d N hN u barX →
        PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6HatPathID d N hN u hatX →
        PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxOutput d epsilon he N hN u CI

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxStage (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) (CI : ℝ) where
  estimate : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxEstimateType p d CI

structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantWitness (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.RotheData n p) (CI : ℝ) where
  pathStage : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantPathStage p d CI
  fluxStage : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerInterpolantFluxStage p d CI

end Wiener.Existence.Rothe
end
