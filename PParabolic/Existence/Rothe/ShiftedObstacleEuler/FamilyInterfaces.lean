/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.Types
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Joint Euler equations and the data carried by a complete family row. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle
noncomputable section

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointGraphNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointDualNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The initial knot and all cell equations in one abstract Euler row. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointEulerFields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Prop :=
  u 0 = 0 ∧ ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k

/-- One abstract Euler family row with common value and gradient maps. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ) (j : ℕ)
    (u : Fin ((j + 1) + 1) → d.V) (barX hatX : d.X)
    (bN dN : d.XStar)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)) : Prop :=
  PParabolic.Existence.Internal.Existence.Rothe.c6JointEulerFields d epsilon he (j + 1) (Nat.le_add_left 1 j) u ∧
  ((↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) u) ∧
  ((fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) u) ∧
  ((↑bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d (j + 1) (Nat.le_add_left 1 j)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he (j + 1) (Nat.le_add_left 1 j) u)) ∧
  ((↑dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d (j + 1) (Nat.le_add_left 1 j) u) ∧
  ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
    (fun y => PParabolic.RotheData.fullF d y (Gmap barX y))) ∧
  ((↑err : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) u t -
      PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) u t))) ∧
  (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _⟩
      (fun k : Fin (j + 1) =>
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u) k.succ)‖ ^ 2) +
    ∑ k : Fin (j + 1),
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u) k.succ - (u) k.castSucc)‖ ^ 2) +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
  ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
  ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
    ∑ k : Fin (j + 1),
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u) k.succ - (u) k.castSucc)‖ ^ 2 ∧
  (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
    ∑ k : Fin (j + 1),
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u) k.succ - (u) k.castSucc)‖ ^ 2 ≤
        C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j)

/-- Project the Euler equations from one complete family row. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRows_eulerFields {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hfamily : ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointEulerFields d epsilon he (j + 1)
      (Nat.le_add_left 1 j) (u j) := by
  intro j
  exact (hfamily j).1

end Wiener.Existence.Rothe
end
