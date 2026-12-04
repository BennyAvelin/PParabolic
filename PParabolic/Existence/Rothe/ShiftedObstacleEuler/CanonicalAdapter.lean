/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheUniqueEuler
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyInterfaces
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Identify Euler knots from a single row or a complete family of rows. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterGraphNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterDualNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterGraphNormedAdd d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterGraphNormedAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterGraphNormedSpace d)
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXStarNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterDualNormedAdd d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXStarMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXStarNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterDualNormedAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.c6AdapterXStarSpace d).toModule

/-- The knot sequence is determined by its abstract Euler fields. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6_canonical_of_euler {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hEuler : PParabolic.Existence.Internal.Existence.Rothe.c6JointEulerFields d epsilon he N hN u) :
    u = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he N hN :=
  PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_eq hn d epsilon he N hN u ⟨hEuler.1, hEuler.2⟩

/-- Apply the canonical Euler identification to every row of a family. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6_canonical_of_euler_family {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hEuler : ∀ j : ℕ,
      PParabolic.Existence.Internal.Existence.Rothe.c6JointEulerFields d epsilon he (j + 1) (Nat.le_add_left 1 j) (u j)) :
    ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j) := by
  intro j
  exact PParabolic.Existence.Internal.Existence.Rothe.rotheC6_canonical_of_euler hn d epsilon he (j + 1)
    (Nat.le_add_left 1 j) (u j) (hEuler j)

/-- Identify every knot sequence from complete abstract joint rows. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6_canonical_of_joint_rows {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hfamily : ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.rotheC6_canonical_of_euler_family hn d epsilon he u
    (PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRows_eulerFields d epsilon he C u bar hat b der flux err Gmap hfamily)

end Wiener.Existence.Rothe
end
