/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.CanonicalAdapter
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.JointMapData
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Canonical identification of a complete family of abstract Euler rows. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalGraphNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalDualNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalGraphNormedAdd d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalGraphNormedAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalGraphNormedSpace d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXStarNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalDualNormedAdd d)
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXStarMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXStarNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalDualNormedAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.c6FamilyCanonicalXStarSpace d).toModule

/-- The fixed uniquely determined Euler knots are a family solution. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_canonical {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)) (hn : 1 ≤ n)
    (Pmap : d.X →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (_hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hfamily : ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j) :=
  PParabolic.Existence.Internal.Existence.Rothe.rotheC6_canonical_of_joint_rows hn d epsilon he C u bar hat b der flux err Gmap hfamily

end Wiener.Existence.Rothe
end
