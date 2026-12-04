/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyBoundsCore
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The uniform bounds for a family of abstract Euler rows. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsGraphNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsDualNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsGraphNormedAdd d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsGraphNormedAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsGraphNormedSpace d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXStarNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsDualNormed d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXStarMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXStarNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsDualNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar := (PParabolic.Existence.Internal.Existence.Rothe.rn208jBoundsXStarSpace d).toModule

/-- All four source family components obey the common norm bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_bounds {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (hC : 0 ≤ C) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : d.X →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hfamily : ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    ∀ j, ‖bar j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
      ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
      ‖der j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
      ‖b j‖ ≤ max C (Real.rpow C (1 / p.val)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.c6_joint_family_norm_bounds d epsilon he C hC u bar hat b der flux err
    Pmap Gmap ⟨hmaps, hfamily⟩

end Wiener.Existence.Rothe
end
