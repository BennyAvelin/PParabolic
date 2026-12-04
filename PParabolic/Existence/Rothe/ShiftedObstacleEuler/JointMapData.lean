/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.JointMaps
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyInterfaces
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Section identities for the joint value and gradient maps. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance (priority := 3000) _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointMapGraphNormedAdd {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance (priority := 3000) _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointMapGraphNormedSpace {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointMapFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointMapXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6JointMapGraphNormedAdd p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointMapXMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Existence.Rothe.c6JointMapXNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointMapXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6JointMapGraphNormedAdd p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.c6JointMapGraphNormedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointMapXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.c6JointMapXSpace d).toModule

/-- The joint value and gradient maps with their sectionwise graph identities. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (Pmap : d.X →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)) : Prop :=
  (∀ w : d.X,
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Pmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x) ∧
  (∀ w : d.X,
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap w (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.val t) x)

end Wiener.Existence.Rothe
end
