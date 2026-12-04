/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import Mathlib.Analysis.InnerProductSpace.Calculus

import PParabolic.Elliptic.Explicit.SquaredRadialDatum

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace PParabolic.Internal.TierE

/-- The squared
Euclidean spatial length used as the elliptic datum. -/
def te_e2a_squaredDatum {n : ℕ} (x : Space n) : ℝ :=
  PParabolic.spatialLength x ^ 2

/-- The real continuous
boundary datum obtained by restricting the squared spatial length to the
frontier. -/
def te_e2a_frontierDatum {n : ℕ} (D : Set (Space n)) :
    ContinuousMap (frontier D) ℝ :=
  ⟨fun z => te_e2a_squaredDatum z.1,
    (PParabolic.Analysis.continuous_spatialLength.pow 2).comp continuous_subtype_val⟩

/-- Evaluate the
frontier datum at its defining spatial point. -/
@[simp] theorem te_e2a_frontierDatum_apply {n : ℕ} (D : Set (Space n))
    (z : frontier D) :
    te_e2a_frontierDatum D z = te_e2a_squaredDatum z.1 := PParabolic.Elliptic.squared_radial_frontier_datum_apply D z

/-- The squared datum has its coordinate
polynomial form, is nonnegative and vanishes only at the origin, is smooth,
has the stated continuous frontier restriction, and has on every bounded open
domain a `W1pFunction` witness whose physical gradient is exactly
`2 • PParabolic.HilbertVec.ofVec x`. -/
theorem te_e2a_datum {n : ℕ} :
    (∀ x : Space n, te_e2a_squaredDatum x = ∑ i, x i ^ 2) ∧
    (∀ x : Space n, 0 ≤ te_e2a_squaredDatum x) ∧
    (∀ x : Space n, te_e2a_squaredDatum x = 0 ↔ x = 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) (te_e2a_squaredDatum (n := n)) ∧
    (∀ D : Set (Space n), ∀ z : frontier D,
      te_e2a_frontierDatum D z = te_e2a_squaredDatum z.1) ∧
    (∀ (p : PParabolic.Exponent) (D : Set (Space n)),
      IsOpen D → Bornology.IsBounded D →
      ∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q,
        u.toFun = te_e2a_squaredDatum ∧
        ∀ x : Space n,
          PParabolic.HilbertVec.ofVec (u.grad x) =
            (2 : ℝ) • PParabolic.HilbertVec.ofVec x) := PParabolic.Elliptic.squared_radial_datum_spec (n := n)
end PParabolic.Internal.TierE
