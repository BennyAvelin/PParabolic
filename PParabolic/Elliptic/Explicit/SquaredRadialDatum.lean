/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness

import PParabolic.Elliptic.EllipticBoundaryCaps
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The squared spatial norm as a smooth elliptic datum and its frontier restriction. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open PParabolic
open scoped ContDiff

namespace PParabolic.Elliptic

/-- The squared
Euclidean spatial length used as the elliptic datum. -/
def squaredRadialDatum {n : ℕ} (x : Space n) : ℝ :=
  PParabolic.spatialLength x ^ 2

/-- The real continuous boundary datum obtained by restricting the squared
spatial length to the frontier. -/
def squaredRadialFrontierDatum {n : ℕ} (D : Set (Space n)) :
    ContinuousMap (frontier D) ℝ :=
  ⟨fun z => squaredRadialDatum z.1,
    (PParabolic.Analysis.continuous_spatialLength.pow 2).comp continuous_subtype_val⟩

/-- Evaluate the frontier datum at its defining spatial point. -/
@[simp] theorem squared_radial_frontier_datum_apply {n : ℕ} (D : Set (Space n))
    (z : frontier D) :
    squaredRadialFrontierDatum D z = squaredRadialDatum z.1 := rfl

private theorem squared_datum_eq_sum_sq {n : ℕ} (x : Space n) :
    squaredRadialDatum x = ∑ i, x i ^ 2 := by
  change PParabolic.spatialLength x ^ 2 = _
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  exact PParabolic.HilbertVec.norm_sq_eq_sum_sq (PParabolic.HilbertVec.ofVec x)

private theorem squared_datum_cont_diff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (squaredRadialDatum (n := n)) := by
  have heq : squaredRadialDatum (n := n) =
      fun x : Space n => ‖PParabolic.HilbertVec.ofVecL n x‖ ^ 2 := by
    funext x
    change PParabolic.spatialLength x ^ 2 = _
    rw [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply]
  rw [heq]
  exact (PParabolic.HilbertVec.ofVecL n).contDiff.norm_sq ℝ

private theorem squared_datum_fderiv_basis {n : ℕ} (x : Space n)
    (i : Fin n) :
    fderiv ℝ (squaredRadialDatum (n := n)) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) = 2 * x i := by
  have heq : squaredRadialDatum (n := n) =
      fun y : Space n => ‖PParabolic.HilbertVec.ofVecL n y‖ ^ 2 := by
    funext y
    change PParabolic.spatialLength y ^ 2 = _
    rw [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply]
  have h := ((PParabolic.HilbertVec.ofVecL n).hasFDerivAt (x := x)).norm_sq
  rw [heq, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    PParabolic.HilbertVec.ofVecL_apply, innerSL_apply_apply]
  rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
  simp only [PParabolic.Analysis.Internal.spatialPairing,
    PParabolic.FunctionSpaces.Internal.basisVec_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, two_smul, two_mul]

private theorem squared_datum_physical_gradient {n : ℕ} (x : Space n) :
    PParabolic.HilbertVec.ofVec
        (fun i => fderiv ℝ (squaredRadialDatum (n := n)) x
          (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      (2 : ℝ) • PParabolic.HilbertVec.ofVec x := by
  apply PiLp.ext
  intro i
  simpa only [PParabolic.HilbertVec.ofVec, PiLp.toLp_apply,
    PiLp.smul_apply, smul_eq_mul] using squared_datum_fderiv_basis x i

/-- The squared datum has its coordinate
polynomial form, is nonnegative and vanishes only at the origin, is smooth,
has the stated continuous frontier restriction, and has on every bounded open
domain a `W1pFunction` witness whose physical gradient is exactly
`2 • PParabolic.HilbertVec.ofVec x`. -/
theorem squared_radial_datum_spec {n : ℕ} :
    (∀ x : Space n, squaredRadialDatum x = ∑ i, x i ^ 2) ∧
    (∀ x : Space n, 0 ≤ squaredRadialDatum x) ∧
    (∀ x : Space n, squaredRadialDatum x = 0 ↔ x = 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) (squaredRadialDatum (n := n)) ∧
    (∀ D : Set (Space n), ∀ z : frontier D,
      squaredRadialFrontierDatum D z = squaredRadialDatum z.1) ∧
    (∀ (p : PParabolic.Exponent) (D : Set (Space n)),
      IsOpen D → Bornology.IsBounded D →
      ∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q,
        u.toFun = squaredRadialDatum ∧
        ∀ x : Space n,
          PParabolic.HilbertVec.ofVec (u.grad x) =
            (2 : ℝ) • PParabolic.HilbertVec.ofVec x) := by
  refine ⟨squared_datum_eq_sum_sq, ?_, ?_,
    squared_datum_cont_diff n, ?_, ?_⟩
  · intro x
    rw [squared_datum_eq_sum_sq]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (x i)
  · intro x
    rw [squared_datum_eq_sum_sq]
    constructor
    · intro hsum
      apply funext
      intro i
      have hi_nonneg : 0 ≤ x i ^ 2 := sq_nonneg (x i)
      have hi_le : x i ^ 2 ≤ 0 := by
        rw [← hsum]
        exact Finset.single_le_sum
          (fun j hj => sq_nonneg (x j)) (Finset.mem_univ i)
      exact (sq_eq_zero_iff).mp (le_antisymm hi_le hi_nonneg)
    · intro hx
      subst x
      simp
  · intro D z
    rfl
  · intro p D hD hDb
    obtain ⟨u, hu, hgrad⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_smooth_lifting_w1p
        p hD hDb (squaredRadialDatum (n := n))
        (squared_datum_cont_diff n)
    refine ⟨u, hu, ?_⟩
    intro x
    rw [hgrad]
    exact squared_datum_physical_gradient x

end PParabolic.Elliptic

end
