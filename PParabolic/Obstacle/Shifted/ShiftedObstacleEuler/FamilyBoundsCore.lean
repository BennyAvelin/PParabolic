/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FamilyCanonical
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsStarNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208jC6BoundsStarSpace d).toModule

/-- Complete fixed family data with the same joint maps and sectionwise representatives. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyBoundsInput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d Pmap Gmap ∧
  ∀ j : ℕ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
    (b j) (der j) (flux j) (err j) Gmap

/-- The four source classes share the asserted norm bound. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyNormBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (C : ℝ) (bar hat : ℕ → d.X) (b der : ℕ → d.XStar) : Prop :=
  ∀ j, ‖bar j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
    ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
    ‖der j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
    ‖b j‖ ≤ max C (Real.rpow C (1 / p.val))

private theorem rn208j_norm_le_max_rpow {p : PParabolic.Exponent} (C x : ℝ)
    (hC : 0 ≤ C) (hpow : Real.rpow x p.val ≤ C) :
    x ≤ max C (Real.rpow C (1 / p.val)) := by
  by_contra hnot
  have hroot : Real.rpow C (1 / p.val) < x :=
    lt_of_le_of_lt (le_max_right C (Real.rpow C (1 / p.val))) (lt_of_not_ge hnot)
  have hstrict := Real.rpow_lt_rpow (Real.rpow_nonneg hC _) hroot p.pos
  rw [one_div, Real.rpow_inv_rpow hC p.pos.ne'] at hstrict
  exact (not_lt_of_ge hpow) hstrict

private theorem rn208j_energy_row_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (j : ℕ) (hrow : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    Real.rpow ‖bar j‖ p.val ≤ C ∧ Real.rpow ‖hat j‖ p.val ≤ C := by
  have henergy := hrow.2.2.2.2.2.2.2.1
  have hsup : 0 ≤ Finset.univ.sup'
      ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _⟩
      (fun k : Fin (j + 1) =>
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((u j) k.succ)‖ ^ 2) := by
    exact (sq_nonneg _).trans (Finset.le_sup'
      (fun k : Fin (j + 1) =>
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((u j) k.succ)‖ ^ 2)
      (Finset.mem_univ (⟨0, Nat.zero_lt_succ j⟩ : Fin (j + 1))) )
  have hsum : 0 ≤ ∑ k : Fin (j + 1),
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((u j) k.succ - (u j) k.castSucc)‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hA : 0 ≤ Finset.univ.sup'
      ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _⟩
      (fun k : Fin (j + 1) =>
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((u j) k.succ)‖ ^ 2) +
      ∑ k : Fin (j + 1),
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((u j) k.succ - (u j) k.castSucc)‖ ^ 2 :=
    add_nonneg hsup hsum
  have hbarPow : Real.rpow ‖bar j‖ p.val ≤ C := by
    have hhatNonneg : 0 ≤ Real.rpow ‖hat j‖ p.val := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith only [henergy, hA, hhatNonneg]
  have hhatPow : Real.rpow ‖hat j‖ p.val ≤ C := by
    have hbarNonneg : 0 ≤ Real.rpow ‖bar j‖ p.val := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith only [henergy, hA, hbarNonneg]
  exact ⟨hbarPow, hhatPow⟩

private theorem rn208j_dual_row_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (j : ℕ) (hrow : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    ‖b j‖ ≤ C ∧ ‖der j‖ ≤ C := by
  have hdual := hrow.2.2.2.2.2.2.2.2.1
  have hB : ‖b j‖ ≤ C := by
    calc
      ‖b j‖ ≤ ‖b j‖ + ‖der j‖ := le_add_of_nonneg_right (norm_nonneg (der j))
      _ ≤ (‖b j‖ + ‖der j‖) + ‖flux j‖ :=
        le_add_of_nonneg_right (norm_nonneg (flux j))
      _ ≤ C := hdual
  have hD : ‖der j‖ ≤ C := by
    have hsum : ‖b j‖ + ‖der j‖ ≤ C := by
      calc
        ‖b j‖ + ‖der j‖ ≤ (‖b j‖ + ‖der j‖) + ‖flux j‖ :=
          le_add_of_nonneg_right (norm_nonneg (flux j))
        _ ≤ C := hdual
    have hb0 : 0 ≤ ‖b j‖ := norm_nonneg (b j)
    have hbd : ‖der j‖ ≤ ‖b j‖ + ‖der j‖ := le_add_of_nonneg_left hb0
    exact hbd.trans hsum
  exact ⟨hB, hD⟩

/-- Extract the four uniform norm bounds from the same complete fixed rows. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_joint_family_norm_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ) (hC : 0 ≤ C)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hdata : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyBoundsInput d epsilon he C u bar hat b der flux err Pmap Gmap) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyNormBounds d C bar hat b der := by
  intro j
  have hrow := hdata.2 j
  have hpowers := Wiener.Resolutivity.Obstacle.rn208j_energy_row_bounds d epsilon he C u bar hat b der flux err Gmap j hrow
  have hduals := Wiener.Resolutivity.Obstacle.rn208j_dual_row_bounds d epsilon he C u bar hat b der flux err Gmap j hrow
  exact ⟨Wiener.Resolutivity.Obstacle.rn208j_norm_le_max_rpow C ‖bar j‖ hC hpowers.1,
    Wiener.Resolutivity.Obstacle.rn208j_norm_le_max_rpow C ‖hat j‖ hC hpowers.2,
    hduals.2.trans (le_max_left _ _), hduals.1.trans (le_max_left _ _)⟩

end Wiener.Resolutivity.Obstacle
end
