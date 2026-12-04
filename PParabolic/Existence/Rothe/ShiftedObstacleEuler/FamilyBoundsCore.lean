/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyCanonical
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Norm bounds extracted from complete abstract family rows. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionGraphNormedAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionDualNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionGraphNormedAdd d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionGraphNormedAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionGraphNormedSpace d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXSpace d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXStarNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionDualNormed d)
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXStarMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXStarNormed d).toAddCommGroup.toAddCommMonoid

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionDualNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rn208jEvolutionXStarSpace d).toModule

/-- Complete abstract family data with common maps and sectionwise representatives. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyBoundsInput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : d.X →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)) : Prop :=
  PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap ∧
  ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
    (b j) (der j) (flux j) (err j) Gmap

/-- The four source family components share one asserted norm bound. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyNormBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (C : ℝ) (bar hat : ℕ → d.X) (b der : ℕ → d.XStar) : Prop :=
  ∀ j, ‖bar j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
    ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
    ‖der j‖ ≤ max C (Real.rpow C (1 / p.val)) ∧
    ‖b j‖ ≤ max C (Real.rpow C (1 / p.val))

/-- Convert a power bound into the common root bound used for all four paths. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208j_norm_le_max_rpow {p : PParabolic.Exponent} (C x : ℝ)
    (hC : 0 ≤ C) (hpow : Real.rpow x p.val ≤ C) :
    x ≤ max C (Real.rpow C (1 / p.val)) := by
  by_contra hnot
  have hroot : Real.rpow C (1 / p.val) < x :=
    lt_of_le_of_lt (le_max_right C (Real.rpow C (1 / p.val))) (lt_of_not_ge hnot)
  have hstrict := Real.rpow_lt_rpow (Real.rpow_nonneg hC _) hroot p.pos
  rw [one_div, Real.rpow_inv_rpow hC p.pos.ne'] at hstrict
  exact (not_lt_of_ge hpow) hstrict

/-- The energy part of a complete row bounds the two primal path norms. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208j_energy_row_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (j : ℕ) (hrow : PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    Real.rpow ‖bar j‖ p.val ≤ C ∧ Real.rpow ‖hat j‖ p.val ≤ C := by
  have henergy := hrow.2.2.2.2.2.2.2.1
  have hsup : 0 ≤ Finset.univ.sup'
      ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _⟩
      (fun k : Fin (j + 1) => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u j) k.succ)‖ ^ 2) := by
    exact (sq_nonneg _).trans (Finset.le_sup'
      (fun k : Fin (j + 1) => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u j) k.succ)‖ ^ 2)
      (Finset.mem_univ (⟨0, Nat.zero_lt_succ j⟩ : Fin (j + 1))))
  have hsum : 0 ≤ ∑ k : Fin (j + 1),
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u j) k.succ - (u j) k.castSucc)‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hA : 0 ≤ Finset.univ.sup'
      ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _⟩
      (fun k : Fin (j + 1) => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u j) k.succ)‖ ^ 2) +
      ∑ k : Fin (j + 1),
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u j) k.succ - (u j) k.castSucc)‖ ^ 2 :=
    add_nonneg hsup hsum
  have hbarPow : Real.rpow ‖bar j‖ p.val ≤ C := by
    have hhatNonneg : 0 ≤ Real.rpow ‖hat j‖ p.val :=
      Real.rpow_nonneg (norm_nonneg _) _
    nlinarith only [henergy, hA, hhatNonneg]
  have hhatPow : Real.rpow ‖hat j‖ p.val ≤ C := by
    have hbarNonneg : 0 ≤ Real.rpow ‖bar j‖ p.val :=
      Real.rpow_nonneg (norm_nonneg _) _
    nlinarith only [henergy, hA, hbarNonneg]
  exact ⟨hbarPow, hhatPow⟩

/-- The dual part of a complete row bounds the two dual path norms. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rn208j_dual_row_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (j : ℕ) (hrow : PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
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

/-- Extract all four uniform norm bounds from the same complete family rows. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6_joint_family_norm_bounds {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (hC : 0 ≤ C) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : d.X →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hdata : PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyBoundsInput d epsilon he C u bar hat b der flux err
      Pmap Gmap) :
    PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyNormBounds d C bar hat b der := by
  intro j
  have hrow := hdata.2 j
  have hpowers :=
    PParabolic.Existence.Internal.Existence.Rothe.rn208j_energy_row_bounds d epsilon he C u bar hat b der flux err Gmap j hrow
  have hduals :=
    PParabolic.Existence.Internal.Existence.Rothe.rn208j_dual_row_bounds d epsilon he C u bar hat b der flux err Gmap j hrow
  exact ⟨PParabolic.Existence.Internal.Existence.Rothe.rn208j_norm_le_max_rpow C ‖bar j‖ hC hpowers.1,
    PParabolic.Existence.Internal.Existence.Rothe.rn208j_norm_le_max_rpow C ‖hat j‖ hC hpowers.2,
    hduals.2.trans (le_max_left _ _), hduals.1.trans (le_max_left _ _)⟩

end Wiener.Existence.Rothe
end
