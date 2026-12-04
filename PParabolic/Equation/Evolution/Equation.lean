/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Predicates for time-dependent reactions and energy solutions. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.Equation.Operator.Euler.Equation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsBoundedNonincreasingReaction
end Wiener.Evolution.IsBoundedNonincreasingReaction
namespace Wiener.Evolution.IsCaratheodoryReaction
end Wiener.Evolution.IsCaratheodoryReaction


/-! These predicates state the source equations and representative conditions.
They contain no compactness, energy estimate or existence assertion. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Evolution


/-- Completed-measurable space-time sections and almost-everywhere scalar continuity. -/
def _root_.PParabolic.Equation.Internal.Evolution.IsCaratheodoryReaction {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) : Prop :=
  (∀ s : ℝ, NullMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g y.1 y.2 s)
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
  ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, Continuous (g y.1 y.2)

/-- The all-scalar bound and antimonotonicity on one common full-measure space-time set. -/
def _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction {n : ℕ} (D : Set (PParabolic.Space n)) (b T M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) : Prop :=
  PParabolic.Equation.Internal.Evolution.IsCaratheodoryReaction D b T g ∧
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      (∀ s : ℝ, |g y.1 y.2 s| ≤ M) ∧ Antitone (g y.1 y.2)

theorem _root_.PParabolic.Equation.Internal.Evolution.IsCaratheodoryReaction.aestronglyMeasurable_section
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ} (hg : PParabolic.Equation.Internal.Evolution.IsCaratheodoryReaction D b T g) (s : ℝ) :
    AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g y.1 y.2 s)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
  (hg.1 s).aemeasurable.aestronglyMeasurable

theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      Continuous (g y.1 y.2) ∧ (∀ s : ℝ, |g y.1 y.2 s| ≤ M) ∧ Antitone (g y.1 y.2) := by
  filter_upwards [hg.1.2, hg.2] with y hc hb
  exact ⟨hc, hb⟩

/-- Scalar antimonotonicity is exactly the displayed two-point reaction condition. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.antitone_iff_product_nonpos (f : ℝ → ℝ) :
    Antitone f ↔ ∀ z y : ℝ, (f z - f y) * (z - y) ≤ 0 := by
  constructor
  · intro hf z y
    rcases le_total z y with hzy | hyz
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hzy)) (sub_nonpos.mpr hzy)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hyz)) (sub_nonneg.mpr hyz)
  · intro hf x y hxy
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · apply le_of_not_gt
      intro hgt
      exact (not_lt_of_ge (hf y x)) (mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hlt))
    · exact le_rfl

/-- The original bound and displayed sign hold for every pair of scalars on
 the same full-measure set as scalar continuity. -/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_product_conditions
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      Continuous (g y.1 y.2) ∧ (∀ s : ℝ, |g y.1 y.2 s| ≤ M) ∧
      ∀ z w : ℝ, (g y.1 y.2 z - g y.1 y.2 w) * (z - w) ≤ 0 := by
  filter_upwards [(PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hg := hg))] with y hy
  exact ⟨hy.1, hy.2.1, (PParabolic.Equation.Internal.Evolution.antitone_iff_product_nonpos _).1 hy.2.2⟩


/-- Exactly the source Bochner memberships, shared H value, time derivative and
 the equation for almost every time and every V test on that same time set. -/
def _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) : Prop :=
  MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
  MemLp d (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior u t) ∧
  PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d ∧
  ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    d t v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, g x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- The source solution class used for uniqueness; no energy identity or choice
 of joint space-time representatives narrows this class. -/
def _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ} (hbt : b < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp D) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) : Prop :=
  u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u0 ∧
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d



end Wiener.Evolution
end
