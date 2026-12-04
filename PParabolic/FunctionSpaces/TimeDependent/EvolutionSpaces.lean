/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Abstract time-dependent evolution space predicates. -/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.Analysis.EnergyDiagonal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PParabolic.Analysis.PositivePartEnergy

/-! Evolution-space predicates and path estimates on finite time intervals. -/


@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Evolution

/-- The continuous normed dual of the actual source gradient-norm space. -/
abbrev _root_.PParabolic.FunctionSpaces.Evolution.DirichletDual {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) :=
  StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)

/-- A dual-valued function is the distributional derivative of the H path when
 every fixed source V test obeys the scalar compact-time-test identity. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ φ : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
    (∫ t, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

/-- Actual jointly measurable value and Euclidean-gradient representatives of
 the H path and V profile. They are additional output data, not solution premises. -/
def _root_.PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) : Prop :=
  AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
  AEStronglyMeasurable G (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
  ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) ∧
    (fun x => G (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)

/-- The exact source energy identity on every ordered pair of closed times.
 Its integrands use the supplied joint representatives solely on `(b,T)`. -/
def _root_.PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T : ℝ}
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) : Prop :=
  ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
    ‖u t‖ ^ 2 / 2 +
      (∫ τ, ∫ x, ‖G (x, τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
    ‖u s‖ ^ 2 / 2 +
      ∫ τ, ∫ x, g x τ (U (x, τ)) * U (x, τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t

end Wiener.Evolution
end

noncomputable section
section
open MeasureTheory
open scoped ENNReal
namespace PParabolic.FunctionSpaces.Evolution.HPath
/-- The negative part of the supplied
continuous H path is itself continuous, is given by the positive-part formula
at every closed time, and vanishes initially. -/
theorem exists_negPart_initial_eq_zero
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hbt : b < T)
    (U Z : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hU0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ U.interior t x)
    (hZ0 : Z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0) :
    ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        W t = Lp.posPart (-(U + Z) t)) ∧
      W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
  let W : PParabolic.FunctionSpaces.Evolution.HPath D b T :=
    ⟨fun t => Lp.posPart (-(U + Z) t),
      Lp.continuous_posPart.comp (continuous_neg.comp (U + Z).continuous)⟩
  have hUclosed : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ U t x := by
    apply PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hbt
      (fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => (0 : PParabolic.FunctionSpaces.ValueLp D)) U
      continuous_const U.continuous
    have hzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 :=
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    filter_upwards [hU0] with t ht
    filter_upwards [ht, hzero] with x hx hz0
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ U.interior t x
    rw [hz0]
    exact hx
  have hUini : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    have hzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 :=
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    filter_upwards [hUclosed (PParabolic.FunctionSpaces.Evolution.initialTime hbt), hzero]
      with x hx hz
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ _ at hx
    rw [hz] at hx
    exact hx
  have hsum : (U + Z) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) =
      U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := by
    simp [hZ0]
  have hWini : W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change Lp.posPart (-(U + Z) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0
    rw [hsum]
    apply Lp.ext
    have hzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 :=
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    filter_upwards [Lp.coeFn_posPart (-(U (PParabolic.FunctionSpaces.Evolution.initialTime hbt))),
      Lp.coeFn_neg (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)), hUini, hzero]
      with x hpos hneg hnonneg hz
    rw [hpos, hneg, hz]
    exact max_eq_right (neg_nonpos.mpr hnonneg)
  exact ⟨W, fun _ => rfl, hWini⟩

end PParabolic.FunctionSpaces.Evolution.HPath
end
end
