/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PParabolic.Analysis.Superposition.MemLpAndTendstoELpNormSuperposition
public import PParabolic.Equation.API.FrozenPartitionAverage
public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Equation.Evolution.CellReaction
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.Equation.Operator.Reaction.ScalarPrimitive
public import PParabolic.Equation.Reaction.ExistsCommonSpatialSetCellAverages
public import PParabolic.Equation.Reaction.ExistsMeasurableReactionRepair
public import PParabolic.Equation.Reaction.PartitionAverageReactionConvergence
public import PParabolic.Equation.Reaction.PositivePartitionAverageReactionConvergence
public import PParabolic.Existence.Rothe.Initialization.ExistsInitialEulerApproximationPos
public import PParabolic.Existence.Rothe.IntegralEulerEquationAllTests
public import PParabolic.Existence.Rothe.Limits.ExistsWeakDerivativeOfBoundedLimits
public import PParabolic.Existence.Rothe.Limits.ExistsWeakDerivativeOfEulerLimits
public import PParabolic.Existence.Rothe.Limits.InitialTraceAndBoundaryIdentityOfEulerLimits
public import PParabolic.Existence.Rothe.Limits.IntegralEquationOfWeakStrongLimits
public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.FunctionSpaces.TimeDependent.Averaging.ELpNormUniformTimeAverageProfileSubLe
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity

/-! Comparator solution declarations for RotheReaction. -/

@[expose] public section

namespace PParabolic.Comparator.RotheReaction
end PParabolic.Comparator.RotheReaction

namespace PParabolic.Equation.Reaction

section solution_001

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic.Equation.Reaction

theorem _root_.PParabolic.Comparator.RotheReaction.exists_measurable_reaction_repair
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => g x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (g x) ∧ Antitone (g x) ∧ ∀ r, |g x r| ≤ M) :
    ∃ (E : Set X) (gtilde : X → ℝ → ℝ),
      MeasurableSet E ∧ μ Eᶜ = 0 ∧
      (∀ x ∈ E, ∀ r, gtilde x r = g x r ∧ |gtilde x r| ≤ M) ∧
      (∀ x, Continuous (gtilde x) ∧ Antitone (gtilde x) ∧
        ∀ r, |gtilde x r| ≤ max M 0) ∧
      (∀ x ∉ E, ∀ r, gtilde x r = 0) ∧
      Measurable (fun xr : X × ℝ => gtilde xr.1 xr.2) ∧
      (∀ r, Measurable (fun x => gtilde x r)) ∧
      Measurable (fun xs : X × ℝ => ∫ r in (0 : ℝ)..xs.2, gtilde xs.1 r) ∧
      (∀ x ∈ E, ∀ s, (∫ r in (0 : ℝ)..s, gtilde x r) =
        ∫ r in (0 : ℝ)..s, g x r) ∧
      (∀ w : X → ℝ,
        (fun x => gtilde x (w x)) =ᵐ[μ] (fun x => g x (w x)) ∧
        (fun x => ∫ r in (0 : ℝ)..w x, gtilde x r) =ᵐ[μ]
          (fun x => ∫ r in (0 : ℝ)..w x, g x r)) ∧
      (∀ x s r, |(∫ a in (0 : ℝ)..s, gtilde x a) -
          (∫ a in (0 : ℝ)..r, gtilde x a)| ≤ max M 0 * |s-r|) ∧
      (∀ x s, |∫ a in (0 : ℝ)..s, gtilde x a| ≤ max M 0 * |s|) ∧
      (∀ x, ConcaveOn ℝ univ (fun s => ∫ r in (0 : ℝ)..s, gtilde x r)) := by
  first | exact PParabolic.Equation.Reaction.exists_measurable_reaction_repair | (apply PParabolic.Equation.Reaction.exists_measurable_reaction_repair; all_goals assumption)

end solution_001

end PParabolic.Equation.Reaction

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Equation.Reaction

section solution_002

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic.Equation.Reaction

open PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.RotheReaction.exists_common_spatial_set_cell_averages
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T)
    (g gtilde : X × Time b T → ℝ → ℝ) (M : ℝ) (E : Set (X × Time b T))
    (hE : MeasurableSet E) (hnull : (μ.prod (timeMeasure b T)) Eᶜ = 0)
    (heq : ∀ y ∈ E, ∀ r, gtilde y r = g y r ∧ |g y r| ≤ M)
    (hjoint : Measurable (fun yr : (X × Time b T) × ℝ => gtilde yr.1 yr.2))
    (hscalar : ∀ y, Continuous (gtilde y) ∧ Antitone (gtilde y) ∧
      ∀ r, |gtilde y r| ≤ max M 0) :
    ∃ D0 : Set X, MeasurableSet D0 ∧ μ D0ᶜ = 0 ∧
      (∀ x ∈ D0,
        timeMeasure b T {t | (x,t) ∉ E} = 0 ∧
        (∀ᵐ t ∂timeMeasure b T, ∀ r, gtilde (x,t) r = g (x,t) r)) ∧
      ∀ s t : ClosedTime b T, s.val < t.val →
        let avg := fun x r => (∫ τ, gtilde (x,τ) r ∂timeSliceMeasure s t) /
          (t.val-s.val)
        Measurable (fun xr : X × ℝ => avg xr.1 xr.2) ∧
        (∀ x, Continuous (avg x) ∧ Antitone (avg x) ∧
          ∀ r, |avg x r| ≤ max M 0) ∧
        (∀ x ∈ D0, ∀ r, |avg x r| ≤ M) ∧
        (∀ x q, (∫ r in (0 : ℝ)..q, avg x r) =
          (∫ τ, (∫ r in (0 : ℝ)..q, gtilde (x,τ) r) ∂timeSliceMeasure s t) /
            (t.val-s.val)) ∧
        (∀ x ∈ D0, ∀ q, (∫ r in (0 : ℝ)..q, avg x r) =
          (∫ τ, (∫ r in (0 : ℝ)..q, g (x,τ) r) ∂timeSliceMeasure s t) /
            (t.val-s.val)) := by
  first | exact PParabolic.Equation.Reaction.exists_common_spatial_set_cell_averages | (apply PParabolic.Equation.Reaction.exists_common_spatial_set_cell_averages; all_goals assumption)

end solution_002

end PParabolic.Equation.Reaction

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Existence.Rothe

section solution_003

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

open PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb

local notation "Vstar" => StrongDual ℝ V

local notation "H" => ValueLp D

open PParabolic.Existence.Rothe

theorem _root_.PParabolic.Comparator.RotheReaction.exists_weak_derivative_of_euler_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → V)
    (z : Lp V p.q (timeMeasure b T))
    (hmesh : Tendsto (fun j => uniformStep b T (K j)) atTop (𝓝 0)) :
    let i := toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
    let Ubar := fun j => uniformStepProfile hbt (hK j) (fun k => i (a j k.succ))
    let Vbar := fun j => uniformStepProfile hbt (hK j) (fun k => a j k.succ)
    let Vhat := fun j t => affineProfile hbt (hK j) (a j) (Time.toClosed t)
    let Uhat := fun j => affinePath hbt (hK j) (fun k => i (a j k))
    let dLp := fun j => affineDualDerivativeTimeLp hp hbt (hK j) (fun k => i (a j k))
    (∃ B : ℝ, ∀ j,
      eLpNorm (Vbar j) p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Vhat j) p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Ubar j) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (HPath.interior (Uhat j)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      ‖dLp j‖ ≤ B) →
    Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp (HPath.interior (Uhat j) t - Ubar j t))
        p.dual.q (timeMeasure b T)) atTop (𝓝 0) →
    (∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b T)),
      Tendsto (fun j => L ((memLp_uniformStepProfile hbt (hK j)
        (fun k => a j k.succ) p.q).toLp (Vbar j))) atTop (𝓝 (L z))) →
    Tendsto (fun j => eLpNorm (fun t => Ubar j t - i (z t)) p.q
      (timeMeasure b T)) atTop (𝓝 0) →
    ∃ (σ : ℕ → ℕ) (d : Lp Vstar p.dual.q (timeMeasure b T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
        Tendsto (fun j => L (dLp (σ j))) atTop (𝓝 (L d))) ∧
      ‖d‖ ≤ liminf (fun j => ‖dLp j‖) atTop ∧
      MemLp (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp (i (z t)))
        p.dual.q (timeMeasure b T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : Time b T, deriv φ t.val •
          hToDual (hn := hn) (ho := ho) (hb := hb) hp (i (z t)) ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T)) := by
  first | exact PParabolic.Existence.Rothe.exists_weak_derivative_of_euler_limits | (apply PParabolic.Existence.Rothe.exists_weak_derivative_of_euler_limits; all_goals assumption)

end solution_003

end PParabolic.Existence.Rothe

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Existence.Rothe

section solution_004

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

open PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb

local notation "Vstar" => StrongDual ℝ V

local notation "H" => ValueLp D

open PParabolic.Existence.Rothe

theorem _root_.PParabolic.Comparator.RotheReaction.exists_weak_derivative_of_bounded_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T)
    (Vbar Vhat : ℕ → Lp V p.q (timeMeasure b T))
    (Uhat : ℕ → HPath D b T)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (z : Lp V p.q (timeMeasure b T))
    (hvalues : ∀ j, ∀ᵐ t ∂timeMeasure b T,
      toValueLp hp (Vhat j t) = (Uhat j).interior t)
    (hfinite : ∀ j, HasDistributionalTimeDerivative hn p ho hb hp (Uhat j)
      (fun t => ds j t))
    (hbound : ∃ B : ℝ, ∀ j,
      ‖Vbar j‖ ≤ B ∧ ‖Vhat j‖ ≤ B ∧
      eLpNorm (fun t => toValueLp hp (Vbar j t)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Uhat j).interior ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧ ‖ds j‖ ≤ B)
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t - toValueLp hp (Vbar j t)))
          p.dual.q (timeMeasure b T)) atTop (𝓝 0))
    (hweak : ∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b T)),
      Tendsto (fun j => L (Vbar j)) atTop (𝓝 (L z)))
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      toValueLp hp (Vbar j t) - toValueLp hp (z t)) p.q (timeMeasure b T))
        atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (d : Lp Vstar p.dual.q (timeMeasure b T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
        Tendsto (fun j => L (ds (σ j))) atTop (𝓝 (L d))) ∧
      ‖d‖ ≤ liminf (fun j => ‖ds j‖) atTop ∧
      MemLp (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t)))
        p.dual.q (timeMeasure b T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : Time b T, deriv φ t.val •
          hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t))
            ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T)) := by
  first | exact PParabolic.Existence.Rothe.exists_weak_derivative_of_bounded_limits | (apply PParabolic.Existence.Rothe.exists_weak_derivative_of_bounded_limits; all_goals assumption)

end solution_004

end PParabolic.Existence.Rothe

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Existence.Rothe

section solution_005

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

open PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb

local notation "Vstar" => StrongDual ℝ V

local notation "H" => ValueLp D

open PParabolic.Existence.Rothe

theorem _root_.PParabolic.Comparator.RotheReaction.integral_euler_equation_all_tests
    {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (d : Fin N → Vstar)
    (J : Fin N → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (R : Fin N → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ k v, d k v + (∫ x, inner ℝ (J k x) (v.gradientLp x) ∂spatialMeasure D) =
      ∫ x, R k x * v.scalarLp x ∂spatialMeasure D) :
    ∀ v : Lp V p.q (timeMeasure b T),
      let ds := uniformStepProfile hbt hN d
      let Js := uniformStepProfile hbt hN J
      let Rs := uniformStepProfile hbt hN R
      Integrable (fun t => ds t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, Rs t x * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, ds t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, Rs t x * (v t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T := by
  first | exact PParabolic.Existence.Rothe.integral_euler_equation_all_tests | (apply PParabolic.Existence.Rothe.integral_euler_equation_all_tests; all_goals assumption)

end solution_005

end PParabolic.Existence.Rothe

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.FunctionSpaces.Evolution

section solution_006

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

open PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb

local notation "Vstar" => StrongDual ℝ V

local notation "H" => ValueLp D

open PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.RotheReaction.eLpNorm_uniformTimeAverageProfile_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : Exponent) {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (v vprime : Time b T → E)
    (hv : MemLp v r.q (timeMeasure b T))
    (hvprime : MemLp vprime r.q (timeMeasure b T))
    (hder : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : Time b T, deriv φ t.val • v t ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • vprime t ∂timeMeasure b T)) :
    eLpNorm (fun t => uniformTimeAverageProfile hbt hN v t - v t) r.q
      (timeMeasure b T) ≤ ENNReal.ofReal (uniformStep b T N) *
        eLpNorm vprime r.q (timeMeasure b T) := by
  first | exact PParabolic.FunctionSpaces.Evolution.eLpNorm_uniformTimeAverageProfile_sub_le | (apply PParabolic.FunctionSpaces.Evolution.eLpNorm_uniformTimeAverageProfile_sub_le; all_goals assumption)

end solution_006

end PParabolic.FunctionSpaces.Evolution

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Existence.Rothe

section solution_007

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

open PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb

local notation "Vstar" => StrongDual ℝ V

local notation "H" => ValueLp D

open PParabolic.Existence.Rothe

theorem _root_.PParabolic.Comparator.RotheReaction.integral_equation_of_weak_strong_limits
    {b T : ℝ} (hbt : b < T)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (Js : ℕ → Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (Rs : ℕ → Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (Xi : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (dc : (j : ℕ) → Fin (K j) → Vstar)
    (Jc : (j : ℕ) → Fin (K j) → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (Rc : (j : ℕ) → Fin (K j) → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ j k v, dc j k v +
      (∫ x, inner ℝ (Jc j k x) (v.gradientLp x) ∂spatialMeasure D) =
        ∫ x, Rc j k x * v.scalarLp x ∂spatialMeasure D)
    (hds : ∀ j, (fun t => ds j t) =ᵐ[timeMeasure b T]
      uniformStepProfile hbt (hK j) (dc j))
    (hJs : ∀ j, (fun y => Js j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Jc j) y.2 y.1))
    (hRs : ∀ j, (fun y => Rs j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Rc j) y.2 y.1))
    (hd : ∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
      Tendsto (fun j => L (ds j)) atTop (𝓝 (L d)))
    (hJ : ∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
      Tendsto (fun j => L (Js j)) atTop (𝓝 (L Xi)))
    (hR : Tendsto Rs atTop (𝓝 r)) :
    (∀ v : Lp V p.q (timeMeasure b T),
      Integrable (fun t => d t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Xi (x,t)) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, r (x,t) * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, d t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Xi (x,t)) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, r (x,t) * (v t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T) ∧
    (∀ᵐ t ∂timeMeasure b T, ∀ v : V,
      Integrable (fun x => inner ℝ (Xi (x,t)) (v.gradientLp x)) (spatialMeasure D) ∧
      Integrable (fun x => r (x,t) * v.scalarLp x) (spatialMeasure D) ∧
      d t v + (∫ x, inner ℝ (Xi (x,t)) (v.gradientLp x) ∂spatialMeasure D) =
        ∫ x, r (x,t) * v.scalarLp x ∂spatialMeasure D) := by
  first | exact PParabolic.Existence.Rothe.integral_equation_of_weak_strong_limits | (apply PParabolic.Existence.Rothe.integral_equation_of_weak_strong_limits; all_goals assumption)

end solution_007

end PParabolic.Existence.Rothe

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Existence.Rothe

section solution_008

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

open PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb

local notation "Vstar" => StrongDual ℝ V

local notation "H" => ValueLp D

open PParabolic.Existence.Rothe

theorem _root_.PParabolic.Comparator.RotheReaction.initial_trace_and_boundary_identity_of_euler_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → H)
    (u : HPath D b T) (q0 : H)
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (hinitial : Tendsto (fun j => a j 0) atTop (𝓝 q0))
    (hstep : Tendsto (fun j => eLpNorm (fun t =>
      uniformStepProfile hbt (hK j) (fun k => a j k.succ) t - u.interior t)
        p.q (timeMeasure b T)) atTop (𝓝 0))
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      HPath.interior (affinePath hbt (hK j) (a j)) t -
        uniformStepProfile hbt (hK j) (fun k => a j k.succ) t)
          2 (timeMeasure b T)) atTop (𝓝 0))
    (hdual : ∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
      Tendsto (fun j => L (affineDualDerivativeTimeLp hp hbt (hK j) (a j)))
        atTop (𝓝 (L d)))
    (hweak : HasDistributionalTimeDerivative hn p ho hb hp u (fun t => d t)) :
    u (initialTime hbt) = q0 ∧
    ∀ (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc b T) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (T-ε) T, η t = 0) →
      -(∫ t : Time b T, inner ℝ (u.interior t) (toValueLp hp v) *
        derivWithin η (Icc b T) t.val ∂timeMeasure b T) =
      inner ℝ q0 (toValueLp hp v) * η b +
        ∫ t : Time b T, d t v * η t.val ∂timeMeasure b T := by
  exact PParabolic.Existence.Rothe.initial_trace_and_boundary_identity_of_euler_limits (n := n) (D := D) hn p ho hb hp hbt K hK a u q0 d hinitial hstep hgap hdual hweak

end solution_008

end PParabolic.Existence.Rothe

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.FunctionSpaces.DirichletSpace

section solution_009

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace

open PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb

local notation "Vstar" => StrongDual ℝ V

local notation "H" => ValueLp D

open PParabolic.FunctionSpaces.DirichletSpace

theorem _root_.PParabolic.Comparator.RotheReaction.exists_initial_euler_approximation_pos
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (q0 : H) :
    ∃ w : ℝ → V,
      Tendsto (fun h => toValueLp hp (w h)) (𝓝[>] (0 : ℝ)) (𝓝 q0) ∧
      Tendsto (fun h => h * ‖w h‖ ^ p.val) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ h : ℝ, 0 < h → ‖toValueLp hp (w h)‖ ≤ ‖q0‖ + 1 := by
  first | exact PParabolic.FunctionSpaces.DirichletSpace.exists_initial_euler_approximation_pos | (apply PParabolic.FunctionSpaces.DirichletSpace.exists_initial_euler_approximation_pos; all_goals assumption)

end solution_009

end PParabolic.FunctionSpaces.DirichletSpace

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Analysis

section solution_010

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic.Analysis

theorem _root_.PParabolic.Comparator.RotheReaction.memLp_and_tendsto_eLpNorm_superposition
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x))
    (hb : ∀ᵐ x ∂μ, ∀ r, |f x r| ≤ M)
    (zs : ℕ → X → ℝ) (z : X → ℝ)
    (hzs : ∀ j, AEStronglyMeasurable (zs j) μ)
    (hzm : AEStronglyMeasurable z μ)
    (hz : TendstoInMeasure μ zs atTop z) {q : ℝ} (hq : 1 ≤ q) :
    (∀ j, MemLp (fun x => f x (zs j x)) (ENNReal.ofReal q) μ) ∧
    MemLp (fun x => f x (z x)) (ENNReal.ofReal q) μ ∧
    Tendsto (fun j => eLpNorm (fun x => f x (zs j x) - f x (z x))
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  first | exact PParabolic.Analysis.memLp_and_tendsto_eLpNorm_superposition | (apply PParabolic.Analysis.memLp_and_tendsto_eLpNorm_superposition; all_goals assumption)

end solution_010

end PParabolic.Analysis

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Equation.Reaction

section solution_011

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic.Equation.Reaction

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.RotheReaction.tendsto_eLpNorm_frozenPartitionAverage_sub
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) (P : ℕ → TimeIntervalPartition b T)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (hzero : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j (k : Fin (P j).count),
      (P j).point k.succ - (P j).point k.castSucc ≤ h j)
    (f : Y → Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun y : Y × Time b T => f y.1 y.2 r)
      (μ.prod (timeMeasure b T)))
    (hg : ∀ᵐ y ∂μ.prod (timeMeasure b T),
      Continuous (f y.1 y.2) ∧ ∀ r, |f y.1 y.2 r| ≤ M)
    (zs : ℕ → Y × Time b T → ℝ) (z : Y × Time b T → ℝ)
    (hzs : ∀ j, AEStronglyMeasurable (zs j) (μ.prod (timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (timeMeasure b T)) zs atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    (∀ j, MemLp (frozenPartitionAverage (P j) f (zs j)) (ENNReal.ofReal q)
      (μ.prod (timeMeasure b T))) ∧
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q) (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      frozenPartitionAverage (P j) f (zs j) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) atTop (𝓝 0) := by
  first | exact PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub | (apply PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub; all_goals assumption)

end solution_011

end PParabolic.Equation.Reaction

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction

namespace PParabolic.Equation.Reaction

section solution_012

open MeasureTheory Set Filter

open scoped ENNReal Topology BigOperators

open PParabolic.Equation.Reaction

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.RotheReaction.tendsto_eLpNorm_frozenPartitionAverage_sub_pos
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) (P : ℝ → TimeIntervalPartition b T)
    (hmesh : ∀ h : ℝ, 0 < h → ∀ k : Fin (P h).count,
      (P h).point k.succ - (P h).point k.castSucc ≤ h)
    (f : Y → Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun y : Y × Time b T => f y.1 y.2 r)
      (μ.prod (timeMeasure b T)))
    (hg : ∀ᵐ y ∂μ.prod (timeMeasure b T),
      Continuous (f y.1 y.2) ∧ ∀ r, |f y.1 y.2 r| ≤ M)
    (zs : ℝ → Y × Time b T → ℝ) (z : Y × Time b T → ℝ)
    (hzs : ∀ h : ℝ, 0 < h → AEStronglyMeasurable (zs h) (μ.prod (timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (timeMeasure b T)) zs (𝓝[>] (0 : ℝ)) z)
    {q : ℝ} (hq : 1 ≤ q) :
    (∀ h : ℝ, 0 < h → MemLp (frozenPartitionAverage (P h) f (zs h))
      (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) ∧
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q) (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun h => eLpNorm (fun y =>
      frozenPartitionAverage (P h) f (zs h) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  first | exact PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub_pos | (apply PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub_pos; all_goals assumption)

end solution_012

end PParabolic.Equation.Reaction

namespace PParabolic.Comparator.RotheReaction

end PParabolic.Comparator.RotheReaction
