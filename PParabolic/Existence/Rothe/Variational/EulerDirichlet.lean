/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
import PParabolic.Existence.Rothe.Variational.StepProvider
namespace Wiener
end Wiener


/-! The carrier and arbitrary-test formulations of one Euler step.
The explicit equivalence preserves the actual value and Euclidean gradient classes.
No evolution theorem or compactness input is used. -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Wiener

/-- The Euler graph and the gradient-norm Dirichlet copy have the same AE classes. -/
def _root_.PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.FunctionSpaces.EnergySpace p D ≃ PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  (PParabolic.FunctionSpaces.Internal.energySpaceZeroTraceEquiv hn ho hb p hp).trans PParabolic.FunctionSpaces.DirichletSpace.classEquiv.symm

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

@[simp] theorem _root_.PParabolic.Existence.Internal.energySpaceDirichletEquiv_gradientLp (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp w).gradientLp = w.gradient := rfl

@[simp] theorem _root_.PParabolic.Existence.Internal.energySpaceDirichletEquiv_scalarLp (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp w).scalarLp =
      w.value_memLp.toLp (w.value : PParabolic.Space n → ℝ) := rfl

/-- The H projection retains the original L2 class exactly. -/
@[simp] theorem _root_.PParabolic.Existence.Internal.energySpaceDirichletEquiv_toValueLp (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp w)) hp) = w.value := by
  exact congrArg PParabolic.FunctionSpaces.EnergySpace.value
    (PParabolic.FunctionSpaces.EnergySpace.toEnergySpace_toZeroTraceClass hn ho hb p hp w)

@[simp] theorem _root_.PParabolic.Existence.norm_energySpaceDirichletEquiv (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    ‖PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp w‖ = ‖w.gradient‖ := rfl

@[simp] theorem _root_.PParabolic.Existence.Internal.energySpaceDirichletEquiv_symm_gradient
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp).symm u).gradient = u.gradientLp := rfl

@[simp] theorem _root_.PParabolic.Existence.Internal.energySpaceDirichletEquiv_symm_value
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp).symm u).value = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) := rfl

/-- The scalar Lp representative agrees almost everywhere with the Euler H value. -/
private theorem energySpaceDirichletEquiv_scalarLp_ae (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    ((PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp w).scalarLp : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w.value : PParabolic.Space n → ℝ) :=
  PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass_value_ae p ho w

/-- Nonlinear reaction pairings use the original scalar class, independently of
its L2 or scalar Lp representative. No pointwise representative is substituted. -/
private theorem DirichletSpace.reaction_integral_eq_scalarLp
    (f : PParabolic.Space n → ℝ → ℝ) (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x (u.scalarLp x) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  apply integral_congr_ae
  filter_upwards [u.toValueLp_ae hp, v.toValueLp_ae hp] with x hu hv
  rw [hu, hv]

/-- The literal Euler equation for every element of the source Dirichlet space. -/
def _root_.PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
    (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- Transport quantifies over the entire test carrier in both directions. -/
private theorem satisfiesDirichletEulerEquation_iff (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
    (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u ↔
      PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f
        ((PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp).symm u) := by
  let e := PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp
  constructor
  · intro hu v
    have ht := hu (e v)
    change h⁻¹ * inner ℝ ((e.symm u).value - q) (e.symm (e v)).value +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((e.symm u).gradient x))
        ((e.symm (e v)).gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x ((e.symm u).value x) * (e.symm (e v)).value x ∂PParabolic.FunctionSpaces.spatialMeasure D at ht
    simpa only [Equiv.symm_apply_apply] using ht
  · intro hu v
    exact hu (e.symm v)

/-- Forward transport of the original arbitrary-test Euler equation. -/
private theorem satisfiesDirichletEulerEquation_equiv_iff (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
    (f : PParabolic.Space n → ℝ → ℝ) (w : PParabolic.FunctionSpaces.EnergySpace p D) :
    PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f
        (PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp w) ↔
      PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f w := by
  rw [satisfiesDirichletEulerEquation_iff, Equiv.symm_apply_apply]

/-- A unique Euler step exists for L2 previous data, positive step size, and bounded reaction. -/
theorem _root_.PParabolic.Existence.Internal.exists_unique_dirichlet_euler_step
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (h : ℝ) (hh : 0 < h) (q : PParabolic.FunctionSpaces.ValueLp D)
    (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ) (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∃! u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u := by
  let e := PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv hn ho hb p hp
  obtain ⟨w, hw, huniq⟩ := PParabolic.Existence.Internal.exists_unique_euler_step n hn p hp D ho hb hDboundary h hh q M f hf
  refine ⟨e w, ?_, ?_⟩
  · exact (Wiener.satisfiesDirichletEulerEquation_equiv_iff hn ho hb p hp h q f w).mpr hw
  · intro u hu
    apply e.symm.injective
    have he := huniq (e.symm u)
      ((Wiener.satisfiesDirichletEulerEquation_iff hn ho hb p hp h q f u).mp hu)
    simpa only [Equiv.symm_apply_apply] using he

end Wiener
end
