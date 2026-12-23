/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
public import PParabolic.Equation.Evolution.CommonTimeEquation
import PParabolic.Equation.Evolution.ResidualRepresentation
import PParabolic.Existence.Rothe.Limits.IntegralEquationOfWeakStrongLimits.LimitEquation
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem

@[expose] public section
noncomputable section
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

namespace PParabolic.Internal.TierA

/-- In dimension at least two, on a slab over a bounded open base, weak derivative and flux limits
and a strong reaction limit in the conjugate Bochner spaces give both the integrated equation
and the equation at common almost-everywhere times. -/
theorem integral_equation_of_weak_strong_limits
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
  have hAll := PParabolic.Internal.TierA.IntegralEquationOfWeakStrongLimits.integral_equation_at_selected_weak_strong_limit hn p ho hb hbt ds Js Rs d Xi r K hK dc Jc Rc
    heq hds hJs hRs hd hJ hR
  obtain ⟨_, _, _, _, _, residualRep, _, _, _, hResidualRepMem, _, hResidualPair⟩ :=
    PParabolic.Equation.Internal.Evolution.exists_reaction_residual_representation (hn := hn) (p := p) (ho := ho) (hb := hb) hbt d Xi r
  have hCommon := PParabolic.Equation.Internal.Evolution.ae_euler_equation_of_integral_equation hn p ho hb hbt d Xi r hAll residualRep
    hResidualRepMem hResidualPair
  refine ⟨?_, ?_⟩
  · exact hAll
  · filter_upwards [hCommon] with t ht
    rcases ht with ⟨_, hTests⟩
    intro v
    rcases hTests v with ⟨hFluxInt, hReactInt, _, hEquation⟩
    exact ⟨hFluxInt, hReactInt, hEquation⟩

end PParabolic.Internal.TierA
