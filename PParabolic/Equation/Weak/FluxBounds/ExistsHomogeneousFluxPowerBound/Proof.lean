/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimePowerEnergy
public import PParabolic.Regularity.Degenerate.ReplacementFlux.PowerBalance
public import PParabolic.Regularity.Power.Young
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.WeightedShiftedPowerSpecialization

/-! Proof of theorem `PParabolic.exists_homogeneous_flux_power_bound`. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic
open FunctionSpaces FunctionSpaces.Evolution

namespace Internal.TierA

/-- For p > 2 in dimension at least one, the homogeneous p-Laplace flux estimate on a slab over a
bounded open base follows from the weighted shifted-power bound. -/
theorem exists_homogeneous_flux_power_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε),
    let β := (p.val - 2) / (2 * (p.val - 1))
    let γ := 1 / (2 * (p.val - 1))
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    (∫ xt, L xt ∂spaceTimeMeasure D δ τ) ≤
      C * (∫ xt, R xt ∂spaceTimeMeasure D δ τ) +
      C * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) +
      C * δ ^ γ * P (initialTime hδτ) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial.exists_flux_power_bound_of_parameter_choice p hp2

end Internal.TierA
end PParabolic
