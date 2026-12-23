/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.WeightedShiftedPowerAbsorption
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement

/-! The arbitrary-path specialization of the weighted shifted-power flux estimate. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

/-- For p > 2 in dimension at least one on a slab over a bounded open base, the nonnegative bounded
p-Laplace energy data with measurable values and gradients and the stated cutoff give the
specialized shifted-power flux bound, including the lower endpoint term. -/
theorem exists_flux_power_bound_of_parameter_choice
    (p : Exponent) (hp2 : 2 < p.val) :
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
  let β : ℝ := (p.val - 2) / (2 * (p.val - 1))
  let γ : ℝ := 1 / (2 * (p.val - 1))
  have hp1 : 1 < p.val := by linarith
  have hden : 0 < 2 * (p.val - 1) := by positivity
  have hβ : 0 < β := by
    dsimp [β]
    exact div_pos (by linarith) hden
  have hβ1 : β < 1 := by
    dsimp [β]
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hγ : 0 < γ := by
    dsimp [γ]
    exact one_div_pos.mpr hden
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]
    apply (div_le_iff₀ hden).2
    nlinarith
  obtain ⟨C, hC, hweighted⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial.exists_weighted_power_bound_of_balance
      p hp2 β hβ hβ1
  refine ⟨C, hC, ?_⟩
  intro n hn D ho hb δ τ hδ hδτ U u d hu hd huU hderiv v G hv hG hvu hGu
    heq M hM hr η hη hcη hsη hη01 ε hε
  have hbound := hweighted γ hγ hn ho hb δ τ hδ hδτ U u d hu hd huU hderiv
    v G hv hG hvu hGu heq M hM hr η hη hcη hsη hη01 ε hε
  rcases hbound with ⟨hL, hX, hY, hR, hineq⟩
  refine ⟨hL, hX, hY, hR, ?_⟩
  have hvnonnegSections : ∀ᵐ t ∂timeMeasure δ τ,
      ∀ᵐ x ∂spatialMeasure D, 0 ≤ v (x,t) := by
    filter_upwards [hr, hvu] with t hrt hvt
    filter_upwards [hrt, hvt] with x hx hxv
    rw [hxv]
    exact hx.1
  have hvnonneg : ∀ᵐ z ∂spaceTimeMeasure D δ τ, 0 ≤ v z := by
    exact PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
      (spatialMeasure D) (timeMeasure δ τ) (fun _ => 0) v
      aestronglyMeasurable_const hv hvnonnegSections
  let IY : ℝ := ∫ z,
    z.2.val ^ (γ - 1) * (v z + ε) ^ (1 + β) * (η z.1) ^ p.val
      ∂spaceTimeMeasure D δ τ
  have hIYnonneg : 0 ≤ IY := by
    dsimp [IY]
    apply integral_nonneg_of_ae
    filter_upwards [hvnonneg] with z hz
    have htime : 0 < z.2.val := lt_trans hδ z.2.property.1
    exact mul_nonneg
      (mul_nonneg
        (Real.rpow_nonneg (le_of_lt htime) _)
        (Real.rpow_nonneg (add_nonneg hz hε.le) _))
      (Real.rpow_nonneg (hη01 z.1).1 _)
  have hγIY : γ * IY ≤ IY := by
    calc
      γ * IY ≤ 1 * IY := mul_le_mul_of_nonneg_right hγ1 hIYnonneg
      _ = IY := one_mul IY
  have hcoef : C * γ * IY ≤ C * IY := by
    calc
      C * γ * IY = C * (γ * IY) := by ring
      _ ≤ C * IY := mul_le_mul_of_nonneg_left hγIY hC.le
  change
    (∫ z, z.2.val ^ γ * (v z + ε) ^ (β - 1) * ‖G z‖ ^ p.val *
      (η z.1) ^ p.val ∂spaceTimeMeasure D δ τ) ≤
      C * (∫ z, z.2.val ^ γ * (v z + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η z.1‖ ^ p.val ∂spaceTimeMeasure D δ τ) +
      C * IY + C * δ ^ γ *
        (∫ x, (U (initialTime hδτ) x + ε) ^ (1 + β) *
          (η x) ^ p.val ∂spatialMeasure D)
  dsimp only [IY] at hcoef
  linarith [hineq, hcoef]

end PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial

end
