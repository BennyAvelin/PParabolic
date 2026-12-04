/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.Absorption
public import PParabolic.Regularity.Degenerate.ReplacementFlux.EnergyIntegrability
public section
noncomputable section
open MeasureTheory
namespace Wiener.Necessity

/-- Integrating the literal regularized power-test gradient preserves the
uniform Young constant. Principal integrability is derived from raw energy. -/
private theorem exists_integrated_shifted_power_absorption_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
      (n : ℕ) (v chi a : α → ℝ) (g d : α → PParabolic.HilbertVec n)
      (beta eps K : ℝ),
      0 < beta → beta ≤ 1 → 0 < eps →
      AEStronglyMeasurable v μ → MemLp g p.q μ →
      (∀ᵐ y ∂μ, 0 ≤ v y) → AEStronglyMeasurable chi μ →
      (∀ᵐ y ∂μ, 0 ≤ chi y ∧ chi y ≤ 1) →
      AEStronglyMeasurable a μ → (∀ᵐ y ∂μ, ‖a y‖ ≤ K) →
      (∀ᵐ y ∂μ, 0 ≤ a y) →
      Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (g y))
        ((a y*(chi y)^p.val*beta*(v y+eps)^(beta-1)) • g y +
          (v y+eps)^beta • ((a y*p.val*(chi y)^(p.val-1)) • d y))) μ →
      Integrable (fun y => a y*beta^(1-p.val)*(v y+eps)^(p.val-1+beta)*‖d y‖^p.val) μ →
      (beta/2)*(∫ y, a y*((v y+eps)^(beta-1)*‖g y‖^p.val*(chi y)^p.val) ∂μ) ≤
        (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y))
          ((a y*(chi y)^p.val*beta*(v y+eps)^(beta-1)) • g y +
            (v y+eps)^beta • ((a y*p.val*(chi y)^(p.val-1)) • d y)) ∂μ) +
        C*(∫ y, a y*beta^(1-p.val)*(v y+eps)^(p.val-1+beta)*‖d y‖^p.val ∂μ) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_shifted_power_absorption_constant p
  refine ⟨C,hC,?_⟩
  intro α inst μ n v chi a g d beta eps K hbeta hbeta1 heps hv hg hvn hchi hchi01 ha haK han hf he
  have hi := PParabolic.Regularity.Internal.Necessity.integrable_shifted_weighted_gradient μ p hv hg hvn hchi hchi01 ha haK hbeta1 heps
  have hpoint : ∀ᵐ y ∂μ,
      (beta/2)*(a y*((v y+eps)^(beta-1)*‖g y‖^p.val*(chi y)^p.val)) ≤
      inner ℝ (PParabolic.Equation.pFlux p (g y))
        ((a y*(chi y)^p.val*beta*(v y+eps)^(beta-1)) • g y +
          (v y+eps)^beta • ((a y*p.val*(chi y)^(p.val-1)) • d y)) +
      C*(a y*beta^(1-p.val)*(v y+eps)^(p.val-1+beta)*‖d y‖^p.val) := by
    filter_upwards [hvn,hchi01,han] with y hy hc hyA
    convert H n (g y) (d y) (a y) (chi y) (v y) beta eps hyA hc.1 hy hbeta heps using 1 <;> ring
  have hh := integral_mono_ae (hi.const_mul (beta/2)) (hf.add (he.const_mul C)) hpoint
  simp only [Pi.add_apply] at hh
  simpa only [integral_add hf (he.const_mul C), integral_const_mul] using hh
end Wiener.Necessity
