/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Power.Young
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- Uniform Young absorption for the ACTUAL time-weighted positive-regularized
power test. The constant precedes beta, eps, height, time and spatial weights. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_shifted_power_absorption_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g d : PParabolic.HilbertVec n)
      (a chi v beta eps : ℝ),
      0 ≤ a → 0 ≤ chi → 0 ≤ v → 0 < beta → 0 < eps →
      a*(beta/2)*(v+eps)^(beta-1)*‖g‖^p.val*chi^p.val ≤
        inner ℝ (PParabolic.Equation.pFlux p g)
          ((a*chi^p.val*beta*(v+eps)^(beta-1)) • g +
            (v+eps)^beta • ((a*p.val*chi^(p.val-1)) • d)) +
          C*a*beta^(1-p.val)*(v+eps)^(p.val-1+beta)*‖d‖^p.val := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_lower_constant p
  refine ⟨C,hC,?_⟩
  intro n g d a chi v beta eps ha hchi hv hbeta heps
  have h := mul_le_mul_of_nonneg_left
    (H n g d beta (v+eps) chi hbeta (add_pos_of_nonneg_of_pos hv heps) hchi) ha
  have he : a*inner ℝ (PParabolic.Equation.pFlux p g)
      ((beta*(v+eps)^(beta-1)*chi^p.val) • g +
        (p.val*chi^(p.val-1)*(v+eps)^beta) • d) =
      inner ℝ (PParabolic.Equation.pFlux p g) ((a*chi^p.val*beta*(v+eps)^(beta-1)) • g +
        (v+eps)^beta • ((a*p.val*chi^(p.val-1)) • d)) := by
    simp only [inner_add_right,inner_smul_right]
    ring
  calc
    _ = a*((beta/2)*(v+eps)^(beta-1)*‖g‖^p.val*chi^p.val) := by ring
    _ ≤ a*inner ℝ (PParabolic.Equation.pFlux p g)
        ((beta*(v+eps)^(beta-1)*chi^p.val) • g +
          (p.val*chi^(p.val-1)*(v+eps)^beta) • d) +
        a*(C*beta^(1-p.val)*(v+eps)^(p.val-1+beta)*‖d‖^p.val) := by
      exact (sub_le_iff_le_add).mp (by simpa only [mul_sub] using h)
    _ = _ := by rw [he];ring
end Wiener.Necessity
