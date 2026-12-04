/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Scalar power calculus for the nonlinear energy test. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Power

/-- The time primitive of the power test, on the positive state range. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.hasDerivAt_powerPrimitive {eps x : ℝ} (heps : 0 < eps) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => s ^ (1 + eps) / (1 + eps)) (x ^ eps) x := by
  have hden : 1 + eps ≠ 0 := ne_of_gt (by linarith only [heps])
  have h := (Real.hasDerivAt_rpow_const (p := 1 + eps) (Or.inl hx.ne')).div_const
    (1 + eps)
  have hcoef : (1 + eps) * x ^ (1 + eps - 1) / (1 + eps) = x ^ eps := by
    rw [show 1 + eps - 1 = eps by ring, mul_div_cancel_left₀ _ hden]
  rw [hcoef] at h
  exact h

/-- The derivative used in the diffusion term. Negative exponents are allowed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.hasDerivAt_powerTest {eps x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => s ^ eps) (eps * x ^ (eps - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

/-- The state lower bound gives the time-cutoff error estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.power_energy_le {p eps v : ℝ} (hp : 2 ≤ p) (hv : 1 ≤ v) :
    v ^ (1 + eps) ≤ v ^ (p - 1 + eps) :=
  Real.rpow_le_rpow_of_exponent_le hv (by linarith only [hp])

/-- This derivative formula includes the zero cutoff value. -/
private theorem hasDerivAt_cutoffPower {p c : ℝ} (hp : 1 ≤ p) :
    HasDerivAt (fun s : ℝ => s ^ p) (p * c ^ (p - 1)) c :=
  Real.hasDerivAt_rpow_const (Or.inr hp)

/-- The coefficient in either the spatial or temporal cutoff derivative is
bounded by p, independently of the cutoff and its support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.cutoffPower_derivative_bounds {p c : ℝ} (hp : 1 ≤ p)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ p * c ^ (p - 1) ∧ p * c ^ (p - 1) ≤ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine ⟨mul_nonneg hp0 (Real.rpow_nonneg hc0 _), ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.rpow_le_one hc0 hc1 (sub_nonneg.mpr hp)) hp0

/-- Assuming `hphi`, `hphi0`, and `hphi1`, the derivative of the temporal
cutoff slice has the stated bound. -/
private theorem abs_deriv_cutoffPower {p t : ℝ} {phi : ℝ → ℝ}
    (hp : 1 ≤ p) (hphi : DifferentiableAt ℝ phi t)
    (hphi0 : 0 ≤ phi t) (hphi1 : phi t ≤ 1) :
    |deriv (fun s => phi s ^ p) t| ≤ p * |deriv phi t| := by
  have hd := (hasDerivAt_cutoffPower (c := phi t) hp).comp t hphi.hasDerivAt
  change HasDerivAt (fun s => phi s ^ p) (p * phi t ^ (p - 1) * deriv phi t) t at hd
  rw [hd.deriv, abs_mul,
    abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Power.cutoffPower_derivative_bounds hp hphi0 hphi1).1]
  exact mul_le_mul_of_nonneg_right
    (PParabolic.Regularity.Internal.LocalEnergy.Power.cutoffPower_derivative_bounds hp hphi0 hphi1).2 (abs_nonneg _)

end Wiener.LocalEnergy.Power
