/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Young
public import PParabolic.Regularity.Power.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Pointwise absorption of the literal renormalized power integrand. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Power

/-- The genuine cutoff-time error has the source RHS density and coefficient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.power_time_error_le {p eps v c dt : ℝ} (hp : 2 ≤ p) (heps : 0 < eps)
    (hv : 1 ≤ v) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (v ^ (1+eps) / (1+eps)) * (p * c ^ (p-1) * dt) ≤
      (p / (1+eps)) * v ^ (p-1+eps) * |dt| := by
  have hden : 0 < 1 + eps := by linarith only [heps]
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hco := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoffPower_derivative_bounds (one_le_two.trans hp) hc0 hc1
  have hvpow := PParabolic.Regularity.Internal.LocalEnergy.Power.power_energy_le (eps := eps) hp hv
  have hcoeff : 0 ≤ v ^ (1+eps) / (1+eps) :=
    div_nonneg (Real.rpow_nonneg hv0 _) hden.le
  calc
    _ ≤ (v ^ (1+eps) / (1+eps)) * (p * c ^ (p-1) * |dt|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self dt) hco.1) hcoeff
    _ ≤ (v ^ (1+eps) / (1+eps)) * (p * |dt|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hco.2 (abs_nonneg _)) hcoeff
    _ = (p / (1+eps)) * v ^ (1+eps) * |dt| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvpow (div_nonneg hp0 hden.le)) (abs_nonneg _)

/-- The constant is fixed for p alone, before dimension, state, epsilon and
all cutoff factors. This is exactly the lower scalar density used after
inserting theta(t)*phi(x,t)^p in the renormalized source inequality. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_weak_integrand_lower_constant (p : PParabolic.Exponent)
    (hp : 2 ≤ p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a d : PParabolic.HilbertVec n)
      (eps v c dc theta dtheta : ℝ),
      0 < eps → 1 ≤ v → 0 ≤ c → c ≤ 1 → 0 ≤ theta →
      -(v ^ (1+eps) / (1+eps)) * c ^ p.val * dtheta +
        theta * ((eps / 2) * v ^ (eps-1) * ‖a‖ ^ p.val * c ^ p.val -
          C * eps ^ (1-p.val) * v ^ (p.val-1+eps) * ‖d‖ ^ p.val -
          (p.val / (1+eps)) * v ^ (p.val-1+eps) * |dc|) ≤
        -(v ^ (1+eps) / (1+eps)) *
            (dtheta * c ^ p.val + theta * (p.val * c ^ (p.val-1) * dc)) +
          inner ℝ (PParabolic.Equation.pFlux p a)
            ((theta * c ^ p.val * (eps * v ^ (eps-1))) • a +
              v ^ eps • ((theta * (p.val * c ^ (p.val-1))) • d)) := by
  obtain ⟨C, hC, hflux⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_lower_constant p
  refine ⟨C, hC, ?_⟩
  intro n a d eps v c dc theta dtheta heps hv hc0 hc1 htheta
  have hfluxTheta := mul_le_mul_of_nonneg_left
    (hflux n a d eps v c heps (lt_of_lt_of_le zero_lt_one hv) hc0) htheta
  have htimeTheta := mul_le_mul_of_nonneg_left
    (PParabolic.Regularity.Internal.LocalEnergy.Power.power_time_error_le hp heps hv hc0 hc1 (dt := dc)) htheta
  simp only [inner_add_right, inner_smul_right] at hfluxTheta ⊢
  linarith only [hfluxTheta, htimeTheta]

end Wiener.LocalEnergy.Power
