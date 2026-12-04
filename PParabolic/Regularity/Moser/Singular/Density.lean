/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Young
public import PParabolic.Regularity.Power.ProductDerivatives
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Singular power testing retains the time density at exponent m. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy

/-- The singular time error retains the higher power of the state. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.power_time_error_le {p eps v c dt : ℝ} (hp : 1 ≤ p) (heps : 0 < eps)
    (hv : 1 ≤ v) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (v ^ (1+eps) / (1+eps)) * (p * c ^ (p-1) * dt) ≤
      (p / (1+eps)) * v ^ (1+eps) * |dt| := by
  have hden : 0 < 1 + eps := by linarith only [heps]
  have hco := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoffPower_derivative_bounds hp hc0 hc1
  have hcoeff : 0 ≤ v ^ (1+eps) / (1+eps) :=
    div_nonneg (Real.rpow_nonneg (zero_le_one.trans hv) _) hden.le
  calc
    _ ≤ (v ^ (1+eps) / (1+eps)) * (p * c ^ (p-1) * |dt|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self dt) hco.1) hcoeff
    _ ≤ (v ^ (1+eps) / (1+eps)) * (p * |dt|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hco.2 (abs_nonneg _)) hcoeff
    _ = _ := by ring

/-- The exact absorbed renormalized integrand, with both errors bounded by
the source power m=1+eps. The constant is independent of m and the height. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_density_lower_constant (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (phi : PParabolic.Space n × ℝ → ℝ) (theta : ℝ → ℝ)
      (y : PParabolic.Space n × ℝ) (a : PParabolic.HilbertVec n) (eps v : ℝ),
      DifferentiableAt ℝ phi y → DifferentiableAt ℝ theta y.2 →
      0 < eps → 1 ≤ v → 0 ≤ phi y → phi y ≤ 1 → 0 ≤ theta y.2 →
      -(v ^ (1+eps) / (1+eps)) * phi y ^ p.val * deriv theta y.2 +
        theta y.2 * ((eps / 2) * v ^ (eps-1) * ‖a‖ ^ p.val * phi y ^ p.val -
          C * eps ^ (1-p.val) * v ^ (1+eps) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val -
          (p.val / (1+eps)) * v ^ (1+eps) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) ≤
        -(v ^ (1+eps) / (1+eps)) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => theta z.2 * phi z ^ p.val) y +
          eps * (theta y.2 * phi y ^ p.val) * v ^ (eps-1) * ‖a‖ ^ p.val +
          v ^ eps * inner ℝ (PParabolic.Equation.pFlux p a)
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => theta z.2 * phi z ^ p.val) y) := by
  obtain ⟨C, hC, hflux⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_lower_constant p
  refine ⟨C, hC, ?_⟩
  intro n phi theta y a eps v hphi htheta heps hv hc0 hc1 ht0
  have hvpow : v ^ (p.val - 1 + eps) ≤ v ^ (1 + eps) :=
    Real.rpow_le_rpow_of_exponent_le hv (by linarith only [hp])
  have hflux0 := hflux n a (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) eps v (phi y)
    heps (zero_lt_one.trans_le hv) hc0
  have herror := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvpow
      (mul_nonneg hC (Real.rpow_nonneg heps.le (1-p.val))))
    (Real.rpow_nonneg (norm_nonneg (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)) p.val)
  have hflux1 : (eps / 2) * v ^ (eps-1) * ‖a‖ ^ p.val * phi y ^ p.val -
      C * eps ^ (1-p.val) * v ^ (1+eps) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p a)
        ((eps * v ^ (eps-1) * phi y ^ p.val) • a +
          (p.val * phi y ^ (p.val-1) * v ^ eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) :=
    (sub_le_sub_left herror _).trans hflux0
  have hfluxTheta := mul_le_mul_of_nonneg_left hflux1 ht0
  have htimeTheta := mul_le_mul_of_nonneg_left
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.power_time_error_le p.one_lt.le heps hv hc0 hc1 (dt := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y)) ht0
  have hself : inner ℝ (PParabolic.Equation.pFlux p a) a = ‖a‖ ^ p.val := by
    rw [real_inner_comm, PParabolic.Equation.Internal.inner_self_pFlux]
  rw [PParabolic.Regularity.Internal.LocalEnergy.Power.testTimeDerivative_temporal_mul_power p hphi htheta,
    PParabolic.Regularity.Internal.LocalEnergy.Power.testSpatialGradient_temporal_mul_power p hphi htheta]
  simp only [inner_add_right, inner_smul_right, hself] at hfluxTheta ⊢
  linarith only [hfluxTheta, htimeTheta]

end Wiener.LocalEnergy.Moser.Singular
