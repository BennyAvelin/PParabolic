/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.WeakIntegrand
public import PParabolic.Regularity.Power.ProductDerivatives
import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! The absorbed density is below the literal physical renormalized
integrand, with all joint derivatives produced from the actual cutoff. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Power

/-- Actual source integrand comparison for arbitrary joint cutoffs and compact
temporal multipliers. The constant precedes epsilon, dimension and all data. -/
private theorem exists_literal_power_integrand_lower_constant (p : PParabolic.Exponent) (hp : 2 ≤ p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (phi : PParabolic.Space n × ℝ → ℝ) (theta : ℝ → ℝ)
      (y : PParabolic.Space n × ℝ) (a : PParabolic.HilbertVec n) (eps v : ℝ),
      DifferentiableAt ℝ phi y → DifferentiableAt ℝ theta y.2 →
      0 < eps → 1 ≤ v → 0 ≤ phi y → phi y ≤ 1 → 0 ≤ theta y.2 →
      -(v ^ (1+eps) / (1+eps)) * phi y ^ p.val * deriv theta y.2 +
        theta y.2 * ((eps / 2) * v ^ (eps-1) * ‖a‖ ^ p.val * phi y ^ p.val -
          C * eps ^ (1-p.val) * v ^ (p.val-1+eps) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val -
          (p.val / (1+eps)) * v ^ (p.val-1+eps) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) ≤
        -(v ^ (1+eps) / (1+eps)) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => theta z.2 * phi z ^ p.val) y +
          inner ℝ (PParabolic.Equation.pFlux p a)
            (((theta y.2 * phi y ^ p.val) * (eps * v ^ (eps-1))) • a +
              v ^ eps • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => theta z.2 * phi z ^ p.val) y) := by
  obtain ⟨C, hC, h⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_weak_integrand_lower_constant p hp
  refine ⟨C, hC, ?_⟩
  intro n phi theta y a eps v hphi htheta heps hv hphi0 hphi1 htheta0
  rw [PParabolic.Regularity.Internal.LocalEnergy.Power.testTimeDerivative_temporal_mul_power p hphi htheta,
    PParabolic.Regularity.Internal.LocalEnergy.Power.testSpatialGradient_temporal_mul_power p hphi htheta]
  exact h n a (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) eps v (phi y)
    (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y) (theta y.2) (deriv theta y.2)
    heps hv hphi0 hphi1 htheta0

/-- Pointwise lower bound for the expanded power-renormalization integrand. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_literal_power_density_lower_constant (p : PParabolic.Exponent) (hp : 2 ≤ p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (phi : PParabolic.Space n × ℝ → ℝ) (theta : ℝ → ℝ)
      (y : PParabolic.Space n × ℝ) (a : PParabolic.HilbertVec n) (eps v : ℝ),
      DifferentiableAt ℝ phi y → DifferentiableAt ℝ theta y.2 →
      0 < eps → 1 ≤ v → 0 ≤ phi y → phi y ≤ 1 → 0 ≤ theta y.2 →
      -(v ^ (1+eps) / (1+eps)) * phi y ^ p.val * deriv theta y.2 +
        theta y.2 * ((eps / 2) * v ^ (eps-1) * ‖a‖ ^ p.val * phi y ^ p.val -
          C * eps ^ (1-p.val) * v ^ (p.val-1+eps) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val -
          (p.val / (1+eps)) * v ^ (p.val-1+eps) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) ≤
        -(v ^ (1+eps) / (1+eps)) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => theta z.2 * phi z ^ p.val) y +
          eps * (theta y.2 * phi y ^ p.val) * v ^ (eps-1) * ‖a‖ ^ p.val +
          v ^ eps * inner ℝ (PParabolic.Equation.pFlux p a)
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => theta z.2 * phi z ^ p.val) y) := by
  obtain ⟨C, hC, h⟩ := Wiener.LocalEnergy.Power.exists_literal_power_integrand_lower_constant p hp
  refine ⟨C, hC, ?_⟩
  intro n phi theta y a eps v hphi htheta heps hv hphi0 hphi1 htheta0
  have hraw := h n phi theta y a eps v hphi htheta heps hv hphi0 hphi1 htheta0
  have hself : inner ℝ (PParabolic.Equation.pFlux p a) a = ‖a‖ ^ p.val := by
    rw [real_inner_comm, PParabolic.Equation.Internal.inner_self_pFlux]
  simp only [inner_add_right, inner_smul_right, hself] at hraw
  convert! hraw using 1
  ring

end Wiener.LocalEnergy.Power
