/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Parameters
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Wiener

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.clock_scale (p eta delta b H rho : ℝ) (heta : 0 < eta) (hH : 0 < H) :
    (if 2 < p then b^(p-2)*(eta*H)^(2-p)*delta*rho^p
      else if p = 2 then delta*rho^2 else delta*H^(2-p)*rho^p) =
      (if 2 < p then b^(p-2)*eta^(2-p)*delta else delta) * H^(2-p)*rho^p := by
  by_cases hp : 2 < p
  · simp only [if_pos hp]
    rw [Real.mul_rpow heta.le hH.le]
    ring
  · by_cases heq : p = 2
    · subst p
      simp [Real.rpow_zero]
    · simp [hp, heq]

private theorem iteration_clock_ratio (p q sigma H₀ rho₀ c : ℝ) (j : ℕ)
    (hq : 0 < q) (hs : 0 < sigma) (hH : 0 < H₀) (hr : 0 < rho₀) :
    c*(q^(j+1)*H₀)^(2-p)*(sigma^(j+1)*rho₀)^p =
      (q^(2-p)*sigma^p) * (c*(q^j*H₀)^(2-p)*(sigma^j*rho₀)^p) := by
  have hqj : 0 ≤ q^j*H₀ := mul_nonneg (pow_nonneg hq.le _) hH.le
  have hsj : 0 ≤ sigma^j*rho₀ := mul_nonneg (pow_nonneg hs.le _) hr.le
  have hqfactor : q^(j+1)*H₀ = q*(q^j*H₀) := by rw [pow_succ]; ring
  have hsfactor : sigma^(j+1)*rho₀ = sigma*(sigma^j*rho₀) := by rw [pow_succ]; ring
  rw [hqfactor, hsfactor, Real.mul_rpow hq.le hqj, Real.mul_rpow hs.le hsj]
  ring

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_clock_step (p q sigma lambda H₀ rho₀ c : ℝ) (j : ℕ)
    (hq : 0 < q) (hsigma : 0 < sigma) (hH₀ : 0 < H₀) (hrho₀ : 0 < rho₀)
    (hc : 0 < c) (hcond : 2*q^(2-p)*sigma^p ≤ 1-lambda) :
    2*(c*(q^(j+1)*H₀)^(2-p)*(sigma^(j+1)*rho₀)^p) ≤
      (1-lambda)*(c*(q^j*H₀)^(2-p)*(sigma^j*rho₀)^p) := by
  have hT : 0 ≤ c*(q^j*H₀)^(2-p)*(sigma^j*rho₀)^p := by
    exact le_of_lt (mul_pos (mul_pos hc (Real.rpow_pos_of_pos
      (mul_pos (pow_pos hq j) hH₀) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hsigma j) hrho₀) _))
  have hh := mul_le_mul_of_nonneg_right hcond hT
  rw [Wiener.Resolutivity.Dirichlet.iteration_clock_ratio p q sigma H₀ rho₀ c j hq hsigma hH₀ hrho₀]
  nlinarith

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_space_step (sigma rho₀ : ℝ) (j : ℕ)
    (hsigma0 : 0 ≤ sigma) (hsigma : sigma ≤ 1/8) (hrho₀ : 0 ≤ rho₀) :
    16*(sigma^(j+1)*rho₀) ≤ 2*(sigma^j*rho₀) := by
  have hscale : 16*sigma ≤ 2 := by linarith
  have hp : 0 ≤ sigma^j*rho₀ := mul_nonneg (pow_nonneg hsigma0 j) hrho₀
  have hh := mul_le_mul_of_nonneg_right hscale hp
  rw [pow_succ]
  nlinarith
end Wiener.Resolutivity.Dirichlet
