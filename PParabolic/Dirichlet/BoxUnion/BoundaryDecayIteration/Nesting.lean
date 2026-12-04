/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Clock
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Wiener

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_nesting (p eta sigma lambda H₀ rho₀ c : ℝ)
    (heta1 : eta < 1) (hsigma : 0 < sigma)
    (hsigma8 : sigma ≤ 1/8) (hlambda : 0 < lambda)
    (hH₀ : 0 < H₀) (hrho₀ : 0 < rho₀) (hc : 0 < c)
    (hcond : 2*(1-eta)^(2-p)*sigma^p ≤ 1-lambda) :
    ∀ j : ℕ,
      0 < (1-eta)^j*H₀ ∧ 0 < sigma^j*rho₀ ∧
      0 < c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p ∧
      sigma^j*rho₀ ≤ rho₀ ∧
      c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p ≤
        c*H₀^(2-p)*rho₀^p ∧
      16*(sigma^(j+1)*rho₀) ≤ 2*(sigma^j*rho₀) ∧
      2*(c*((1-eta)^(j+1)*H₀)^(2-p)*(sigma^(j+1)*rho₀)^p) ≤
        (1-lambda)*(c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p) := by
  have hq : 0 < 1-eta := by linarith
  have hsigma1 : sigma ≤ 1 := by linarith
  have hpos (j : ℕ) : 0 < c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p := by
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos (mul_pos (pow_pos hq j) hH₀) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hsigma j) hrho₀) _)
  have hstep (j : ℕ) := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_clock_step p (1-eta) sigma lambda H₀ rho₀ c j
    hq hsigma hH₀ hrho₀ hc hcond
  have htime : ∀ j : ℕ, c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p ≤
      c*H₀^(2-p)*rho₀^p := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj := hstep j
      have hp := hpos j
      have hlt : (1-lambda) * (c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p) ≤
          c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p := by nlinarith
      have hn := hpos (j+1)
      have hnext : c*((1-eta)^(j+1)*H₀)^(2-p)*(sigma^(j+1)*rho₀)^p ≤
          c*((1-eta)^j*H₀)^(2-p)*(sigma^j*rho₀)^p := by nlinarith
      exact le_trans hnext ih
  intro j
  refine ⟨mul_pos (pow_pos hq j) hH₀, mul_pos (pow_pos hsigma j) hrho₀,
    hpos j, ?_, htime j, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_space_step sigma rho₀ j hsigma.le hsigma8 hrho₀.le,
    hstep j⟩
  have hp : sigma^j ≤ 1 := pow_le_one₀ hsigma.le hsigma1
  nlinarith [mul_le_mul_of_nonneg_right hp hrho₀.le]
end Wiener.Resolutivity.Dirichlet
