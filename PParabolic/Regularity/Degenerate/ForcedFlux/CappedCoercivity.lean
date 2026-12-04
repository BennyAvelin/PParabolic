/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.Energy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- The actual clipped mixed-gradient pairing retains the sharp original
coercivity. No pFlux of a gradient difference is substituted. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.capped_mixed_flux_coercivity {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (k s : ℝ) (Gu Gv : PParabolic.HilbertVec n) :
    (2:ℝ)^(2-p.val)*(if s ≤ k then ‖Gu-Gv‖^p.val else 0) ≤
      inner ℝ (PParabolic.Equation.pFlux p Gu-PParabolic.Equation.pFlux p Gv)
        (Gu-Gv-PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k (fun _ : Unit => s) (fun _ => Gu-Gv) ()) := by
  simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient,Set.indicator_apply,Set.mem_ofPred_eq]
  by_cases h : k < s
  · rw [if_pos h,if_neg (not_le.mpr h),sub_self,inner_zero_right,mul_zero]
  · rw [if_neg h,if_pos (le_of_not_gt h),sub_zero]
    exact PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n Gu Gv

/-- Source forcing paired with the genuine capped value is bounded by k f;
combining it with sharp mixed coercivity gives the spatial-test estimate. -/
private theorem capped_forced_pairing_bound {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (k s f : ℝ) (hf : 0 ≤ f) (Gu Gv : PParabolic.HilbertVec n) :
    f*min s k-inner ℝ (PParabolic.Equation.pFlux p Gu-PParabolic.Equation.pFlux p Gv)
      (Gu-Gv-PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k (fun _ : Unit => s) (fun _ => Gu-Gv) ()) ≤
      k*f-(2:ℝ)^(2-p.val)*(if s ≤ k then ‖Gu-Gv‖^p.val else 0) := by
  have h1 := PParabolic.Regularity.Internal.Necessity.capped_mixed_flux_coercivity p hp k s Gu Gv
  have h2 := mul_le_mul_of_nonneg_left (min_le_right s k) hf
  linarith only [h1,h2]

/-- The literal clipped time primitive is nonnegative on the source range. -/
private theorem clipped_primitive_bounds (k s : ℝ) (hk : 0 ≤ k) (hs : 0 ≤ s) :
    0 ≤ (1/2:ℝ)*s^2-(1/2:ℝ)*(max (s-k) 0)^2 ∧
    (1/2:ℝ)*s^2-(1/2:ℝ)*(max (s-k) 0)^2 ≤ k*s := by
  by_cases h : s ≤ k
  · rw [max_eq_right (sub_nonpos.mpr h)]
    constructor
    · nlinarith only [sq_nonneg s]
    · nlinarith only [hs,h]
  · rw [max_eq_left (by linarith : 0 ≤ s-k)]
    constructor <;> nlinarith only [hk,hs,h]
end Wiener.Necessity
