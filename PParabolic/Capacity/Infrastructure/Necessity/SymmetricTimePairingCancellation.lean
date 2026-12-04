/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxUnionSymmetricTimeConvolutionPinned
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory
namespace Wiener.Necessity

/-- An integrable antisymmetric two-time pairing cancels. -/
private theorem antisymmetric_time_pairing_integral_zero
    (F : ℝ × ℝ → ℝ) (hF : Integrable F (volume.prod volume))
    (hanti : ∀ s t, F (s,t) = -F (t,s)) :
    (∫ s : ℝ, ∫ t : ℝ, F (s,t)) = 0 := by
  have hswap : (∫ s : ℝ, ∫ t : ℝ, F (s,t)) = (∫ s : ℝ, ∫ t : ℝ, F (t,s)) :=
    integral_integral_swap (f := fun s t => F (s,t)) hF
  have hneg : (∫ s : ℝ, ∫ t : ℝ, F (t,s)) =
      -(∫ s : ℝ, ∫ t : ℝ, F (s,t)) := by
    calc
      _ = ∫ s : ℝ, ∫ t : ℝ, -F (s,t) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun s => integral_congr_ae
          (Filter.Eventually.of_forall fun t => hanti t s)
      _ = -(∫ s : ℝ, ∫ t : ℝ, F (s,t)) := by simp only [integral_neg]
  linarith
/-- The derivative of an even differentiable kernel is odd. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.even_kernel_deriv_neg (k : ℝ → ℝ) (hk : Differentiable ℝ k)
    (heven : ∀ t, k (-t) = k t) : ∀ t, deriv k (-t) = -deriv k t := by
  intro t
  have hh : HasDerivAt (fun x => k (-x)) (-deriv k (-t)) t := by
    simpa only [Function.comp_def, mul_neg, mul_one] using (hk (-t)).hasDerivAt.comp t (hasDerivAt_id t).neg
  have heq : (fun x => k (-x)) = k := funext heven
  rw [heq] at hh
  have h := hh.deriv
  linarith

/-- Odd-kernel bilinear pairings vanish when the product is integrable. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.odd_kernel_time_pairing_integral_zero (f k : ℝ → ℝ)
    (hodd : ∀ t, k (-t) = -k t)
    (hF : Integrable (fun z : ℝ × ℝ => f z.1 * f z.2 * k (z.1-z.2))
      (volume.prod volume)) :
    (∫ s : ℝ, ∫ t : ℝ, f s * f t * k (s-t)) = 0 := by
  apply Wiener.Necessity.antisymmetric_time_pairing_integral_zero _ hF
  intro s t
  simp only
  rw [show t-s = -(s-t) by ring, hodd]
  ring
end Wiener.Necessity
