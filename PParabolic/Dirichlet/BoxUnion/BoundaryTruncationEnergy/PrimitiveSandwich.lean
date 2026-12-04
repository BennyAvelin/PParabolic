/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Dirichlet

/-- A monotone continuous slope lies below and above the secant of its primitive. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.monotone_primitive_sandwich (h : ℝ → ℝ) (hc : Continuous h)
    (hm : Monotone h) (r s : ℝ) :
    h r * (s-r) ≤ (∫ x in (0 : ℝ)..s, h x) - (∫ x in (0 : ℝ)..r, h x) ∧
    (∫ x in (0 : ℝ)..s, h x) - (∫ x in (0 : ℝ)..r, h x) ≤ h s * (s-r) := by
  have hi (a b : ℝ) : IntervalIntegrable h volume a b := hc.intervalIntegrable a b
  have hadd (a b : ℝ) : (∫ x in (0 : ℝ)..a, h x) + (∫ x in a..b, h x) =
      ∫ x in (0 : ℝ)..b, h x :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  rcases le_total r s with hrs | hsr
  · have hl : (∫ _x in r..s, h r) ≤ ∫ x in r..s, h x :=
      intervalIntegral.integral_mono_on hrs intervalIntegrable_const (hi r s)
        (fun _ hx => hm hx.1)
    have hu : (∫ x in r..s, h x) ≤ ∫ _x in r..s, h s :=
      intervalIntegral.integral_mono_on hrs (hi r s) intervalIntegrable_const
        (fun _ hx => hm hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hl hu
    have he := hadd r s
    constructor <;> linarith
  · have hl : (∫ _x in s..r, h s) ≤ ∫ x in s..r, h x :=
      intervalIntegral.integral_mono_on hsr intervalIntegrable_const (hi s r)
        (fun _ hx => hm hx.1)
    have hu : (∫ x in s..r, h x) ≤ ∫ _x in s..r, h r :=
      intervalIntegral.integral_mono_on hsr (hi s r) intervalIntegrable_const
        (fun _ hx => hm hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hl hu
    have he := hadd s r
    constructor <;> nlinarith

end Wiener.Resolutivity.Dirichlet
end
