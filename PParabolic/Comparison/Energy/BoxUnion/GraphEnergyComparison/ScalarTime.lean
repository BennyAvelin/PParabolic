/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.ExplicitSolutions.TimeKink
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- The lateral barrier time coefficient satisfies the source-interval
scalar distributional derivative identity for every compact smooth test. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_time_distributional_identity (a b t₀ L : ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (if t.val < t₀ then -L else L) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (L*|t.val-t₀|) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => (if t < t₀ then -L else L)*φ t),
    PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => (L*|t-t₀|) * deriv φ t)]
  have h0 (t : ℝ) (ht : t ∉ Ioo a b) : φ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hs h))
  have hd0 (t : ℝ) (ht : t ∉ Ioo a b) : deriv φ t = 0 := by
    have hd := fderiv_of_notMem_tsupport ℝ (fun h => ht (hs h))
    change fderiv ℝ φ t 1 = 0
    rw [hd]
    rfl
  have he1 : (∫ t in Ioo a b, (if t < t₀ then -L else L)*φ t) =
      ∫ t, (if t < t₀ then -L else L)*φ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [h0 t ht,mul_zero]
  have he2 : (∫ t in Ioo a b, (L*|t-t₀|)*deriv φ t) =
      ∫ t, (L*|t-t₀|)*deriv φ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [hd0 t ht,mul_zero]
  rw [he1,he2]
  have hstep : (fun t : ℝ => (if t < t₀ then -L else L)*φ t) =
      fun t => L*((if t < t₀ then (-1:ℝ) else 1)*φ t) := by
    funext t
    split_ifs <;> ring
  have hspace : (fun t : ℝ => (L*|t-t₀|)*deriv φ t) =
      fun t => L*(|t-t₀| * deriv φ t) := by funext t; ring
  rw [hstep,hspace,integral_const_mul,integral_const_mul]
  rw [(PParabolic.Equation.Internal.Comparison.absolute_time_kink_integration_by_parts t₀ φ hφ hc).2.2]
  ring

/-- The bottom affine time coefficient has the matching interval identity. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_time_distributional_identity (a b K : ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K*(t.val-a)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have h := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.lateral_time_distributional_identity a b a K φ hφ hc hs
  have h₁ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (if t.val < a then -K else K)*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    rw [if_neg (not_lt_of_ge t.property.1.le)]
  have h₂ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (K*|t.val-a|) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K*(t.val-a)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    rw [abs_of_pos (sub_pos.mpr t.property.1)]
  rw [h₁,h₂] at h
  exact h

/-- The derivative of a compact interior time test integrates to zero on the
source interval. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_test_derivative_integral_zero (a b : ℝ) (hab : a < b)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
    (lt_irrefl a) (hs h).1)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
    (lt_irrefl b) (hs h).2)
  have hi : IntervalIntegrable (deriv φ) volume a b :=
    (hφ.continuous_deriv (by simp)).intervalIntegrable _ _
  have he : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t in a..b, deriv φ t := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (deriv φ), intervalIntegral.integral_of_le hab.le]
    exact setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := a) (b := b))
  rw [he, intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (hφ.differentiable (by simp) t)) hi, hφa, hφb, sub_self]

/-- Scalar integration by parts is preserved after adding a constant spatial
pairing and multiplying the time profile by its fixed spatial pairing. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_affine_pairing_time_identity (a b : ℝ) (hab : a < b)
    (g d : ℝ → ℝ) (hg : Continuous g)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : tsupport φ ⊆ Ioo a b) (A B : ℝ)
    (hscalar : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t.val*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, g t.val*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d t.val*A)*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (B+g t.val*A)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have h1 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => B*deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      (continuous_const.mul (hφd.comp continuous_subtype_val))
  have h2 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => A*(g t.val*deriv φ t.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      (continuous_const.mul ((hg.comp continuous_subtype_val).mul
        (hφd.comp continuous_subtype_val)))
  have hr : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => (B+g t.val*A)*deriv φ t.val) =
      fun t => B*deriv φ t.val + A*(g t.val*deriv φ t.val) := by
    funext t
    ring
  have hl : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => (d t.val*A)*φ t.val) =
      fun t => A*(d t.val*φ t.val) := by
    funext t
    ring
  rw [hr,hl,integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul,
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_test_derivative_integral_zero a b hab φ hφ hs, mul_zero, zero_add, hscalar]
  ring
end Wiener.Resolutivity.Dirichlet
end
