/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.PrimitiveL1
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! Strong cutoff difference quotients and both actual time-correction limits. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Wiener.LocalEnergy.Nonlinear.Time
open Wiener.Evolution
variable {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The literal strong time quotient of the cutoff, before spatial pairing. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient (q : ℝ → Y) (h t : ℝ) : Y := h⁻¹ • (q (t+h)-q t)

private theorem continuous_cutoffQuotient {q : ℝ → Y} (hq : Continuous q) (h : ℝ) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h) :=
  ((hq.comp (continuous_id.add continuous_const)).sub hq).const_smul _

private theorem tendsto_cutoffQuotient {q : ℝ → Y} (hq : ContDiff ℝ 1 q)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun j => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q (h j) t) atTop (𝓝 (deriv q t)) := by
  have hr : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩
  exact ((hq.differentiable (by norm_num) t).hasDerivAt.tendsto_slope_zero_right).comp hr

private theorem norm_cutoffQuotient_le {q : ℝ → Y} (hq : ContDiff ℝ 1 q)
    {b T K t h : ℝ} (hK : ∀ s ∈ Icc b T, ‖deriv q s‖ ≤ K)
    (ht : t ∈ Icc b T) (hth : t+h ∈ Icc b T) (hh : 0 < h) :
    ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t‖ ≤ K := by
  have hm := (convex_Icc b T).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hq.differentiable (by norm_num) s) hK ht hth
  rw [add_sub_cancel_left, Real.norm_of_nonneg hh.le] at hm
  calc
    ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t‖ = h⁻¹ * ‖q (t+h)-q t‖ := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    _ ≤ h⁻¹ * (K*h) := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hh.le)
    _ = K := by rw [mul_left_comm, inv_mul_cancel₀ hh.ne', mul_one]

variable {b T δ : ℝ}

private theorem integrable_test_quotient_pairing
    (B : Y →L[ℝ] X →L[ℝ] ℝ) (R : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {q : ℝ → Y} (hq : ContDiff ℝ 1 q)
    {τ : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T} (hτ : Continuous τ)
    (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      ψ t.val * B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val) (R (τ t)))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hq.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_range R.continuous).isBounded.exists_norm_le
  have hcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      ψ t.val * B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val) (R (τ t))) :=
    (hψ.comp continuous_subtype_val).mul
      ((B.continuous.comp ((continuous_cutoffQuotient hq.continuous h).comp
        continuous_subtype_val)).clm_apply (R.continuous.comp hτ))
  apply (integrable_const (P * (‖B‖ * K * C))).mono' hcont.aestronglyMeasurable
  filter_upwards with t
  have ht : t.val ∈ Icc b T := ⟨by linarith only [t.property.1, hδ],
    by linarith only [t.property.2, hδ]⟩
  have ht' : t.val+h ∈ Icc b T := ⟨by linarith only [ht.1, hh],
    by linarith only [t.property.2, hsmall]⟩
  have hqbound := norm_cutoffQuotient_le hq hK ht ht' hh
  have hR := hC _ (mem_range_self (τ t))
  calc
    _ = ‖ψ t.val‖ * ‖B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val) (R (τ t))‖ := norm_mul _ _
    _ ≤ ‖ψ t.val‖ * (‖B‖ * ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val‖ * ‖R (τ t)‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm₂ _ _) (norm_nonneg _)
    _ ≤ P * (‖B‖ * K * C) := mul_le_mul (hP t.val ht)
      (mul_le_mul (mul_le_mul_of_nonneg_left hqbound (norm_nonneg B)) hR
        (norm_nonneg _) (mul_nonneg (norm_nonneg B) (hqbound.trans' (norm_nonneg _))))
      (mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg _)) (norm_nonneg _))
      ((norm_nonneg _).trans (hP t.val ht))

private theorem tendsto_integral_test_quotient_pairing
    (B : Y →L[ℝ] X →L[ℝ] ℝ) (R : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {q : ℝ → Y} (hq : ContDiff ℝ 1 q)
    (hδ : 0 < δ)
    {τ : ℕ → PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T}
    (hτ : ∀ j, Continuous (τ j))
    (htτ : ∀ t, Tendsto (fun j => τ j t) atTop
      (𝓝 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime (b := b) (T := T) hδ t))))
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j)
    (hsmall : ∀ j, h j < δ) (ht : Tendsto h atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ),
      ψ t.val * B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q (h j) t.val) (R (τ j t))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ),
        ψ t.val * B (deriv q t.val) (R (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hq.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_range R.continuous).isBounded.exists_norm_le
  apply tendsto_integral_of_dominated_convergence
    (fun _ => P * (‖B‖ * K * C))
  · intro j
    exact (integrable_test_quotient_pairing B R hq (hτ j) hδ (hh j) (hsmall j) hψ).1
  · exact integrable_const _
  · intro j
    filter_upwards with t
    have ht₀ : t.val ∈ Icc b T := ⟨by linarith only [t.property.1, hδ],
      by linarith only [t.property.2, hδ]⟩
    have ht₁ : t.val+h j ∈ Icc b T := ⟨by linarith only [ht₀.1, hh j],
      by linarith only [t.property.2, hsmall j]⟩
    have hqb := norm_cutoffQuotient_le hq hK ht₀ ht₁ (hh j)
    have hRb := hC _ (mem_range_self (τ j t))
    rw [norm_mul]
    apply mul_le_mul (hP t.val ht₀) _ (norm_nonneg _)
      ((norm_nonneg _).trans (hP t.val ht₀))
    exact (B.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hqb (norm_nonneg B)) hRb
        (norm_nonneg _) (mul_nonneg (norm_nonneg B) ((norm_nonneg _).trans hqb)))
  · filter_upwards with t
    have hc : Continuous (fun z : Y × X => B z.1 z.2) :=
      (B.continuous.comp continuous_fst).clm_apply continuous_snd
    exact tendsto_const_nhds.mul ((hc.tendsto _).comp
      ((tendsto_cutoffQuotient hq hh ht t.val).prodMk_nhds
        ((R.continuous.tendsto _).comp (htτ t))))

/-- Both cutoff-correction pairings are genuinely integrable on every
inner window, for the current and shifted continuous state path. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_cutoffQuotient_pairings
    (B : Y →L[ℝ] X →L[ℝ] ℝ) (R : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {q : ℝ → Y} (hq : ContDiff ℝ 1 q)
    (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      ψ t.val * B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val) (R (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      ψ t.val * B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val) (R (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  exact ⟨Wiener.LocalEnergy.Nonlinear.Time.integrable_test_quotient_pairing B R hq
      (continuous_subtype_val.subtype_mk _) hδ hh hsmall hψ,
    Wiener.LocalEnergy.Nonlinear.Time.integrable_test_quotient_pairing B R hq
      ((continuous_subtype_val.add continuous_const).subtype_mk _) hδ hh hsmall hψ⟩

/-- The two variable-cutoff corrections converge to the same actual time
partial term. The shifted state is handled by continuity, without a new V test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.tendsto_integral_cutoffQuotient_pairings
    (B : Y →L[ℝ] X →L[ℝ] ℝ) (R : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {q : ℝ → Y} (hq : ContDiff ℝ 1 q)
    (hδ : 0 < δ) {h : ℕ → ℝ} (hh : ∀ j, 0 < h j)
    (hsmall : ∀ j, h j < δ) (ht : Tendsto h atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ),
      ψ t.val * B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q (h j) t.val)
        (R (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val * B (deriv q t.val)
        (R (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) ∧
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ),
      ψ t.val * B (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q (h j) t.val)
        (R (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh j) (hsmall j) t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val * B (deriv q t.val)
        (R (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
  constructor
  · exact Wiener.LocalEnergy.Nonlinear.Time.tendsto_integral_test_quotient_pairing B R hq hδ
      (fun _ => continuous_subtype_val.subtype_mk _) (fun _ => tendsto_const_nhds)
      hh hsmall ht hψ
  · apply Wiener.LocalEnergy.Nonlinear.Time.tendsto_integral_test_quotient_pairing B R hq hδ
      (fun _ => (continuous_subtype_val.add continuous_const).subtype_mk _) _
      hh hsmall ht hψ
    intro t
    have hv : Tendsto (fun j => t.val+h j) atTop (𝓝 t.val) := by
      simpa only [add_zero] using tendsto_const_nhds.add ht
    exact tendsto_subtype_rng.mpr hv

/-- A continuous scalar path on the original closed interval has a genuinely
integrable interior restriction. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := (isCompact_range F.continuous).isBounded.exists_norm_le
  exact (integrable_const C).mono'
    (F.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ] {J G : ℝ → ℝ} {A : ℝ≥0}

/-- The correction pairing is exactly the physical spatial integral of the
weight increment times J, divided by the actual time increment. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient_pairing_primitiveL1
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G)
    (q : ℝ → α →ᵇ ℝ) (h t : ℝ) (v : Lp ℝ 2 μ) :
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t) (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG v) =
      (∫ a, (q (t+h) a-q t a) * J (v a) ∂μ) / h := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing_primitiveL1 hJ hG, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy]
  calc
    _ = ∫ a, h⁻¹ * ((q (t+h) a-q t a) * J (v a)) ∂μ := by
      congr 1
      funext a
      change (h⁻¹ * (q (t+h) a-q t a)) * J (v a) = _
      exact mul_assoc _ _ _
    _ = _ := by rw [integral_const_mul, div_eq_mul_inv, mul_comm]

end Wiener.LocalEnergy.Nonlinear.Time
end
