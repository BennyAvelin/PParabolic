/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ForwardAverageContinuity
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Bounded future slices with almost-everywhere spatial continuity have a
jointly continuous literal forward exponential regularization. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuousOn_forward_exponential_of_ae_spatial_slices
    {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (b τ M : ℝ) (hτ : 0 < τ) (hM : 0 ≤ M) (f : X → ℝ → ℝ)
    (hmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) (volume.restrict (Ioi b)))
    (hbound : ∀ x ∈ D, ∀ᵐ s ∂volume.restrict (Ioi b), |f x s| ≤ M)
    (hcont : ∀ᵐ s ∂volume.restrict (Ioi b), ContinuousOn (fun x => f x s) D) :
    ContinuousOn (fun z : X × ℝ => τ⁻¹ * ∫ s in Ioi z.2,
      f z.1 s * Real.exp ((z.2-s)/τ)) (D ×ˢ Ioi b) := by
  let μ : Measure ℝ := volume.restrict (Ioi b)
  let k : ℝ → ℝ := fun s => Real.exp (-s/τ)
  let g : X → ℝ → ℝ := fun x s => f x s * k s
  have hkc : Continuous k := Real.continuous_exp.comp (continuous_id.neg.div_const τ)
  have hMi : Integrable (fun s => M * k s) μ :=
    (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ b).const_mul M
  have hM0 : ∀ᵐ s ∂μ, 0 ≤ M * k s :=
    Eventually.of_forall fun s => mul_nonneg hM (Real.exp_pos _).le
  have hgm : ∀ x ∈ D, AEStronglyMeasurable (g x) μ := by
    intro x hx
    exact (hmeas x hx).mul hkc.aestronglyMeasurable
  have hgb : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖g x s‖ ≤ M * k s := by
    intro x hx
    filter_upwards [hbound x hx] with s hs
    simpa only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), k] using
      mul_le_mul_of_nonneg_right hs (Real.exp_pos (-s/τ)).le
  have hgc : ∀ᵐ s ∂μ, ContinuousOn (fun x => g x s) D := by
    filter_upwards [hcont] with s hs
    exact hs.mul continuousOn_const
  have hc := PParabolic.Analysis.Internal.continuousOn_future_integral_of_dominated_ae_continuous_slices
    D μ g (fun s => M*k s) hM0 hMi hgm hgb hgc
  have hc' : ContinuousOn (fun z : X × ℝ => τ⁻¹ * Real.exp (z.2/τ) *
      ∫ s in Ioi z.2, g z.1 s ∂μ) (D ×ˢ Ioi b) := by
    have he : Continuous (fun z : X × ℝ => τ⁻¹ * Real.exp (z.2/τ)) := by
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_snd.div_const τ))
    exact he.continuousOn.mul (hc.mono (prod_mono_right (subset_univ _)))
  apply hc'.congr
  intro z hz
  have hsub : Ioi z.2 ⊆ Ioi b := by
    intro s hs
    exact (show b < z.2 from hz.2).trans (show z.2 < s from hs)
  dsimp only
  rw [show μ.restrict (Ioi z.2) = volume.restrict (Ioi z.2) from
    Measure.restrict_restrict_of_subset hsub]
  have heq : ∀ s : ℝ, f z.1 s * Real.exp ((z.2-s)/τ) =
      Real.exp (z.2/τ) * g z.1 s := by
    intro s
    dsimp [g,k]
    rw [show (z.2-s)/τ = z.2/τ + -s/τ by ring, Real.exp_add]
    ring
  simp_rw [heq, integral_const_mul]
  ring
end Wiener.Necessity
end
