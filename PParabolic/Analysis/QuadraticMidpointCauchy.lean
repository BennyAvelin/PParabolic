/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
namespace Wiener
end Wiener


/-! A literal quadratic midpoint defect controls the squared L² distance,
and therefore produces an actual L² Cauchy sequence. -/

public section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

local instance _root_.PParabolic.Analysis.Internal.instFactLeENNRealOfNat_wiener : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem memLp_two_sq_integrable
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ := by
  have h := hf.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  simpa [Real.norm_eq_abs, abs_sq] using h

private theorem integral_sq_eq_lp_norm_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp

/-- The literal quadratic midpoint defect is one quarter of the integrated
square of the difference, for any two genuine real `L²` functions. -/
private theorem quadratic_midpoint_defect_integral_identity
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ((∫ x, f x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ) / 2 -
        ∫ x, ((f x + g x) / 2) ^ 2 ∂μ =
      (1 / 4 : ℝ) * ∫ x, (f x - g x) ^ 2 ∂μ := by
  let mid : α → ℝ := fun x => (f x + g x) / 2
  have hmid : MemLp mid 2 μ := by
    dsimp [mid]
    convert (hf.add hg).const_mul (1 / 2 : ℝ) using 1
    ext x
    simp only [Pi.add_apply]
    ring
  have hdiff : MemLp (fun x => f x - g x) 2 μ := hf.sub hg
  have hfSq := memLp_two_sq_integrable hf
  have hgSq := memLp_two_sq_integrable hg
  have hmidSq := memLp_two_sq_integrable hmid
  have hdiffSq := memLp_two_sq_integrable hdiff
  have hpoint (x : α) : (f x - g x) ^ 2 =
      2 * f x ^ 2 + 2 * g x ^ 2 - 4 * mid x ^ 2 := by
    dsimp [mid]
    ring
  have hpolyIntegral :
      (∫ x, (f x - g x) ^ 2 ∂μ) =
        2 * (∫ x, f x ^ 2 ∂μ) + 2 * (∫ x, g x ^ 2 ∂μ) -
          4 * (∫ x, mid x ^ 2 ∂μ) := by
    calc
      _ = ∫ x, 2 * f x ^ 2 + 2 * g x ^ 2 - 4 * mid x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hpoint x
      _ = (∫ x, 2 * f x ^ 2 ∂μ) + (∫ x, 2 * g x ^ 2 ∂μ) -
          ∫ x, 4 * mid x ^ 2 ∂μ := by
        calc
          _ = (∫ x, 2 * f x ^ 2 + 2 * g x ^ 2 ∂μ) -
              ∫ x, 4 * mid x ^ 2 ∂μ := by
            simpa only [Pi.add_apply, Pi.sub_apply] using
              (integral_sub ((hfSq.const_mul 2).add (hgSq.const_mul 2))
                (hmidSq.const_mul 4))
          _ = _ := by
            rw [integral_add (hfSq.const_mul 2) (hgSq.const_mul 2)]
      _ = _ := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hpolyIntegral]
  dsimp [mid]
  ring

private theorem l2_distance_sq_eq_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  have hdiffInt : (∫ x, (f - g) x ^ 2 ∂μ) =
      ∫ x, (f x - g x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    rfl
  calc
    dist (hf.toLp f) (hg.toLp g) ^ 2 =
        ‖-(hf.toLp f) + hg.toLp g‖ ^ 2 := by rw [Lp.dist_eq_norm]
    _ = ‖(hg.toLp g) - (hf.toLp f)‖ ^ 2 := by
      congr 1
      abel_nf
    _ = ‖(hf.toLp f) - (hg.toLp g)‖ ^ 2 := by rw [norm_sub_rev]
    _ = ‖(hf.sub hg).toLp (f - g)‖ ^ 2 := by
      exact congrArg (fun z : Lp ℝ 2 μ => ‖z‖ ^ 2)
        (MemLp.toLp_sub hf hg).symm
    _ = ∫ x, (f x - g x) ^ 2 ∂μ :=
      (integral_sq_eq_lp_norm_sq (hf.sub hg)).symm.trans hdiffInt

/-- For actual `L²` functions, the integrated quadratic midpoint defect is
exactly one quarter of the squared distance between their canonical `L²`
classes. -/
private theorem quadratic_midpoint_defect_eq_quarter_distance_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ((∫ x, f x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ) / 2 -
        ∫ x, ((f x + g x) / 2) ^ 2 ∂μ =
      (1 / 4 : ℝ) * dist (hf.toLp f) (hg.toLp g) ^ 2 := by
  rw [quadratic_midpoint_defect_integral_identity hf hg,
    l2_distance_sq_eq_integral_sq hf hg]

/-- The same defect identity holds after subtracting a common `L²` shift,
as in the one-step quadratic implicit-Euler term. -/
theorem _root_.PParabolic.Analysis.Internal.quadratic_midpoint_defect_common_shift_identity
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g vprev : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hvprev : MemLp vprev 2 μ) :
    ((∫ x, (f x - vprev x) ^ 2 ∂μ) +
        ∫ x, (g x - vprev x) ^ 2 ∂μ) / 2 -
        ∫ x, (((f x + g x) / 2) - vprev x) ^ 2 ∂μ =
      (1 / 4 : ℝ) * ∫ x, (f x - g x) ^ 2 ∂μ := by
  have hshift := Wiener.quadratic_midpoint_defect_integral_identity
    (hf.sub hvprev) (hg.sub hvprev)
  have hmid : ∀ x, ((f x - vprev x) + (g x - vprev x)) / 2 =
      ((f x + g x) / 2) - vprev x := by
    intro x
    ring
  have hdiff : ∀ x, (f x - vprev x) - (g x - vprev x) = f x - g x := by
    intro x
    ring
  have hmidIntegral :
      (∫ x, (((f x - vprev x) + (g x - vprev x)) / 2) ^ 2 ∂μ) =
        ∫ x, (((f x + g x) / 2) - vprev x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hmid]
  have hdiffIntegral :
      (∫ x, ((f x - vprev x) - (g x - vprev x)) ^ 2 ∂μ) =
        ∫ x, (f x - g x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hdiff]
  rw [← hmidIntegral, ← hdiffIntegral]
  exact hshift

/-- Vanishing literal quadratic midpoint defects on the product `atTop` filter
make the canonical `L²` classes of a real-function sequence Cauchy. -/
private theorem cauchySeq_toLp_of_quadratic_midpoint_defect_tendsto_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (fSeq : ℕ → α → ℝ)
    (hf : ∀ k, MemLp (fSeq k) 2 μ)
    (hDefect : Tendsto (fun kl : ℕ × ℕ =>
      ((∫ x, (fSeq kl.1 x) ^ 2 ∂μ) + ∫ x, (fSeq kl.2 x) ^ 2 ∂μ) / 2 -
        ∫ x, ((fSeq kl.1 x + fSeq kl.2 x) / 2) ^ 2 ∂μ)
      (atTop ×ˢ atTop) (𝓝 0)) :
    CauchySeq (fun k => (hf k).toLp (fSeq k)) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  have hsmall : ∀ᶠ kl : ℕ × ℕ in (atTop ×ˢ atTop),
      ((∫ x, (fSeq kl.1 x) ^ 2 ∂μ) + ∫ x, (fSeq kl.2 x) ^ 2 ∂μ) / 2 -
        ∫ x, ((fSeq kl.1 x + fSeq kl.2 x) / 2) ^ 2 ∂μ < ε ^ 2 / 4 :=
    hDefect.eventually_lt_const (by positivity)
  have hdistSmall : ∀ᶠ kl : ℕ × ℕ in (atTop ×ˢ atTop),
      dist ((hf kl.1).toLp (fSeq kl.1)) ((hf kl.2).toLp (fSeq kl.2)) < ε := by
    filter_upwards [hsmall] with kl hkl
    have hidentity := quadratic_midpoint_defect_eq_quarter_distance_sq
      (hf kl.1) (hf kl.2)
    have hdistSq : dist ((hf kl.1).toLp (fSeq kl.1))
        ((hf kl.2).toLp (fSeq kl.2)) ^ 2 = 4 *
          (((∫ x, (fSeq kl.1 x) ^ 2 ∂μ) +
            ∫ x, (fSeq kl.2 x) ^ 2 ∂μ) / 2 -
            ∫ x, ((fSeq kl.1 x + fSeq kl.2 x) / 2) ^ 2 ∂μ) := by
      rw [hidentity]
      ring
    have hdistNonneg : 0 ≤ dist ((hf kl.1).toLp (fSeq kl.1))
        ((hf kl.2).toLp (fSeq kl.2)) := dist_nonneg
    nlinarith
  have hdistAtTop : ∀ᶠ kl : ℕ × ℕ in atTop,
      dist ((hf kl.1).toLp (fSeq kl.1)) ((hf kl.2).toLp (fSeq kl.2)) < ε := by
    simpa only [Filter.prod_atTop_atTop_eq] using hdistSmall
  obtain ⟨N, hN⟩ := Filter.eventually_atTop_prod_self.mp hdistAtTop
  exact ⟨N, fun k hk l hl => hN k l hk hl⟩

end Wiener
