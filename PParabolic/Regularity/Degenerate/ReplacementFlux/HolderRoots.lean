/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Necessity

/-- Actual integrable nonnegative density yields a genuine Lp root, including
at its zeros. No root membership or finite-norm branch is supplied. -/
private theorem memLp_root_of_integrable_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ) (hp : 0 < p) {A : α → ℝ}
    (hi : Integrable A μ) (hn : ∀ᵐ x ∂μ, 0 ≤ A x) :
    MemLp (fun x => (A x)^(1/p)) (ENNReal.ofReal p) μ ∧
      (∀ᵐ x ∂μ, ((A x)^(1/p))^p = A x) := by
  have hm := (Real.continuous_rpow_const (div_nonneg zero_le_one hp.le)).comp_aestronglyMeasurable hi.aestronglyMeasurable
  have he : ∀ᵐ x ∂μ, ((A x)^(1/p))^p = A x := by
    filter_upwards [hn] with x hx
    rw [← Real.rpow_mul hx,one_div_mul_cancel hp.ne',Real.rpow_one]
  have hnorm : Integrable (fun x => ‖(A x)^(1/p)‖^(ENNReal.ofReal p).toReal) μ := by
    apply hi.congr
    filter_upwards [hn,he] with x hx hex
    rw [ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg (Real.rpow_nonneg hx _),hex]
  exact ⟨(integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp hnorm,he⟩

/-- Actual analytic Holder for the two integrable source moment densities. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integral_holder_roots {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) {A B : α → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hnA : ∀ᵐ x ∂μ, 0 ≤ A x) (hnB : ∀ᵐ x ∂μ, 0 ≤ B x) :
    Integrable (fun x => (A x)^(1/p.val)*(B x)^(1/p.conjugate)) μ ∧
      (∫ x, (A x)^(1/p.val)*(B x)^(1/p.conjugate) ∂μ) ≤
        (∫ x, A x ∂μ)^(1/p.val)*(∫ x, B x ∂μ)^(1/p.conjugate) := by
  have hc : Real.HolderConjugate p.val p.conjugate := Real.HolderConjugate.conjExponent p.one_lt
  have hq : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
  obtain ⟨hf,heA⟩ := Wiener.Necessity.memLp_root_of_integrable_nonneg μ p.val p.pos hA hnA
  obtain ⟨hg,heB⟩ := Wiener.Necessity.memLp_root_of_integrable_nonneg μ p.conjugate hq hB hnB
  let : ENNReal.HolderConjugate (ENNReal.ofReal p.val) (ENNReal.ofReal p.conjugate) := hc.ennrealOfReal
  have hi := hf.integrable_mul hg
  have hnF : ∀ᵐ x ∂μ, 0 ≤ (A x)^(1/p.val) := hnA.mono fun _ h => Real.rpow_nonneg h _
  have hnG : ∀ᵐ x ∂μ, 0 ≤ (B x)^(1/p.conjugate) := hnB.mono fun _ h => Real.rpow_nonneg h _
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hc hnF hnG hf hg
  rw [integral_congr_ae heA,integral_congr_ae heB] at H
  exact ⟨hi,H⟩
end Wiener.Necessity
