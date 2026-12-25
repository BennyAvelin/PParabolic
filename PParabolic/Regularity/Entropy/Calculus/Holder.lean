/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Calculus.Cutoff
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy


/-! Holder reduction of the literal entropy cutoff error. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Wiener.LocalEnergy.Entropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem memLp_rpow_inv_of_integrable {f : X → ℝ} {a : ℝ}
    (ha : 0 < a) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : Integrable f μ) :
    MemLp (fun x => f x^a) (ENNReal.ofReal (1/a)) μ := by
  have h := (memLp_one_iff_integrable.mpr hf).norm_rpow_div (q := ENNReal.ofReal a)
    (Or.inl one_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal ha.le] at h
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_one]
  apply (memLp_congr_ae ?_).mp h
  filter_upwards [hf0] with x hx
  rw [Real.norm_of_nonneg hx]

/-- Integrability of the actual Holder product, produced from integrability of its bases. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_rpow_mul_rpow {f g : X → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x^a*g x^(1-a)) μ := by
  have hconj : (1/a).HolderConjugate (1/(1-a)) := by
    simpa only [one_div] using Real.HolderConjugate.inv_one_sub_inv ha ha1
  have := hconj.ennrealOfReal
  exact (Wiener.LocalEnergy.Entropy.memLp_rpow_inv_of_integrable ha hf0 hf).integrable_mul
    (Wiener.LocalEnergy.Entropy.memLp_rpow_inv_of_integrable (sub_pos.mpr ha1) hg0 hg)

/-- The Holder reduction requires only integrability of the two nonnegative bases;
the fractional-power memberships are produced in the proof. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_rpow_mul_rpow_le {f g : X → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x^a * g x^(1-a) ∂μ) ≤ (∫ x, f x ∂μ)^a * (∫ x, g x ∂μ)^(1-a) := by
  have hb : 0 < 1-a := sub_pos.mpr ha1
  have hconj : (1/a).HolderConjugate (1/(1-a)) := by
    simpa only [one_div] using Real.HolderConjugate.inv_one_sub_inv ha ha1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (hf0.mono (fun x hx => Real.rpow_nonneg hx _))
    (hg0.mono (fun x hx => Real.rpow_nonneg hx _))
    (Wiener.LocalEnergy.Entropy.memLp_rpow_inv_of_integrable ha hf0 hf) (Wiener.LocalEnergy.Entropy.memLp_rpow_inv_of_integrable hb hg0 hg)
  have heqf : (fun x => (f x^a)^(1/a)) =ᵐ[μ] f := by
    filter_upwards [hf0] with x hx
    rw [← Real.rpow_mul hx, mul_one_div_cancel ha.ne', Real.rpow_one]
  have heqg : (fun x => (g x^(1-a))^(1/(1-a))) =ᵐ[μ] g := by
    filter_upwards [hg0] with x hx
    rw [← Real.rpow_mul hx, mul_one_div_cancel hb.ne', Real.rpow_one]
  rw [integral_congr_ae heqf, integral_congr_ae heqg] at h
  simpa only [one_div_one_div] using h

/-- Literal weighted Holder step, with the actual cutoff exponents and no quotient
at its zeros. Integrability hypotheses are precisely the two Holder bases. -/
private theorem integral_cutoff_error_le {u η g : X → ℝ} {p a : ℝ} {k : ℕ}
    (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1)
    (hk : p/(1-a) ≤ (k : ℝ)) (hkp : p < (k : ℝ))
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hη : ∀ᵐ x ∂μ, 0 ≤ η x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hbase : Integrable (fun x => (1+u x)*η x^k) μ)
    (hres : Integrable (fun x => η x^((k : ℝ)-p/(1-a))*g x^(p/(1-a))) μ) :
    (∫ x, (1+u x)^a * η x^((k : ℝ)-p) * g x^p ∂μ) ≤
      (∫ x, (1+u x)*η x^k ∂μ)^a *
        (∫ x, η x^((k : ℝ)-p/(1-a))*g x^(p/(1-a)) ∂μ)^(1-a) := by
  have hbase0 : ∀ᵐ x ∂μ, 0 ≤ (1+u x)*η x^k := by
    filter_upwards [hu, hη] with x hux hηx
    exact mul_nonneg (by linarith) (pow_nonneg hηx _)
  have hres0 : ∀ᵐ x ∂μ, 0 ≤ η x^((k : ℝ)-p/(1-a))*g x^(p/(1-a)) := by
    filter_upwards [hη, hg] with x hηx hgx
    exact mul_nonneg (Real.rpow_nonneg hηx _) (Real.rpow_nonneg hgx _)
  have heq : (fun x => (1+u x)^a * η x^((k : ℝ)-p) * g x^p) =ᵐ[μ]
      (fun x => ((1+u x)*η x^k)^a *
        (η x^((k : ℝ)-p/(1-a))*g x^(p/(1-a)))^(1-a)) := by
    filter_upwards [hu, hη, hg] with x hux hηx hgx
    exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoff_holder_factorization hp ha ha1 hηx hux hgx hk hkp
  rw [integral_congr_ae heq]
  exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_rpow_mul_rpow_le ha ha1 hbase0 hres0 hbase hres

/-- The original cutoff error is integrable, including at the zero set. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_error {u η g : X → ℝ} {p a : ℝ} {k : ℕ}
    (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1)
    (hk : p/(1-a) ≤ (k : ℝ)) (hkp : p < (k : ℝ))
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hη : ∀ᵐ x ∂μ, 0 ≤ η x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hbase : Integrable (fun x => (1+u x)*η x^k) μ)
    (hres : Integrable (fun x => η x^((k : ℝ)-p/(1-a))*g x^(p/(1-a))) μ) :
    Integrable (fun x => (1+u x)^a*η x^((k : ℝ)-p)*g x^p) μ := by
  have hbase0 : ∀ᵐ x ∂μ, 0 ≤ (1+u x)*η x^k := by
    filter_upwards [hu, hη] with x hux hηx
    exact mul_nonneg (by linarith) (pow_nonneg hηx _)
  have hres0 : ∀ᵐ x ∂μ, 0 ≤ η x^((k : ℝ)-p/(1-a))*g x^(p/(1-a)) := by
    filter_upwards [hη, hg] with x hηx hgx
    exact mul_nonneg (Real.rpow_nonneg hηx _) (Real.rpow_nonneg hgx _)
  apply (PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_rpow_mul_rpow ha ha1 hbase0 hres0 hbase hres).congr
  filter_upwards [hu, hη, hg] with x hux hηx hgx
  exact (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoff_holder_factorization hp ha ha1 hηx hux hgx hk hkp).symm

/-- Pointwise finite bound for the exact Holder residual, including exponent zero. -/
private theorem cutoff_residual_le {η g K q r : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hg0 : 0 ≤ g) (hgK : g ≤ K) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    η^r*g^q ≤ K^q := by
  have hηpow : η^r ≤ 1 := Real.rpow_le_one hη0 hη1 hr
  calc
    η^r*g^q ≤ 1*K^q := mul_le_mul hηpow (Real.rpow_le_rpow hg0 hgK hq)
      (Real.rpow_nonneg hg0 _) zero_le_one
    _ = _ := one_mul _

/-- The residual is actually integrable on a finite measure space; no residual
integrability premise is needed when the cutoff and its gradient are bounded. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_residual [IsFiniteMeasure μ] {η g : X → ℝ} {K q r : ℝ}
    (hηm : AEMeasurable η μ) (hgm : AEMeasurable g μ)
    (hη : ∀ᵐ x ∂μ, η x ∈ Icc 0 1) (hg : ∀ᵐ x ∂μ, g x ∈ Icc 0 K)
    (hq : 0 ≤ q) (hr : 0 ≤ r) : Integrable (fun x => η x^r*g x^q) μ := by
  apply (integrable_const (K^q)).mono'
    ((hηm.pow_const r).mul (hgm.pow_const q)).aestronglyMeasurable
  filter_upwards [hη, hg] with x hηx hgx
  change ‖η x^r*g x^q‖ ≤ K^q
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hηx.1 _) (Real.rpow_nonneg hgx.1 _))]
  exact Wiener.LocalEnergy.Entropy.cutoff_residual_le hηx.1 hηx.2 hgx.1 hgx.2 hq hr

private theorem integral_cutoff_residual_le [IsFiniteMeasure μ] {η g : X → ℝ} {K q r : ℝ}
    (hη : ∀ᵐ x ∂μ, η x ∈ Icc 0 1) (hg : ∀ᵐ x ∂μ, g x ∈ Icc 0 K)
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (∫ x, η x^r*g x^q ∂μ) ≤ K^q*μ.real univ := by
  apply (le_abs_self _).trans
  exact norm_integral_le_of_norm_le_const (by
    filter_upwards [hη, hg] with x hηx hgx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hηx.1 _) (Real.rpow_nonneg hgx.1 _))]
    exact cutoff_residual_le hηx.1 hηx.2 hgx.1 hgx.2 hq hr)

/-- Actual integrability of the weighted mass base. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_base [IsFiniteMeasure μ] {u η : X → ℝ} {k : ℕ}
    (hui : Integrable u μ) (hηm : AEMeasurable η μ)
    (hη : ∀ᵐ x ∂μ, η x ∈ Icc 0 1) :
    Integrable (fun x => (1+u x)*η x^k) μ := by
  apply ((integrable_const (1 : ℝ)).add hui).mul_bdd (hηm.pow_const k).aestronglyMeasurable
  filter_upwards [hη] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

/-- Bounded cutoffs and gradients give actual integrability of the original error. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_error_of_bounded [IsFiniteMeasure μ] {u η g : X → ℝ}
    {p a K : ℝ} {k : ℕ}
    (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1)
    (hk : p/(1-a) ≤ (k : ℝ)) (hkp : p < (k : ℝ))
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hui : Integrable u μ)
    (hηm : AEMeasurable η μ) (hgm : AEMeasurable g μ)
    (hη : ∀ᵐ x ∂μ, η x ∈ Icc 0 1) (hg : ∀ᵐ x ∂μ, g x ∈ Icc 0 K) :
    Integrable (fun x => (1+u x)^a*η x^((k : ℝ)-p)*g x^p) μ :=
  PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_error hp ha ha1 hk hkp hu
    (hη.mono (fun _ hx => hx.1)) (hg.mono (fun _ hx => hx.1))
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_base hui hηm hη)
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_residual hηm hgm hη hg
      (div_pos hp (sub_pos.mpr ha1)).le (sub_nonneg.mpr hk))

/-- Entropy Holder reduction with its finite geometric residual constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_cutoff_error_le_volume [IsFiniteMeasure μ] {u η g : X → ℝ}
    {p a K : ℝ} {k : ℕ}
    (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1)
    (hk : p/(1-a) ≤ (k : ℝ)) (hkp : p < (k : ℝ))
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hui : Integrable u μ)
    (hηm : AEMeasurable η μ) (hgm : AEMeasurable g μ)
    (hη : ∀ᵐ x ∂μ, η x ∈ Icc 0 1) (hg : ∀ᵐ x ∂μ, g x ∈ Icc 0 K) :
    (∫ x, (1+u x)^a*η x^((k : ℝ)-p)*g x^p ∂μ) ≤
      (∫ x, (1+u x)*η x^k ∂μ)^a * (K^(p/(1-a))*μ.real univ)^(1-a) := by
  have hq : 0 ≤ p/(1-a) := (div_pos hp (sub_pos.mpr ha1)).le
  have hr : 0 ≤ (k : ℝ)-p/(1-a) := sub_nonneg.mpr hk
  have hη0 : ∀ᵐ x ∂μ, 0 ≤ η x := hη.mono (fun _ hx => hx.1)
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ g x := hg.mono (fun _ hx => hx.1)
  have hbase := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_base (k := k) hui hηm hη
  have hres := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_residual hηm hgm hη hg hq hr
  have hfirst := Wiener.LocalEnergy.Entropy.integral_cutoff_error_le hp ha ha1 hk hkp hu hη0 hg0 hbase hres
  apply hfirst.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (integral_nonneg_of_ae (by
    filter_upwards [hu, hη] with x hux hηx
    exact mul_nonneg (by linarith) (pow_nonneg hηx.1 _))) _)
  apply Real.rpow_le_rpow (integral_nonneg_of_ae (by
    filter_upwards [hη, hg] with x hηx hgx
    exact mul_nonneg (Real.rpow_nonneg hηx.1 _) (Real.rpow_nonneg hgx.1 _)))
    (Wiener.LocalEnergy.Entropy.integral_cutoff_residual_le hη hg hq hr) (sub_pos.mpr ha1).le

end Wiener.LocalEnergy.Entropy
end
