/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundCoreDensity
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.NormPow

/-! The Euclidean Sobolev and mass interpolation inequalities used in `lem:interpolation`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace PParabolic.Coefficient.Internal

/-- The real integral form of the finite `Lʳ` norms in the Sobolev estimate. -/
private theorem toReal_eLpNorm_eq_integral {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Space n → E} {r : ℝ≥0} (hr : 0 < r) (hf : MemLp f (r : ℝ≥0∞) volume) :
    (eLpNorm f (r : ℝ≥0∞) volume).toReal = (∫ x, ‖f x‖ ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hr.ne') ENNReal.coe_ne_top,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (f x)) _) _), one_div]

/-- The first-order Euclidean Sobolev inequality,
including the endpoint `q = 1`. -/
theorem euclideanFirstOrderSobolev {n : ℕ} (hn : 2 ≤ n) (q : ℝ) (hq : 1 ≤ q) (hqn : q < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space n → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, |u x| ^ ((n : ℝ) * q / ((n : ℝ) - q))) ^ (((n : ℝ) - q) / ((n : ℝ) * q)) ≤
        C * (∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ q) ^ (1 / q) := by
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  let s := (n : ℝ) * q / ((n : ℝ) - q)
  have hs₀ : 0 < s := div_pos (mul_pos hnR hq₀) (sub_pos.mpr hqn)
  have hs_inv : 1 / s = ((n : ℝ) - q) / ((n : ℝ) * q) := by
    simp only [s, one_div, inv_div]
  let qNN : ℝ≥0 := ⟨q, hq₀.le⟩
  let sNN : ℝ≥0 := ⟨s, hs₀.le⟩
  have hqNN : 1 ≤ qNN := hq
  have hqNN_real : (qNN : ℝ) = q := rfl
  have hsNN_real : (sNN : ℝ) = s := rfl
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hnrank : 0 < Module.finrank ℝ (Space n) := by rwa [hdim]
  have hs_rel : (sNN : ℝ)⁻¹ = (qNN : ℝ)⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    change s⁻¹ = q⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹
    rw [hdim]
    dsimp [s]
    field_simp [hnR.ne', hq₀.ne']
  let D : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) q * n
  refine ⟨(D : ℝ) + 1, by positivity, ?_⟩
  intro u hu hcu
  let g := FunctionSpaces.smoothSpatialGradient u
  have hg : MemLp g (qNN : ℝ≥0∞) volume := by
    apply MemLp.of_eval_piLp
    intro i
    have hc : Continuous (fun x => fderiv ℝ u x (FunctionSpaces.Internal.basisVec i)) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (hcu.fderiv_apply (𝕜 := ℝ) _)
  have hu_mem : MemLp u (sNN : ℝ≥0∞) volume := hu.continuous.memLp_of_hasCompactSupport hcu
  have hpoint : ∀ᵐ x ∂volume, ‖fderiv ℝ u x‖₊ ≤ (n : ℝ≥0) * ‖g x‖₊ :=
    Filter.Eventually.of_forall fun x => by
      exact_mod_cast FunctionSpaces.Internal.norm_fderiv_le_dim_mul_norm_smooth_spatial_gradient u x
  have hgradient : eLpNorm (fderiv ℝ u) qNN volume ≤ (n : ℝ≥0∞) * eLpNorm g qNN volume := by
    simpa only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast] using
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hpoint qNN
  have hSob : eLpNorm u sNN volume ≤ (D : ℝ≥0∞) * eLpNorm g qNN volume := by
    calc
      eLpNorm u sNN volume ≤ _ :=
        eLpNorm_le_eLpNorm_fderiv_of_eq volume hu hcu hqNN hnrank hs_rel
      _ ≤ _ := mul_le_mul' le_rfl hgradient
      _ = _ := by simp only [D, hqNN_real, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.eLpNorm_ne_top) hSob
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm_eq_integral hs₀ hu_mem,
    toReal_eLpNorm_eq_integral hq₀ hg, hsNN_real, hqNN_real] at hreal
  simp only [Real.norm_eq_abs] at hreal
  rw [← hs_inv]
  exact hreal.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (g x)) _) _))

/-- Hölder in terms of positive weights whose sum is one. -/
private theorem integral_mul_rpow_le {n : ℕ} {f g : Space n → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hf : Continuous f) (hg : Continuous g) (hcf : HasCompactSupport f)
    (hcg : HasCompactSupport g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x, f x ^ a * g x ^ b) ≤ (∫ x, f x) ^ a * (∫ x, g x) ^ b := by
  have hf_mem : MemLp (fun x => f x ^ a) (ENNReal.ofReal a⁻¹) volume :=
    (hf.rpow_const (fun _ => Or.inr ha.le)).memLp_of_hasCompactSupport
      (hcf.comp_left (g := fun t : ℝ => t ^ a) (Real.zero_rpow ha.ne'))
  have hg_mem : MemLp (fun x => g x ^ b) (ENNReal.ofReal b⁻¹) volume :=
    (hg.rpow_const (fun _ => Or.inr hb.le)).memLp_of_hasCompactSupport
      (hcg.comp_left (g := fun t : ℝ => t ^ b) (Real.zero_rpow hb.ne'))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.inv_inv ha hb hab)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf₀ x) a)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hg₀ x) b) hf_mem hg_mem
  simp_rw [← Real.rpow_mul (hf₀ _), ← Real.rpow_mul (hg₀ _),
    mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', Real.rpow_one, one_div, inv_inv] at h
  exact h

private theorem abs_rpow_hasCompactSupport {n : ℕ} {u : Space n → ℝ} {r : ℝ}
    (hc : HasCompactSupport u) (hr : 0 < r) : HasCompactSupport (fun x => |u x| ^ r) :=
  hc.comp_left (g := fun t : ℝ => |t| ^ r) (by rw [abs_zero, Real.zero_rpow hr.ne'])

/-- Hölder interpolation between mass and the subcritical Sobolev exponent. -/
theorem massInterpolationSubcritical {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp₂ : 2 < p.val) (hpn : p.val < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space n → ℝ) (_hu : ContDiff ℝ (⊤ : ℕ∞) u)
      (_hc : HasCompactSupport u),
      let pstar := (n : ℝ) * p.val / ((n : ℝ) - p.val)
      (∫ x, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
        (∫ x, |u x| ^ pstar) ^ (p.val / pstar) * (∫ x, |u x|) ^ (p.val / (n : ℝ)) ∧
      (∫ x, |u x| ^ pstar) ^ (p.val / pstar) * (∫ x, |u x|) ^ (p.val / (n : ℝ)) ≤
        C * (∫ x, |u x|) ^ (p.val / (n : ℝ)) *
          (∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ p.val) := by
  have hp : 0 < p.val := by linarith
  have hnR : 0 < (n : ℝ) := hp.trans hpn
  let pstar := (n : ℝ) * p.val / ((n : ℝ) - p.val)
  have hstar : 0 < pstar := div_pos (mul_pos hnR hp) (sub_pos.mpr hpn)
  obtain ⟨K, hK, hSob⟩ := euclideanFirstOrderSobolev hn p.val (by linarith) hpn
  refine ⟨K ^ p.val, Real.rpow_pos_of_pos hK _, ?_⟩
  intro u hu hc
  change (∫ x, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
      (∫ x, |u x| ^ pstar) ^ (p.val / pstar) * (∫ x, |u x|) ^ (p.val / (n : ℝ)) ∧ _
  constructor
  · have hweights : p.val / pstar + p.val / (n : ℝ) = 1 := by
      dsimp [pstar]
      field_simp [hnR.ne', hp.ne', (sub_pos.mpr hpn).ne']
      ring
    have h := integral_mul_rpow_le (div_pos hp hstar) (div_pos hp hnR) hweights
      (hu.continuous.abs.rpow_const fun _ => Or.inr hstar.le) hu.continuous.abs
      (abs_rpow_hasCompactSupport hc hstar) (hc.comp_left abs_zero)
      (fun x => Real.rpow_nonneg (abs_nonneg (u x)) _) (fun x => abs_nonneg (u x))
    calc
      _ = ∫ x, (|u x| ^ pstar) ^ (p.val / pstar) * |u x| ^ (p.val / (n : ℝ)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hstar.ne',
            ← Real.rpow_add' (abs_nonneg _) (by positivity)]
          congr 1
          ring
      _ ≤ _ := h
  · have h := hSob u (hu.of_le (by norm_num)) hc
    let A := ∫ x, |u x| ^ pstar
    let G := ∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ p.val
    let M := (∫ x, |u x|) ^ (p.val / (n : ℝ))
    have hA : 0 ≤ A := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) _
    have hG : 0 ≤ G := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have hexp : ((n : ℝ) - p.val) / ((n : ℝ) * p.val) = 1 / pstar := by
      simp only [pstar, one_div, inv_div]
    change A ^ (((n : ℝ) - p.val) / ((n : ℝ) * p.val)) ≤ K * G ^ (1 / p.val) at h
    rw [hexp] at h
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h hp.le
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hG _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hG, one_div_mul_cancel hp.ne',
      Real.rpow_one, div_mul_eq_mul_div, one_mul] at hpow
    change A ^ (p.val / pstar) * M ≤ K ^ p.val * M * G
    calc
      _ ≤ (K ^ p.val * G) * M := mul_le_mul_of_nonneg_right hpow
        (Real.rpow_nonneg (integral_nonneg fun x => abs_nonneg (u x)) _)
      _ = _ := by ring

open FunctionSpaces

/-- The absolute power has the expected Euclidean gradient norm also at zeros of the test
function, since the power is strictly greater than one. -/
private theorem norm_smooth_spatial_gradient_abs_rpow {n : ℕ} {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) {α : ℝ} (hα : 1 < α) (x : Space n) :
    ‖smoothSpatialGradient (fun y => |u y| ^ α) x‖ =
      α * |u x| ^ (α - 1) * ‖smoothSpatialGradient u x‖ := by
  let c := α * |u x| ^ (α - 2) * u x
  have hd := (hasDerivAt_abs_rpow (u x) hα).comp_hasFDerivAt x
    ((hu.differentiable one_ne_zero x).hasFDerivAt)
  have hg : smoothSpatialGradient (fun y => |u y| ^ α) x =
      c • smoothSpatialGradient u x := by
    apply PiLp.ext
    intro i
    change fderiv ℝ ((fun t : ℝ => |t| ^ α) ∘ u) x (FunctionSpaces.Internal.basisVec i) =
      c * fderiv ℝ u x (FunctionSpaces.Internal.basisVec i)
    rw [hd.fderiv]
    rfl
  rw [hg, norm_smul, Real.norm_eq_abs]
  have hα₀ : 0 ≤ α := by linarith
  have hexp : α - 2 + 1 = α - 1 := by ring
  rw [show |c| = α * |u x| ^ (α - 1) by
    dsimp [c]
    rw [abs_mul, abs_mul, abs_of_nonneg hα₀, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      mul_assoc, ← Real.rpow_add_one' (abs_nonneg _) (by linarith), hexp]]

/-- Mass interpolation at and above the dimension, using the endpoint Sobolev inequality
on the absolute power and two applications of Hölder. -/
theorem massInterpolationPower {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp₂ : 2 < p.val) (hnp : n ≤ p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space n → ℝ) (_hu : ContDiff ℝ (⊤ : ℕ∞) u)
      (_hc : HasCompactSupport u),
      let s := p.val * (1 + 1 / (n : ℝ))
      let α := ((n : ℝ) - 1) * s / (n : ℝ)
      (∫ x, |u x| ^ s) ^ (α / s) ≤
        C * α * (∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ p.val) ^ (1 / p.val) *
          (∫ x, |u x| ^ s) ^ ((α - s / p.val) / s) * (∫ x, |u x|) ^ (1 / (n : ℝ)) ∧
      (∫ x, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
        C * (∫ x, |u x|) ^ (p.val / (n : ℝ)) *
          (∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ p.val) := by
  have hn₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 < (n : ℝ) := by linarith
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hp : 0 < p.val := by linarith
  let s := p.val * (1 + 1 / (n : ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  let α := ((n : ℝ) - 1) * s / (n : ℝ)
  let β := α - s / p.val
  have hsn : (n : ℝ) < s := (show (n : ℝ) ≤ p.val from hnp).trans_lt (by
    dsimp [s]
    rw [mul_add, mul_one]
    exact lt_add_of_pos_right _ (by positivity))
  have hα : 1 < α := by
    dsimp [α]
    apply (lt_div_iff₀ hn₀).2
    rw [one_mul]
    exact hsn.trans_le (le_mul_of_one_le_left hs.le (show 1 ≤ (n : ℝ) - 1 by linarith))
  have hβ : 0 < β := by
    apply sub_pos.mpr
    calc
      s / p.val < s / 2 := div_lt_div_of_pos_left hs (by norm_num) hp₂
      _ ≤ α := by
        dsimp [α]
        apply (le_div_iff₀ hn₀).2
        nlinarith only [mul_nonneg (sub_nonneg.mpr hn₂) hs.le]
  have hsplit : α - 1 = β + 1 / (n : ℝ) := by
    have h : s / p.val = 1 + 1 / (n : ℝ) := by
      dsimp [s]
      exact mul_div_cancel_left₀ _ hp.ne'
    dsimp [β]
    linarith only [h]
  let d := 1 - 1 / p.val
  have hweights : β / s + 1 / (n : ℝ) = d := by
    dsimp [β, α, d]
    field_simp [hs.ne', hn₀.ne', hp.ne']
    ring
  have hd : 0 < d := hweights ▸ add_pos (div_pos hβ hs) (by positivity)
  have hd_weights : 1 / p.val + d = 1 := by dsimp [d]; ring
  obtain ⟨K, hK, hSob⟩ := euclideanFirstOrderSobolev hn 1 le_rfl hn₁
  let C := max K ((K * α) ^ p.val)
  refine ⟨C, hK.trans_le (le_max_left _ _), ?_⟩
  intro u hu hc
  let g := smoothSpatialGradient u
  let v : Space n → ℝ := fun x => |u x| ^ α
  let A := ∫ x, |u x| ^ s
  let M := ∫ x, |u x|
  let G := ∫ x, ‖g x‖ ^ p.val
  have hA : 0 ≤ A := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) _
  have hM : 0 ≤ M := integral_nonneg fun x => abs_nonneg (u x)
  have hG : 0 ≤ G := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (g x)) _
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have huabs : Continuous (fun x => |u x|) := hu.continuous.abs
  have hv : ContDiff ℝ 1 v := by
    simpa only [v, Function.comp_def, Real.norm_eq_abs] using
      (contDiff_norm_rpow (E := ℝ) hα).comp hu₁
  have hcv : HasCompactSupport v := abs_rpow_hasCompactSupport hc (by linarith)
  have hSob_power : A ^ (α / s) ≤
      K * α * (∫ x, ‖g x‖ * |u x| ^ (α - 1)) := by
    have h := hSob v hv hcv
    have hscale : α * ((n : ℝ) / ((n : ℝ) - 1)) = s := by
      dsimp [α]
      field_simp [hn₀.ne', (sub_pos.mpr hn₁).ne']
    have hinv : ((n : ℝ) - 1) / (n : ℝ) = α / s := by
      dsimp [α]
      field_simp [hn₀.ne', hs.ne']
    simp only [mul_one, div_one, Real.rpow_one] at h
    rw [hinv] at h
    have hleft : (∫ x, |v x| ^ ((n : ℝ) / ((n : ℝ) - 1))) = A := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp [v, A]
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
          hscale]
    rw [hleft] at h
    refine h.trans_eq ?_
    rw [mul_assoc, ← integral_const_mul α]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [show ‖smoothSpatialGradient v x‖ = _ from norm_smooth_spatial_gradient_abs_rpow hu₁ hα x]
      change α * |u x| ^ (α - 1) * ‖g x‖ = α * (‖g x‖ * |u x| ^ (α - 1))
      ring
  let r := (α - 1) / d
  have hr : 0 < r := div_pos (sub_pos.mpr hα) hd
  have hinner : (∫ x, |u x| ^ r) ≤ A ^ (β / s / d) * M ^ (1 / (n : ℝ) / d) := by
    have hw : β / s / d + 1 / (n : ℝ) / d = 1 := by
      rw [← add_div, hweights, div_self hd.ne']
    have he : s * (β / s / d) + 1 / (n : ℝ) / d = r := by
      rw [← mul_div_assoc, mul_div_cancel₀ _ hs.ne', ← add_div, ← hsplit]
    calc
      _ = ∫ x, (|u x| ^ s) ^ (β / s / d) * |u x| ^ (1 / (n : ℝ) / d) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _) (he ▸ hr.ne'), he]
      _ ≤ _ := integral_mul_rpow_le (by positivity) (by positivity) hw
        (huabs.rpow_const (fun _ => Or.inr hs.le)) huabs
        (abs_rpow_hasCompactSupport hc hs) (hc.comp_left abs_zero)
        (fun x => Real.rpow_nonneg (abs_nonneg (u x)) _) (fun x => abs_nonneg (u x))
  have houter : (∫ x, ‖g x‖ * |u x| ^ (α - 1)) ≤
      G ^ (1 / p.val) * (∫ x, |u x| ^ r) ^ d := by
    have hconj := Real.HolderConjugate.inv_inv (one_div_pos.mpr hp) hd hd_weights
    rw [one_div, inv_inv] at hconj
    have hg_mem : MemLp (fun x => ‖g x‖) (ENNReal.ofReal p.val) volume := by
      simpa only [Measure.restrict_univ, Exponent.q] using
        (FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := Set.univ) hu hc).norm
    have hu_mem : MemLp (fun x => |u x| ^ (α - 1)) (ENNReal.ofReal d⁻¹) volume :=
      (huabs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hα.le))).memLp_of_hasCompactSupport
        (abs_rpow_hasCompactSupport hc (sub_pos.mpr hα))
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Filter.Eventually.of_forall fun x => norm_nonneg (g x))
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (u x)) _)
      hg_mem hu_mem
    simpa only [r, one_div, inv_inv, ← Real.rpow_mul (abs_nonneg _), div_eq_mul_inv, one_mul]
      using h
  have hinner_pow := Real.rpow_le_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) r) hinner hd.le
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hA, ← Real.rpow_mul hM, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne'] at hinner_pow
  have hchain : A ^ (α / s) ≤ K * α * G ^ (1 / p.val) * A ^ (β / s) * M ^ (1 / (n : ℝ)) := by
    calc
      _ ≤ K * α * (∫ x, ‖g x‖ * |u x| ^ (α - 1)) := hSob_power
      _ ≤ K * α * (G ^ (1 / p.val) * (A ^ (β / s) * M ^ (1 / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (houter.trans (mul_le_mul_of_nonneg_left hinner_pow
          (Real.rpow_nonneg hG _))) (by positivity)
      _ = _ := by ring
  change A ^ (α / s) ≤ C * α * G ^ (1 / p.val) * A ^ (β / s) * M ^ (1 / (n : ℝ)) ∧
    A ≤ C * M ^ (p.val / (n : ℝ)) * G
  constructor
  · exact hchain.trans (by gcongr; exact le_max_left _ _)
  · by_cases hA₀ : A = 0
    · rw [hA₀]
      positivity
    have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA₀)
    have hαs : α / s = 1 / p.val + β / s := by
      dsimp [β]
      field_simp [hs.ne', hp.ne']
      ring
    rw [hαs, Real.rpow_add hAp] at hchain
    have hcancel : A ^ (1 / p.val) ≤ K * α * G ^ (1 / p.val) * M ^ (1 / (n : ℝ)) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hAp (β / s))
      calc
        _ ≤ _ := hchain
        _ = _ := by ring
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hcancel hp.le
    rw [Real.mul_rpow (by positivity : 0 ≤ K * α * G ^ (1 / p.val)) (Real.rpow_nonneg hM _),
      Real.mul_rpow (by positivity : 0 ≤ K * α) (Real.rpow_nonneg hG _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hG, ← Real.rpow_mul hM,
      one_div_mul_cancel hp.ne', one_div_mul_eq_div] at hpow
    simp only [Real.rpow_one] at hpow
    calc
      _ ≤ (K * α) ^ p.val * G * M ^ (p.val / (n : ℝ)) := hpow
      _ = (K * α) ^ p.val * M ^ (p.val / (n : ℝ)) * G := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

open Filter
open scoped Topology

private theorem lintegral_enorm_rpow_eq_eLpNorm_rpow {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (f : X → E) {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) = eLpNorm f (ENNReal.ofReal r) μ ^ r := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_one]

private theorem lintegral_enorm_rpow_eq_ofReal_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {r : ℝ} (hr : 0 ≤ r)
    (hf : Integrable (fun x => ‖f x‖ ^ r) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ r ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) r)]
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]

private theorem tendsto_eLpNorm_of_sub {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : ℕ → X → E} {g : X → E} (hf : ∀ k, MemLp (f k) q μ) (hg : MemLp g q μ)
    (h : Tendsto (fun k => eLpNorm (fun x => f k x - g x) q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) q μ) atTop (𝓝 (eLpNorm g q μ)) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  simpa only [Lp.enorm_toLp] using ht.enorm

private theorem support_smooth_spatial_gradient_subset {n : ℕ} (f : Space n → ℝ) :
    Function.support (smoothSpatialGradient f) ⊆ tsupport f := by
  intro x hx
  apply support_fderiv_subset ℝ
  intro h
  have hh : fderiv ℝ f x = 0 := h
  apply hx
  ext i
  change fderiv ℝ f x (FunctionSpaces.Internal.basisVec i) = 0
  rw [hh, zero_apply]

/-- The spatial mass interpolation inequality passes to zero-trace functions by
simultaneous approximation in mass and Sobolev energy. -/
theorem massInterpolationZeroTrace {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp₂ : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Space n)), IsOpen D →
      ∀ (u : Space n → ℝ) (G : Space n → HilbertVec n),
      PParabolic.MemSobolevZero p D u G →
      (∫⁻ x in D, ‖u x‖ₑ) ≠ ⊤ →
      IntegrableOn (fun x => |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) D ∧
      (∫ x in D, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
        C * (∫ x in D, |u x|) ^ (p.val / (n : ℝ)) * (∫ x in D, ‖G x‖ ^ p.val) := by
  let s := p.val * (1 + 1 / (n : ℝ))
  let a := p.val / (n : ℝ)
  have hs : 0 < s := by dsimp [s]; have := p.pos; positivity
  have ha : 0 ≤ a := div_nonneg p.pos.le (Nat.cast_nonneg n)
  have hsmooth : ∃ C : ℝ, 0 < C ∧ ∀ (f : Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, |f x| ^ s) ≤ C * (∫ x, |f x|) ^ a * (∫ x, ‖smoothSpatialGradient f x‖ ^ p.val) := by
    by_cases hpn : p.val < (n : ℝ)
    · obtain ⟨C, hC, h⟩ := massInterpolationSubcritical hn p hp₂ hpn
      exact ⟨C, hC, fun f hf hc => (h f hf hc).1.trans (h f hf hc).2⟩
    · obtain ⟨C, hC, h⟩ := massInterpolationPower hn p hp₂ (le_of_not_gt hpn)
      exact ⟨C, hC, fun f hf hc => (h f hf hc).2⟩
  obtain ⟨C, hC, h⟩ := hsmooth
  refine ⟨C, hC, ?_⟩
  intro D hD u G htr hmass
  obtain ⟨w, hu, hg⟩ := htr
  let μ : Measure (Space n) := volume.restrict D
  have huLp : MemLp u p.q μ := (memLp_congr_ae hu).mpr w.memLp
  have hG : MemLp G p.q μ := (memLp_congr_ae hg).mpr (W10pFunction.Internal.memLp_grad p w)
  have hu₁ : MemLp u 1 μ :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (by
      rw [eLpNorm_one_eq_lintegral_eNorm huLp.aestronglyMeasurable]
      exact hmass.lt_top)
  have hw₁ : MemLp w.toFun (ENNReal.ofReal 1) μ := by
    rw [ENNReal.ofReal_one]
    exact (memLp_congr_ae hu).mp hu₁
  obtain ⟨φ, hφ, hval, hmassφ, hgrad⟩ :=
    FunctionSpaces.Internal.exists_supportedSmooth_simultaneous_lowerMoment_approximation
      p hD w 1 le_rfl p.one_lt.le hw₁
  let g := fun k => smoothSpatialGradient (φ k)
  have hφ₁ (k : ℕ) : MemLp (φ k) 1 μ :=
    ((hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2.1).restrict D
  have hgLp (k : ℕ) : MemLp (g k) p.q μ :=
    FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hφ k).1 (hφ k).2.1
  have hval' : Tendsto (fun k => eLpNorm (fun x => φ k x - u x) p.q μ) atTop (𝓝 0) := by
    refine hval.congr fun k => eLpNorm_congr_ae ?_
    exact hu.mono fun x hx => congrArg (fun t => φ k x - t) hx.symm
  have hmass' : Tendsto (fun k => eLpNorm (fun x => φ k x - u x) 1 μ) atTop (𝓝 0) := by
    rw [ENNReal.ofReal_one] at hmassφ
    refine hmassφ.congr fun k => eLpNorm_congr_ae ?_
    exact hu.mono fun x hx => congrArg (fun t => φ k x - t) hx.symm
  have hgrad' : Tendsto (fun k => eLpNorm (fun x => g k x - G x) p.q μ) atTop (𝓝 0) := by
    apply FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => (hgLp k).aestronglyMeasurable.sub hG.aestronglyMeasurable)
    intro i
    refine (hgrad i).congr fun k => eLpNorm_congr_ae ?_
    exact hg.mono fun x hx => by
      change fderiv ℝ (φ k) x (FunctionSpaces.Internal.basisVec i) - w.grad x i =
        (g k x - G x) i
      rw [hx]
      rfl
  have hmassLim : Tendsto (fun k => ∫⁻ x, ‖φ k x‖ₑ ∂μ) atTop (𝓝 (∫⁻ x, ‖u x‖ₑ ∂μ)) := by
    simpa only [eLpNorm_one_eq_lintegral_eNorm (hφ₁ _).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hu₁.aestronglyMeasurable] using
      tendsto_eLpNorm_of_sub hφ₁ hu₁ hmass'
  have hgLim : Tendsto (fun k => ∫⁻ x, ‖g k x‖ₑ ^ p.val ∂μ) atTop
      (𝓝 (∫⁻ x, ‖G x‖ₑ ^ p.val ∂μ)) := by
    simp_rw [lintegral_enorm_rpow_eq_eLpNorm_rpow _ _ p.pos (hgLp _).aestronglyMeasurable,
      lintegral_enorm_rpow_eq_eLpNorm_rpow _ _ p.pos hG.aestronglyMeasurable]
    exact (tendsto_eLpNorm_of_sub hgLp hG hgrad').ennrpow_const _
  let M := ∫⁻ x, ‖u x‖ₑ ∂μ
  let E := ∫⁻ x, ‖G x‖ₑ ^ p.val ∂μ
  have hE : E ≠ ⊤ := by
    dsimp only [E]
    rw [lintegral_enorm_rpow_eq_eLpNorm_rpow _ _ p.pos hG.aestronglyMeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg p.pos.le hG.eLpNorm_ne_top
  have hCM : ENNReal.ofReal C * M ^ a ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg ha hmass)
  have hlim : Tendsto
      (fun k => ENNReal.ofReal C * (∫⁻ x, ‖φ k x‖ₑ ∂μ) ^ a *
        (∫⁻ x, ‖g k x‖ₑ ^ p.val ∂μ)) atTop (𝓝 (ENNReal.ofReal C * M ^ a * E)) :=
    ENNReal.Tendsto.mul
      (ENNReal.Tendsto.const_mul (hmassLim.ennrpow_const a) (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr hE) hgLim (Or.inr hCM)
  have hbound (k : ℕ) : (∫⁻ x, ‖φ k x‖ₑ ^ s ∂μ) ≤
      ENNReal.ofReal C * (∫⁻ x, ‖φ k x‖ₑ ∂μ) ^ a * (∫⁻ x, ‖g k x‖ₑ ^ p.val ∂μ) := by
    have hv : Function.support (φ k) ⊆ D := (subset_tsupport _).trans (hφ k).2.2
    have hgD : Function.support (g k) ⊆ D :=
      (support_smooth_spatial_gradient_subset _).trans (hφ k).2.2
    have hsφ : Integrable (fun x => ‖φ k x‖ ^ s) volume := by
      apply ((hφ k).1.continuous.norm.rpow_const
        (fun _ => Or.inr hs.le)).integrable_of_hasCompactSupport
      simpa only [Real.norm_eq_abs] using abs_rpow_hasCompactSupport (hφ k).2.1 hs
    have hmφ : Integrable (fun x => ‖φ k x‖) volume :=
      ((hφ k).1.continuous.integrable_of_hasCompactSupport (hφ k).2.1).norm
    have heφ : Integrable (fun x => ‖g k x‖ ^ p.val) volume := by
      have hm := FunctionSpaces.Internal.memLp_smoothSpatialGradient p
        (D := Set.univ) (hφ k).1 (hφ k).2.1
      simpa only [Measure.restrict_univ, Exponent.q_toReal] using
        hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    have hreal := ENNReal.ofReal_le_ofReal (h (φ k) (hφ k).1 (hφ k).2.1)
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg
      (integral_nonneg fun x => abs_nonneg (φ k x)) a)), ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => abs_nonneg (φ k x)) ha] at hreal
    simp only [← Real.norm_eq_abs] at hreal
    rw [← lintegral_enorm_rpow_eq_ofReal_integral hs.le hsφ,
      ← lintegral_enorm_rpow_eq_ofReal_integral p.pos.le heφ] at hreal
    have hmEq : ENNReal.ofReal (∫ x, ‖φ k x‖) = ∫⁻ x, ‖φ k x‖ₑ := by
      rw [ofReal_integral_eq_lintegral_ofReal hmφ (Eventually.of_forall fun x => norm_nonneg _)]
      simp only [ofReal_norm]
    rw [hmEq] at hreal
    have hrpow {F : Type} [NormedAddCommGroup F] {w : Space n → F}
        (hw : Function.support w ⊆ D) {r : ℝ} (hr : 0 < r) :
        (∫⁻ x, ‖w x‖ₑ ^ r ∂μ) = ∫⁻ x, ‖w x‖ₑ ^ r := by
      apply setLIntegral_eq_of_support_subset
      intro x hx
      apply hw
      intro hxw
      apply hx
      simp [hxw, ENNReal.zero_rpow_of_pos hr]
    rw [hrpow hv hs, hrpow hgD p.pos]
    have hm : (∫⁻ x, ‖φ k x‖ₑ ∂μ) = ∫⁻ x, ‖φ k x‖ₑ := by
      simpa only [ENNReal.rpow_one] using hrpow hv (r := 1) zero_lt_one
    rw [hm]
    exact hreal
  have hmeas (k : ℕ) : AEStronglyMeasurable (φ k) μ := (hφ₁ k).aestronglyMeasurable
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' hval').exists_seq_tendsto_ae
  have hmoment : (∫⁻ x, ‖u x‖ₑ ^ s ∂μ) ≤ ENNReal.ofReal C * M ^ a * E := by
    calc
      _ = ∫⁻ x, liminf (fun k => ‖φ (σ k) x‖ₑ ^ s) atTop ∂μ := by
        apply lintegral_congr_ae
        exact hae.mono fun x hx => (hx.enorm.ennrpow_const s).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x, ‖φ (σ k) x‖ₑ ^ s ∂μ) atTop :=
        lintegral_liminf_le' (fun k => (hmeas (σ k)).enorm.pow_const s)
      _ ≤ liminf (fun k => ENNReal.ofReal C * (∫⁻ x, ‖φ (σ k) x‖ₑ ∂μ) ^ a *
          (∫⁻ x, ‖g (σ k) x‖ₑ ^ p.val ∂μ)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => hbound (σ k))
      _ = _ := (hlim.comp hσ.tendsto_atTop).liminf_eq
  have hfin := ENNReal.mul_ne_top hCM hE
  have huLpS : MemLp u (ENNReal.ofReal s) μ := by
    apply (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top huLp.aestronglyMeasurable).2
    rw [ENNReal.toReal_ofReal hs.le]
    exact hmoment.trans_lt hfin.lt_top
  have huS : Integrable (fun x => ‖u x‖ ^ s) μ := by
    simpa only [ENNReal.toReal_ofReal hs.le] using
      huLpS.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin hmoment
  have hmReal : M.toReal = ∫ x, ‖u x‖ ∂μ := by
    dsimp only [M]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _)
      huLp.aestronglyMeasurable.norm]
    simp only [ofReal_norm]
  have hEInt : Integrable (fun x => ‖G x‖ ^ p.val) μ := by
    simpa only [Exponent.q_toReal] using
      hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  rw [lintegral_enorm_rpow_eq_ofReal_integral hs.le huS, ENNReal.toReal_ofReal
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (u x)) s),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow,
    hmReal, show E = (∫⁻ x, ‖G x‖ₑ ^ p.val ∂μ) from rfl,
    lintegral_enorm_rpow_eq_ofReal_integral p.pos.le hEInt,
    ENNReal.toReal_ofReal (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (G x)) _)] at hreal
  simpa only [IntegrableOn, Real.norm_eq_abs, μ, s, a] using And.intro huS hreal

/-- A single spatial mass interpolation constant works for compact smooth tests and
for zero-trace functions on every open domain. -/
theorem massInterpolation {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp₂ : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (u : Space n → ℝ) (_hu : ContDiff ℝ (⊤ : ℕ∞) u) (_hc : HasCompactSupport u),
        (∫ x, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
          C * (∫ x, |u x|) ^ (p.val / (n : ℝ)) *
            (∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ p.val)) ∧
      (∀ (D : Set (Space n)), IsOpen D → ∀ (u : Space n → ℝ) (G : Space n → HilbertVec n),
        PParabolic.MemSobolevZero p D u G →
        (∫⁻ x in D, ‖u x‖ₑ) ≠ ⊤ →
        IntegrableOn (fun x => |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) D ∧
        (∫ x in D, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
          C * (∫ x in D, |u x|) ^ (p.val / (n : ℝ)) * (∫ x in D, ‖G x‖ ^ p.val)) := by
  have hsmooth : ∃ C : ℝ, 0 < C ∧ ∀ (u : Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      (∫ x, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
        C * (∫ x, |u x|) ^ (p.val / (n : ℝ)) *
          (∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ p.val) := by
    by_cases hpn : p.val < (n : ℝ)
    · obtain ⟨C, hC, h⟩ := massInterpolationSubcritical hn p hp₂ hpn
      exact ⟨C, hC, fun u hu hc => (h u hu hc).1.trans (h u hu hc).2⟩
    · obtain ⟨C, hC, h⟩ := massInterpolationPower hn p hp₂ (le_of_not_gt hpn)
      exact ⟨C, hC, fun u hu hc => (h u hu hc).2⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hsmooth
  obtain ⟨C₂, _, h₂⟩ := massInterpolationZeroTrace hn p hp₂
  have enlarge {A B C C' : ℝ} (hCC' : C ≤ C') (hA : 0 ≤ A) (hB : 0 ≤ B) :
      C * A ^ (p.val / (n : ℝ)) * B ≤ C' * A ^ (p.val / (n : ℝ)) * B :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hA _)) hB
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro u hu hc
    exact (h₁ u hu hc).trans (enlarge (le_max_left _ _)
      (integral_nonneg fun x => abs_nonneg (u x))
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _))
  · intro D hD u G htr hmass
    obtain ⟨hint, hbound⟩ := h₂ D hD u G htr hmass
    exact ⟨hint, hbound.trans (enlarge (le_max_right _ _)
      (integral_nonneg fun x => abs_nonneg (u x))
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _))⟩

end PParabolic.Coefficient.Internal
