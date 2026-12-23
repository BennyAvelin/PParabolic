/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelMeasure

/-! Hölder and zero-trace interpolation for a nonnegative level truncation (proof of `lem:difference-smoothing`). -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.Necessity

/-- For a nonnegative zero-trace function `f` with `∫ f ≤ F`,
`(∫ f²)^(1 + λ/n) ≤ C F^((λ+p)/n) ∫ |∇f|^p` with `C = C(n, p)` independent of the domain, by Hölder's
inequality and `lem:interpolation`; the interpolation step of the proof of `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_level_mass_interpolation_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n),
      (∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        f =ᵐ[volume.restrict D] w.toFun ∧
        g =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (w.grad x)) →
      (∀ᵐ x ∂volume.restrict D, 0 ≤ f x) →
      ∀ F : ℝ, 0 ≤ F →
      (∫⁻ x in D, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal F →
      Integrable (fun x => (f x)^2) (volume.restrict D) ∧
      (∫ x in D, (f x)^2)^(1+((n:ℝ)*(p.val-2)+p.val)/(n:ℝ)) ≤
        C*F^((((n:ℝ)*(p.val-2)+p.val)+p.val)/(n:ℝ))*∫ x in D, ‖g x‖^p.val := by
  obtain ⟨C, hC, hInterp⟩ :=
    PParabolic.Boundary.Internal.Necessity.exists_zeroTrace_mass_parabolic_constant_allDomains hn p
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  rintro D hD f g ⟨w, hwf, hwg⟩ hf F hF hmass
  let μ := volume.restrict D
  let r := p.val + p.val / (n : ℝ)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpn : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hn_pos.le
  have hr : 2 < r := by dsimp [r]; linarith only [hp, hpn]
  have hr_nonneg : 0 ≤ r := zero_le_two.trans hr.le
  have hf_meas : AEStronglyMeasurable f μ :=
    w.memLp.aestronglyMeasurable.congr hwf.symm
  have hg_mem : MemLp g p.q μ :=
    MemLp.ae_eq hwg.symm (MemLp.of_eval_piLp fun i => w.gradMemLp i)
  have hg_int : Integrable (fun x => ‖g x‖ ^ p.val) μ := by
    rw [← p.q_toReal]
    exact hg_mem.integrable_norm_rpow (by simp [PParabolic.Exponent.q, p.pos])
      (by simp [PParabolic.Exponent.q])
  have hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ ‖g x‖ ^ p.val :=
    Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hg_moment : (∫⁻ x, ‖g x‖ₑ ^ p.val ∂μ) =
      ENNReal.ofReal (∫ x, ‖g x‖ ^ p.val ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg]
    exact lintegral_congr fun x => by
      rw [← ofReal_norm (g x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]

  -- Apply the parabolic interpolation inequality to a single spatial slice.
  have hf_mass : (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal F := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hmass
    filter_upwards [hf] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg hx]
  have hslice := hInterp D hD (Measure.dirac (0 : ℝ)) (fun _ => f) (fun _ => g)
    (ENNReal.ofReal F) ENNReal.ofReal_ne_top
    (Eventually.of_forall fun _ => ⟨w, hwf, hwg⟩)
    (by rw [lintegral_dirac, hg_moment]; exact ENNReal.ofReal_ne_top)
    (Eventually.of_forall fun _ => hf_mass)
  simp only [lintegral_dirac] at hslice
  have hf_int : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf_meas hf).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have hf_bound : (∫ x, f x ∂μ) ≤ F := by
    apply (ENNReal.ofReal_le_ofReal_iff hF).1
    rwa [ofReal_integral_eq_lintegral_ofReal hf_int hf]
  have hr_moment : (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    rw [← ofReal_norm (f x), Real.norm_of_nonneg hx,
      ENNReal.ofReal_rpow_of_nonneg hx hr_nonneg]
  have hrpow_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x ^ r :=
    hf.mono fun x hx => Real.rpow_nonneg hx _
  have hr_int : Integrable (fun x => f x ^ r) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((Real.continuous_rpow_const hr_nonneg).comp_aestronglyMeasurable hf_meas)
      hrpow_nonneg).1 (by rw [← hr_moment]; exact hslice.1.ne)
  have hg_bound : (∫ x, f x ^ r ∂μ) ≤
      (C : ℝ) * F ^ (p.val / (n : ℝ)) * (∫ x, ‖g x‖ ^ p.val ∂μ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ofReal_integral_eq_lintegral_ofReal hr_int hrpow_nonneg, ← hr_moment,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg hF hpn, ENNReal.ofReal_coe_nnreal, ← hg_moment]
    exact hslice.2

  -- Split f² into the two factors for Hölder.
  let b := r - 1
  let a := b / (r - 2)
  have hb : 1 < b := by dsimp [b]; linarith only [hr]
  have hb_pos := zero_lt_one.trans hb
  have hab : a.HolderConjugate b := by
    refine ((Real.holderConjugate_iff_eq_conjExponent hb).2 ?_).symm
    have hb_sub : b - 1 = r - 2 := by dsimp [b]; ring
    rw [hb_sub]
  have hr_sub : 0 < r - 2 := sub_pos.mpr hr
  have hφ_exp := div_nonneg hr_sub.le hb_pos.le
  have hψ_exp := div_nonneg hr_nonneg hb_pos.le
  let φ := fun x => f x ^ ((r - 2) / b)
  let ψ := fun x => f x ^ (r / b)
  have hφ_nonneg : 0 ≤ᵐ[μ] φ := hf.mono fun x hx => Real.rpow_nonneg hx _
  have hψ_nonneg : 0 ≤ᵐ[μ] ψ := hf.mono fun x hx => Real.rpow_nonneg hx _
  have hφ_pow : (fun x => φ x ^ a) =ᵐ[μ] f := by
    filter_upwards [hf] with x hx
    have hexp : (r - 2) / b * a = 1 := by
      dsimp only [a]
      field_simp [hb_pos.ne', hr_sub.ne']
    rw [show φ x = f x ^ ((r - 2) / b) from rfl, ← Real.rpow_mul hx, hexp, Real.rpow_one]
  have hψ_pow : (fun x => ψ x ^ b) =ᵐ[μ] fun x => f x ^ r := by
    filter_upwards [hf] with x hx
    rw [show ψ x = f x ^ (r / b) from rfl, ← Real.rpow_mul hx,
      div_mul_cancel₀ _ hb_pos.ne']
  have hφ_mem : MemLp φ (ENNReal.ofReal a) μ := by
    have hm := (Real.continuous_rpow_const hφ_exp).comp_aestronglyMeasurable hf_meas
    apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hab.pos).ne'
      ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hab.nonneg]
    apply hf_int.congr
    filter_upwards [hφ_nonneg, hφ_pow] with x hx hpow
    rw [Real.norm_of_nonneg hx, hpow]
  have hψ_mem : MemLp ψ (ENNReal.ofReal b) μ := by
    have hm := (Real.continuous_rpow_const hψ_exp).comp_aestronglyMeasurable hf_meas
    apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hab.symm.pos).ne'
      ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hab.symm.nonneg]
    apply hr_int.congr
    filter_upwards [hψ_nonneg, hψ_pow] with x hx hpow
    rw [Real.norm_of_nonneg hx, hpow]
  have hprod : (fun x => φ x * ψ x) =ᵐ[μ] fun x => (f x)^2 := by
    filter_upwards [hf] with x hx
    have hexp : (r - 2) / b + r / b = 2 := by
      rw [← add_div]
      apply (div_eq_iff hb_pos.ne').2
      dsimp [b]
      ring
    change f x ^ ((r - 2) / b) * f x ^ (r / b) = (f x)^2
    rw [← Real.rpow_add_of_nonneg hx hφ_exp hψ_exp, hexp, Real.rpow_two]
  let levelHolderConjugate : ENNReal.HolderConjugate (ENNReal.ofReal a) (ENNReal.ofReal b) :=
    hab.ennrealOfReal
  have hsq_int : Integrable (fun x => (f x)^2) μ :=
    (hφ_mem.integrable_mul hψ_mem).congr hprod
  refine ⟨hsq_int, ?_⟩
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hab hφ_nonneg hψ_nonneg hφ_mem hψ_mem
  rw [integral_congr_ae hprod, integral_congr_ae hφ_pow, integral_congr_ae hψ_pow] at hH
  have hI0 : 0 ≤ ∫ x, (f x)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hf0 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae hf
  have hr0 : 0 ≤ ∫ x, f x ^ r ∂μ := integral_nonneg_of_ae hrpow_nonneg
  have hraised := Real.rpow_le_rpow hI0 hH hab.symm.nonneg
  have ha_inv : 1 / a * b = r - 2 := by
    dsimp only [a]
    field_simp [hb_pos.ne', hr_sub.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hf0 _) (Real.rpow_nonneg hr0 _),
    ← Real.rpow_mul hf0, ← Real.rpow_mul hr0, ha_inv,
    div_mul_cancel₀ _ hab.symm.pos.ne', Real.rpow_one] at hraised
  have hb_eq : 1 + ((n : ℝ) * (p.val - 2) + p.val) / (n : ℝ) = b := by
    dsimp [b, r]
    field_simp
    ring
  have hF_exp : (((n : ℝ) * (p.val - 2) + p.val) + p.val) / (n : ℝ) =
      (r - 2) + p.val / (n : ℝ) := by
    dsimp [r]
    field_simp
    ring
  rw [hb_eq, hF_exp, Real.rpow_add_of_nonneg hF hr_sub.le hpn]
  calc
    _ ≤ (∫ x, f x ∂μ) ^ (r - 2) * (∫ x, f x ^ r ∂μ) := hraised
    _ ≤ F ^ (r - 2) *
        ((C : ℝ) * F ^ (p.val / (n : ℝ)) * (∫ x, ‖g x‖ ^ p.val ∂μ)) :=
      mul_le_mul (Real.rpow_le_rpow hf0 hf_bound hr_sub.le) hg_bound hr0
        (Real.rpow_nonneg hF _)
    _ = _ := by ring

end Wiener.Necessity
