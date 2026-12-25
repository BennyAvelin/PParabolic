module

import PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelMeasure
public import PParabolic.Capacity.Coefficient.Reference
import Mathlib.MeasureTheory.Measure.Dirac
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses

/-!
# Domain-independent mass interpolation

The slice inequality in `lem:interpolation` holds on the zero-trace carrier
and supplies the time-integrated estimate in `lem:difference-smoothing`.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PParabolic.Coefficient
variable {n : ℕ}

namespace Internal

/-- The finite-energy conversion used in `lem:interpolation`. -/
private theorem lintegral_enorm_rpow_lt_top_of_memLp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} (p : Exponent) {f : X → E}
    (hf : MemLp f p.q μ) : (∫⁻ x, ‖f x‖ₑ ^ p.val ∂μ) < ⊤ := by
  have H := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (p := p.q) (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  simpa only [Exponent.q, ENNReal.toReal_ofReal p.pos.le] using H

/-- Time integration of `lem:interpolation` on a coherent zero-lateral profile. -/
theorem exists_mass_interpolation_on_zeroLateral (hn : 2 ≤ n) (p : Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (Space n)) (hD : IsOpen D) (I : Set ℝ)
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (M : ℝ≥0∞),
      HasZeroLateralProfileOn p hD I u G →
      M ≠ ⊤ →
      (∀ᵐ t ∂volume.restrict I, (∫⁻ x in D, ‖u (x,t)‖ₑ) ≤ M) →
      (∫⁻ t in I, ∫⁻ x in D, ‖u (x,t)‖ₑ ^ (p.val + p.val / (n : ℝ))) < ⊤ ∧
      (∫⁻ t in I, ∫⁻ x in D, ‖u (x,t)‖ₑ ^ (p.val + p.val / (n : ℝ))) ≤
        (C : ℝ≥0∞) * M ^ (p.val / (n : ℝ)) * (∫⁻ t in I, ∫⁻ x in D, ‖G (x,t)‖ₑ ^ p.val) := by
  obtain ⟨C, hC, h⟩ :=
    Boundary.Internal.Necessity.exists_zeroTrace_mass_parabolic_constant_allDomains hn p
  refine ⟨C, hC, ?_⟩
  intro D hD I u G M htr hM hmass
  obtain ⟨w, hwLp, hw⟩ := htr
  have hgrad : MemLp (fun t => (w t).val.snd) p.q (volume.restrict I) :=
    hwLp.of_le (((WithLp.continuous_snd p.q _ _).comp
      continuous_subtype_val).comp_aestronglyMeasurable hwLp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => WithLp.norm_snd_le _ (w t).val)
  have heq : (∫⁻ t in I, ∫⁻ x in D, ‖G (x, t)‖ₑ ^ p.val) =
      ∫⁻ t in I, ‖(w t).val.snd‖ₑ ^ p.val := by
    apply lintegral_congr_ae
    filter_upwards [hw] with t ht
    calc
      _ = ∫⁻ x in D, ‖((w t).val.snd : Space n → HilbertVec n) x‖ₑ ^ p.val :=
        lintegral_congr_ae (ht.2.symm.mono fun _ hx =>
          congrArg (fun g : HilbertVec n => ‖g‖ₑ ^ p.val) hx)
      _ = _ := by
        have hq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
        have hqtop : p.q ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [Lp.enorm_def, eLpNorm_eq_eLpNorm' hq0 hqtop (Lp.aestronglyMeasurable _)]
        simpa only [Exponent.q, ENNReal.toReal_ofReal p.pos.le] using
          (lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := volume.restrict D)
            (f := ((w t).val.snd : Space n → HilbertVec n)) p.pos)
  have henergy := (heq.trans_lt (lintegral_enorm_rpow_lt_top_of_memLp p hgrad)).ne
  refine h D hD (volume.restrict I) (fun t x => u (x,t)) (fun t x => G (x,t))
    M hM ?_ henergy hmass
  filter_upwards [hw] with t ht
  exact (FunctionSpaces.Internal.memSobolevZero_iff p hD _ _).mpr ⟨w t, ht⟩

/-- The nonnegative extended integral version of `lem:interpolation` for zero trace. -/
theorem exists_zeroTrace_mass_interpolation (hn : 2 ≤ n) (p : Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (Space n)), IsOpen D →
      ∀ (u : Space n → ℝ) (G : Space n → HilbertVec n),
      MemSobolevZero p D u G →
      (∫⁻ x in D, ‖u x‖ₑ) ≠ ⊤ →
      (∫⁻ x in D, ‖G x‖ₑ ^ p.val) ≠ ⊤ →
      (∫⁻ x in D, ‖u x‖ₑ ^ (p.val + p.val / (n : ℝ))) < ⊤ ∧
      (∫⁻ x in D, ‖u x‖ₑ ^ (p.val + p.val / (n : ℝ))) ≤
        (C : ℝ≥0∞) * (∫⁻ x in D, ‖u x‖ₑ) ^ (p.val / (n : ℝ)) *
          (∫⁻ x in D, ‖G x‖ₑ ^ p.val) := by
  obtain ⟨C, hC, h⟩ :=
    Boundary.Internal.Necessity.exists_zeroTrace_mass_parabolic_constant_allDomains hn p
  refine ⟨C, hC, ?_⟩
  intro D hD u G htr hmass henergy
  have H := h D hD (Measure.dirac (0 : ℝ)) (fun _ => u) (fun _ => G)
    (∫⁻ x in D, ‖u x‖ₑ) hmass
    (Filter.Eventually.of_forall fun _ => htr)
    (by simpa only [lintegral_const, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] using henergy)
    (Filter.Eventually.of_forall fun _ => le_rfl)
  simpa only [lintegral_const, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] using H

end Internal

/-- The spatial inequality of `lem:interpolation` for zero trace, including integrability
of the target power. -/
theorem exists_zeroTrace_mass_interpolation_integral (hn : 2 ≤ n) (p : Exponent)
    (_hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Space n)), IsOpen D →
      ∀ (u : Space n → ℝ) (G : Space n → HilbertVec n),
      MemSobolevZero p D u G →
      (∫⁻ x in D, ‖u x‖ₑ) ≠ ⊤ →
      IntegrableOn (fun x => |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) D ∧
      (∫ x in D, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
        C * (∫ x in D, |u x|) ^ (p.val / (n : ℝ)) * (∫ x in D, ‖G x‖ ^ p.val) := by
  obtain ⟨C, hC, h⟩ := Internal.exists_zeroTrace_mass_interpolation hn p
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  intro D hD u G htr hM
  obtain ⟨z, hu, hg⟩ := htr
  have hum := z.memLp.aestronglyMeasurable.congr hu.symm
  have hgrad := (memLp_congr_ae hg).mpr (FunctionSpaces.W10pFunction.Internal.memLp_grad p z)
  have hE := (Internal.lintegral_enorm_rpow_lt_top_of_memLp p hgrad).ne
  obtain ⟨hfinite, H⟩ := h D hD u G ⟨z, hu, hg⟩ hM hE
  rw [show p.val * (1 + 1 / (n : ℝ)) = p.val + p.val / (n : ℝ) by ring]
  have hr : 0 ≤ p.val + p.val / (n : ℝ) :=
    add_nonneg p.pos.le (div_nonneg p.pos.le (Nat.cast_nonneg n))
  have hpow := (Real.continuous_rpow_const hr).comp_aestronglyMeasurable hum.norm
  refine ⟨⟨hpow, hasFiniteIntegral_iff_enorm.mpr ?_⟩, ?_⟩
  · simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr] using hfinite
  have hcoef : ((C : ℝ≥0∞) * (∫⁻ x in D, ‖u x‖ₑ) ^ (p.val / (n : ℝ)) *
      (∫⁻ x in D, ‖G x‖ₑ ^ p.val)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg p.pos.le (Nat.cast_nonneg n)) hM)) hE
  have Hreal := ENNReal.toReal_mono hcoef H
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal] at Hreal
  have hu1 : (∫ x in D, |u x|) = (∫⁻ x in D, ‖u x‖ₑ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => abs_nonneg (u x))
      hum.norm]
    simp only [Real.enorm_eq_ofReal_abs]
  have huPow : (∫ x in D, |u x| ^ (p.val + p.val / (n : ℝ))) =
      (∫⁻ x in D, ‖u x‖ₑ ^ (p.val + p.val / (n : ℝ))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (u x)) _) hpow]
    simp only [Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]
  have hgPow : (∫ x in D, ‖G x‖ ^ p.val) = (∫⁻ x in D, ‖G x‖ₑ ^ p.val).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (G x)) _)
      (Real.continuous_rpow_const p.pos.le |>.comp_aestronglyMeasurable hgrad.aestronglyMeasurable.norm)]
    simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  rw [hu1, huPow, hgPow]
  exact Hreal

/-- The compact smooth whole-space inequality of `lem:interpolation`. -/
theorem exists_smooth_mass_interpolation_integral (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      (∫ x, |u x| ^ (p.val * (1 + 1 / (n : ℝ)))) ≤
        C * (∫ x, |u x|) ^ (p.val / (n : ℝ)) *
          (∫ x, ‖FunctionSpaces.smoothSpatialGradient u x‖ ^ p.val) := by
  obtain ⟨C, hC, h⟩ := exists_zeroTrace_mass_interpolation_integral hn p hp
  refine ⟨C, hC, ?_⟩
  intro u hu hcs
  let G := FunctionSpaces.smoothSpatialGradient u
  have huv : MemLp u p.q (volume.restrict univ) :=
    (hu.continuous.memLp_of_hasCompactSupport hcs).restrict univ
  have hGv := FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := univ) hu hcs
  let z : SobolevZero p (isOpen_univ : IsOpen (univ : Set (Space n))) :=
    ⟨FunctionSpaces.Internal.supportedSmoothPair p univ u hu hcs,
      FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p isOpen_univ u hu hcs
        (subset_univ _)⟩
  have hz : MemSobolevZero p univ u G :=
    (FunctionSpaces.Internal.memSobolevZero_iff p isOpen_univ u G).2
      ⟨z, huv.coeFn_toLp, hGv.coeFn_toLp⟩
  have hM : (∫⁻ x in univ, ‖u x‖ₑ) ≠ ⊤ := by
    have hu1 := (hu.continuous.integrable_of_hasCompactSupport (μ := volume) hcs).2
    simpa only [Measure.restrict_univ] using (hasFiniteIntegral_iff_enorm.mp hu1).ne
  simpa only [Measure.restrict_univ] using (h univ isOpen_univ u G hz hM).2

end PParabolic.Coefficient
