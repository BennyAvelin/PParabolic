/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.SobolevTruncation
end Wiener.SobolevTruncation


/-! Actual global scalar Sobolev truncation. The level-set gradient is a
conclusion of smooth approximation and weak-gradient uniqueness. -/

@[expose] public section

namespace Wiener.SobolevTruncation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

/-- Smooth step: `0` for `t ≤ c+δ`, `1` for `t ≥ c+2δ`, in `[0,1]`. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep (c δ t : ℝ) : ℝ := Real.smoothTransition ((t - c) / δ - 1)

/-- One-sided smooth approximant to `(·−c)₊`, an antiderivative of `gStep`. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox (c δ t : ℝ) : ℝ := ∫ s in c..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_contDiff (c δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous (c δ : ℝ) : Continuous (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ) := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_contDiff c δ).continuous

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg (c δ t : ℝ) : 0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ t := Real.smoothTransition.nonneg _

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one (c δ t : ℝ) : PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ t ≤ 1 := Real.smoothTransition.le_one _

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero {c δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ c + δ) : PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_one hδ]; linarith

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_one {c δ t : ℝ} (hδ : 0 < δ) (ht : c + 2 * δ ≤ t) : PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable (c δ a b : ℝ) :
    IntervalIntegrable (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ) volume a b := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).intervalIntegrable a b

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt (c δ t : ℝ) : HasDerivAt (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ t) t :=
  intervalIntegral.integral_hasDerivAt_right (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable c δ c t)
    ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).stronglyMeasurableAtFilter _ _)
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).continuousAt

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox (c δ : ℝ) : deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ) = PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ := by
  funext t; exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt c δ t).deriv

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one (c δ : ℝ) : ContDiff ℝ 1 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt c δ t).differentiableAt,
    by rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox]; exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_positiveApprox_le (c δ t : ℝ) : |deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ) t| ≤ 1 := by
  rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ t)]; exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ t

/-- The pointwise derivative limit: `gStep c δₙ t → 𝟙_{t > c}` for every `t`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep {c : ℝ} {δ : ℕ → ℝ} (hδpos : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ n) t) atTop (𝓝 (if c < t then 1 else 0)) := by
  by_cases hct : c < t
  · rw [if_pos hct]
    have hev : ∀ᶠ n in atTop, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ n) t = 1 := by
      have : ∀ᶠ n in atTop, δ n < (t - c) / 2 :=
        (tendsto_order.1 hδ).2 _ (by linarith)
      filter_upwards [this] with n hn
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_one (hδpos n) (by linarith)
    exact Tendsto.congr' (hev.mono fun n hn => hn.symm) tendsto_const_nhds
  · rw [if_neg hct]
    have hev : ∀ᶠ n in atTop, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ n) t = 0 :=
      Filter.Eventually.of_forall fun n =>
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero (hδpos n) (by push Not at hct; linarith [(hδpos n).le])
    exact Tendsto.congr' (hev.mono fun n hn => hn.symm) tendsto_const_nhds

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_le (c δ t : ℝ) : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t| ≤ |t - c| := by
  rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => ?_)).trans
    (one_mul _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ s)]
  exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ s

/-- Uniform closeness of the approximant to the positive part. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le {c δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t - max (t - c) 0| ≤ 2 * δ := by
  rcases le_or_gt t c with htc | htc
  · -- `t ≤ c`: the approximant vanishes.
    have hzero : PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t = 0 := by
      rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox, ← intervalIntegral.integral_zero (a := c) (b := t) (μ := volume)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_ge htc] at hs
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ (by linarith [hs.2, (le_of_lt hδ)])
    rw [hzero, max_eq_right (by linarith), sub_zero, abs_zero]; linarith
  · -- `c < t`: split the integral at `c + 2δ`.
    rw [max_eq_left (by linarith)]
    have hle : PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t ≤ t - c := by
      rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox]
      calc ∫ s in c..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s ≤ ∫ _ in c..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_on htc.le (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable c δ c t)
              (intervalIntegrable_const) (fun s _ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ s)
        _ = t - c := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hge : t - c - 2 * δ ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t := by
      by_cases h2 : c + 2 * δ ≤ t
      · have hsplit : PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t
            = (∫ s in c..(c + 2 * δ), PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s) + ∫ s in (c + 2 * δ)..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s := by
          rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable c δ _ _) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable c δ _ _)).symm
        have htail : (∫ s in (c + 2 * δ)..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s) = t - (c + 2 * δ) := by
          rw [show (∫ s in (c + 2 * δ)..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s) = ∫ _ in (c + 2 * δ)..t, (1 : ℝ) from
            intervalIntegral.integral_congr
              (fun s hs => by
                rw [Set.uIcc_of_le h2] at hs
                exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_one hδ hs.1),
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have hhead : 0 ≤ ∫ s in c..(c + 2 * δ), PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s :=
          intervalIntegral.integral_nonneg (by linarith) (fun s _ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ s)
        rw [hsplit, htail]; linarith
      · push Not at h2
        have hpos : 0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t :=
          intervalIntegral.integral_nonneg htc.le (fun s _ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ s)
        linarith
    rw [abs_le]; constructor <;> linarith

/-- Dominated AE convergence gives strong finite-Lp convergence in the
actual target norm, including physical Euclidean vector norms. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] {μ : Measure α} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpTop : p ≠ ⊤)
    {f : ℕ → α → X} {g h : α → X}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g p μ) (hh : MemLp h p μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖h x‖)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (𝓝 0) := by
  let r : ℝ := p.toReal
  have hrpos : 0 < r := ENNReal.toReal_pos hp0 hpTop
  have hrne : 0 ≤ r := hrpos.le
  have hrpow : (p.toReal) = r := rfl
  let F : ℕ → α → ℝ≥0∞ := fun n x => ‖f n x - g x‖ₑ ^ r
  let B : α → ℝ≥0∞ := fun x => (‖h x‖ₑ + ‖g x‖ₑ) ^ r
  have hFmeas : ∀ n, AEMeasurable (F n) μ := by
    intro n
    exact (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (((hf n).sub hg.aestronglyMeasurable).enorm))
  have hHmeas : AEMeasurable (fun x => ‖h x‖ₑ ^ r) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hh.aestronglyMeasurable.enorm
  have hGmeas : AEMeasurable (fun x => ‖g x‖ₑ ^ r) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hg.aestronglyMeasurable.enorm
  have hBound : ∀ n, F n ≤ᵐ[μ] B := by
    intro n
    filter_upwards [hbound n] with x hx
    have hfx : ‖f n x‖ₑ ≤ ‖h x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    have hsub : ‖f n x - g x‖ₑ ≤ ‖h x‖ₑ + ‖g x‖ₑ :=
      (enorm_sub_le.trans (add_le_add hfx le_rfl))
    exact ENNReal.rpow_le_rpow hsub hrne
  have hhh : ∫⁻ x, ‖h x‖ₑ ^ r ∂μ ≠ ⊤ := by
    apply ne_of_lt
    simpa [r, hrpow] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpTop hh.eLpNorm_lt_top)
  have hgg : ∫⁻ x, ‖g x‖ₑ ^ r ∂μ ≠ ⊤ := by
    apply ne_of_lt
    simpa [r, hrpow] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpTop hg.eLpNorm_lt_top)
  have hBpoint : ∀ x, B x ≤ (2 : ℝ≥0∞) ^ r *
      (‖h x‖ₑ ^ r + ‖g x‖ₑ ^ r) := by
    intro x
    have hsum : ‖h x‖ₑ + ‖g x‖ₑ ≤ 2 * (‖h x‖ₑ ⊔ ‖g x‖ₑ) := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc
      B x ≤ (2 * (‖h x‖ₑ ⊔ ‖g x‖ₑ)) ^ r := ENNReal.rpow_le_rpow hsum hrne
      _ = (2 : ℝ≥0∞) ^ r * (‖h x‖ₑ ⊔ ‖g x‖ₑ) ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hrne]
      _ ≤ (2 : ℝ≥0∞) ^ r * (‖h x‖ₑ ^ r + ‖g x‖ₑ ^ r) := by
        rw [(ENNReal.strictMono_rpow_of_pos hrpos).monotone.map_max]
        gcongr
        exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
  have hBfin : ∫⁻ x, B x ∂μ ≠ ⊤ := by
    have hconst : (2 : ℝ≥0∞) ^ r ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hrne ENNReal.ofNat_ne_top).ne
    have hle : ∫⁻ x, B x ∂μ ≤ (2 : ℝ≥0∞) ^ r *
        (∫⁻ x, ‖h x‖ₑ ^ r ∂μ + ∫⁻ x, ‖g x‖ₑ ^ r ∂μ) := by
      calc
        ∫⁻ x, B x ∂μ ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ r *
            (‖h x‖ₑ ^ r + ‖g x‖ₑ ^ r) ∂μ := lintegral_mono hBpoint
        _ = (2 : ℝ≥0∞) ^ r *
            (∫⁻ x, ‖h x‖ₑ ^ r ∂μ + ∫⁻ x, ‖g x‖ₑ ^ r ∂μ) := by
          rw [lintegral_const_mul' _ _ hconst, lintegral_add_left' hHmeas]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hconst (ENNReal.add_ne_top.mpr ⟨hhh, hgg⟩)) hle
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hfg] with x hx
    have hsub : Tendsto (fun n => f n x - g x) atTop (𝓝 0) := by
      have h := hx.sub (tendsto_const_nhds (x := g x))
      simpa using h
    have hen : Tendsto (fun n => ‖f n x - g x‖ₑ) atTop (𝓝 0) := by
      have h := (continuous_enorm.tendsto (0 : X)).comp hsub
      change Tendsto (fun n => ‖f n x - g x‖ₑ) atTop (𝓝 ‖(0 : X)‖ₑ) at h
      simpa using h
    have hpow := (ENNReal.continuous_rpow_const (y := r)).tendsto 0 |>.comp hen
    change Tendsto (fun n => ‖f n x - g x‖ₑ ^ r) atTop (𝓝 ((0 : ℝ≥0∞) ^ r)) at hpow
    rw [ENNReal.zero_rpow_of_pos hrpos] at hpow
    simpa [F] using hpow
  have hlin : Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' B hFmeas hBound hBfin hFlim
  have heq : ∀ n, eLpNorm (fun x => f n x - g x) p μ =
      (∫⁻ x, F n x ∂μ) ^ (1 / r) := by
    intro n
    change eLpNorm (f n - g) p μ = _
    exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop ((hf n).sub hg.aestronglyMeasurable)
  rw [show (fun n => eLpNorm (fun x => f n x - g x) p μ) =
      fun n => (∫⁻ x, F n x ∂μ) ^ (1 / r) from by funext n; exact heq n]
  have hrootpos : 0 < 1 / r := one_div_pos.mpr hrpos
  have hroot := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0 |>.comp hlin
  change Tendsto (fun n => (∫⁻ x, F n x ∂μ) ^ (1 / r)) atTop
    (𝓝 ((0 : ℝ≥0∞) ^ (1 / r))) at hroot
  rw [ENNReal.zero_rpow_of_pos hrootpos] at hroot
  exact hroot



/-- The positive part centered at the scalar zero, so it is globally Lp
for every real level, even on infinite-volume domains. -/
def _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (c t : ℝ) : ℝ := max (t - c) 0 - max (-c) 0

/-- The literal strict-superlevel mask of the supplied gradient. -/
def _root_.PParabolic.FunctionSpaces.SobolevTruncation.levelGradient {α X : Type*} [Zero X] (c : ℝ) (u : α → ℝ) (g : α → X) : α → X :=
  {x | c < u x}.indicator g

/-- Centered positive part is a scalar contraction, with exact constant one. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_le (c t : ℝ) : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t| ≤ |t| := by
  have h := abs_max_sub_max_le_abs (t - c) (-c) 0
  have he : t - c - -c = t := by ring
  simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, he] using h

/-- The value estimate for two states has no gradient-mask premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_sub_le (c s t : ℝ) :
    |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c s - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t| ≤ |s - t| := by
  have he : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c s - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t =
      max (s - c) 0 - max (t - c) 0 := by unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart; ring
  rw [he]
  simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (s - c) (t - c) 0

/-- Centering preserves scalar integrability without a finite-measure assumption. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} {u : α → ℝ} (hu : MemLp u q μ) (c : ℝ) :
    MemLp (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)) q μ := by
  apply MemLp.of_le hu
  · exact (((continuous_id.sub continuous_const).max continuous_const).sub continuous_const)
      |>.comp_aestronglyMeasurable hu.aestronglyMeasurable
  · exact Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_le c (u x)

/-- Masking preserves the physical target norm and Lp membership. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} {q : ℝ≥0∞} {u : α → ℝ} (hu : AEStronglyMeasurable u μ)
    {g : α → X} (hg : MemLp g q μ) (c : ℝ) : MemLp (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g) q μ := by
  apply MemLp.of_le hg
  · exact hg.aestronglyMeasurable.indicator₀ (hu.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
  · exact Eventually.of_forall fun x => by
      dsimp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient]
      by_cases hx : c < u x <;> simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx,
        ite_true, ite_false, norm_zero, norm_nonneg, le_refl]

/-- No dimension factor appears in the physical gradient contraction. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_levelGradient_le {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {q : ℝ≥0∞}
    (c : ℝ) (u : α → ℝ) (g : α → X)
    (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g) q μ ≤ eLpNorm g q μ :=
  eLpNorm_mono
    (hg.indicator₀ (hu.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi))
    (fun x => norm_indicator_le_norm_self _ _)

/-- Normalized smooth approximation, with literal zero at the scalar zero. -/
def _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox (c δ t : ℝ) : ℝ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t - PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ 0

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff (c δ : ℝ) : ContDiff ℝ 1 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ) :=
  (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one c δ).sub contDiff_const

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox (c δ t : ℝ) : deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ) t = PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ t :=
  ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt c δ t).sub_const _).deriv

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero (c δ : ℝ) : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ 0 = 0 := sub_self _

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le (c δ t : ℝ) :
    |deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ) t| ≤ 1 := by
  rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ t)]
  exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ t

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le (c δ t : ℝ) : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ t| ≤ |t| := by
  have h := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c δ)
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le c δ)).dist_le_mul t 0
  simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero, dist_zero_right, Real.coe_toNNReal _ zero_le_one,
    one_mul, Real.norm_eq_abs] using h

theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox (c t : ℝ) :
    Tendsto (fun k : ℕ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c (1 / (k + 1)) t) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t)) := by
  have hδ : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have ht (s : ℝ) : Tendsto (fun k : ℕ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c (1 / (k + 1)) s) atTop
      (𝓝 (max (s - c) 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k =>
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (by positivity : 0 < (1 : ℝ) / (k + 1)) s) hδ
  simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, zero_sub] using (ht t).sub (ht 0)

/-- Actual global positive-part chain rule, centered for every real level.
All weak gradients and all approximation limits are constructed from raw u,g. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_centeredPositivePart {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q volume) (hg : MemLp g p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u (fun x => (g x).toVec)) (c : ℝ) :
    MemLp (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)) p.q volume ∧
    MemLp (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g) p.q volume ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x))
      (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x).toVec) := by
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  let δ : ℕ → ℝ := fun k => 1 / (k + 1)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let un : ℕ → PParabolic.Space n → ℝ := fun k x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c (δ k) (u x)
  let gn : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun k x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ k) (u x) • g x
  have hchain (k : ℕ) := PParabolic.FunctionSpaces.Internal.global_sobolev_chain p hu hg hw
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c (δ k)) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero c (δ k))
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le c (δ k))
  have hun (k : ℕ) : MemLp (un k) p.q volume := (hchain k).1
  have hgn (k : ℕ) : MemLp (gn k) p.q volume := by
    simpa only [gn, PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox] using (hchain k).2.1
  have hweak (k : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (un k) (fun x => (gn k x).toVec) := by
    simpa only [un, gn, PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox] using (hchain k).2.2
  have hval := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart hu c
  have hgrad := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hu.aestronglyMeasurable hg c
  refine ⟨hval, hgrad, ?_⟩
  have hvalue : Tendsto (fun k => eLpNorm
      (fun x => un k x - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)) p.q volume) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated hp0 ENNReal.ofReal_ne_top
      (fun k => (hun k).aestronglyMeasurable) hval hu
      (fun k => Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le c (δ k) (u x))
      (Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox c (u x))
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => gn k x i - PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x i) p.q volume) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated hp0 ENNReal.ofReal_ne_top
      (fun k => ((hgn k).eval_piLp i).aestronglyMeasurable) (hgrad.eval_piLp i) (hg.eval_piLp i)
    · intro k
      filter_upwards with x
      change ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ k) (u x) * g x i‖ ≤ ‖g x i‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c (δ k) (u x))]
      exact (mul_le_mul_of_nonneg_right (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c (δ k) (u x)) (norm_nonneg _)).trans_eq
        (one_mul _)
    · filter_upwards with x
      have ht := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := c) hδpos hδlim (u x)).mul_const (g x i)
      by_cases hx : c < u x
      · simpa only [gn, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_of_mem (show x ∈ {y | c < u y} from hx), PiLp.smul_apply,
          smul_eq_mul, if_pos hx, one_mul] using ht
      · simpa only [gn, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_of_notMem (show x ∉ {y | c < u y} from hx), PiLp.smul_apply,
          smul_eq_mul, if_neg hx, zero_mul, PiLp.zero_apply] using ht
  apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p
    (by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hval)
    (fun i => by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hgrad.eval_piLp i)
    (fun k => by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hun k)
    (fun k i => by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using (hgn k).eval_piLp i) hweak
    (by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hvalue)
    (fun i => by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hgradient i)

/-- For a nonnegative threshold no centering is needed. In particular c=0
is the exact scalar positive part, with the strict mask and contraction one. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_positivePart {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q volume) (hg : MemLp g p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u (fun x => (g x).toVec))
    {c : ℝ} (hc : 0 ≤ c) :
    MemLp (fun x => max (u x - c) 0) p.q volume ∧
    MemLp (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g) p.q volume ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => max (u x - c) 0)
      (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x).toVec) := by
  simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, max_eq_right (neg_nonpos.mpr hc), sub_zero] using
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_centeredPositivePart p hu hg hw c

/-- The physical weak gradient vanishes almost everywhere on every scalar
level set. This is derived from the two strict masks and uniqueness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q volume) (hg : MemLp g p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u (fun x => (g x).toVec)) (c : ℝ) :
    ∀ᵐ x ∂volume, u x = c → g x = 0 := by
  have hneg : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => -u x) (fun x => (-g x).toVec) := by
    simpa only [PParabolic.FunctionSpaces.HasWeakGradientOn, neg_one_smul, PParabolic.HilbertVec.toVec, Pi.neg_apply, PiLp.neg_apply] using! PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hw
  have hp := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_centeredPositivePart p hu hg hw c
  have hm := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_centeredPositivePart p hu.neg hg.neg hneg (-c)
  have hpv : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hp.1
  have hmv : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q (fun x => -PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-c) (-u x)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using! hm.1.neg
  have hpg (i : Fin n) : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x i) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hp.2.1.eval_piLp i
  have hmg (i : Fin n) : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q
      (fun x => -PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-c) (fun y => -u y) (fun y => -g y) x i) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using! (hm.2.1.eval_piLp i).neg
  have hs := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp isOpen_univ p hpv hmv hpg hmg hp.2.2
    (by simpa only [PParabolic.FunctionSpaces.HasWeakGradientOn, neg_one_smul, PParabolic.HilbertVec.toVec, Pi.neg_apply, PiLp.neg_apply] using! PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hm.2.2)
  have hidentity (t : ℝ) : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t + -PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-c) (-t) = t := by
    unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart
    have h1 : max (t - c) 0 - max (c - t) 0 = t - c := by
      rcases le_total c t with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub]
        ring
    have h2 : max c 0 - max (-c) 0 = c := by
      rcases le_total 0 c with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [neg_neg, show -t - -c = c - t by ring]
    linarith only [h1, h2]
  have hs' : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u
      (fun x i => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x i +
        -PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-c) (fun y => -u y) (fun y => -g y) x i) := by
    simpa only [hidentity] using hs
  have heq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p isOpen_univ
    (fun i => by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hg.eval_piLp i)
    (fun i => (hpg i).add (hmg i)) hw hs'
  have hall : ∀ᵐ x ∂volume, ∀ i, g x i = PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x i +
      -PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-c) (fun y => -u y) (fun y => -g y) x i := by
    simpa only [Measure.restrict_univ] using! Filter.eventually_all.mpr heq
  filter_upwards [hall] with x hx hxc
  apply PiLp.ext
  intro i
  have hc1 : ¬c < u x := by rw [hxc]; exact lt_irrefl _
  have hc2 : ¬-c < -u x := by rw [hxc]; exact lt_irrefl _
  simpa only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_apply, Set.mem_ofPred_eq,
    hc1, hc2, ite_false, PiLp.zero_apply, neg_zero, add_zero] using hx i

/-- Exact scalar Lp contraction between any two raw states. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_centeredPositivePart_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} (c : ℝ) (u v : α → ℝ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (v x)) q μ ≤
      eLpNorm (fun x => u x - v x) q μ := by
  have hc : Continuous (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c) :=
    ((continuous_id.sub continuous_const).max continuous_const).sub continuous_const
  exact eLpNorm_mono
    ((hc.comp_aestronglyMeasurable hu).sub (hc.comp_aestronglyMeasurable hv))
    (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_sub_le c (u x) (v x))

private theorem tendsto_levelGradient_point {α X : Type*} [NormedAddCommGroup X]
    {uSeq : ℕ → α → ℝ} {u : α → ℝ} {g : α → X} (c : ℝ) (x : α)
    (hu : Tendsto (fun k => uSeq k x) atTop (𝓝 (u x)))
    (hz : u x = c → g x = 0) :
    Tendsto (fun k => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (uSeq k) g x) atTop (𝓝 (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x)) := by
  by_cases heq : u x = c
  · have hg0 := hz heq
    simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_apply, hg0, ite_self]
    exact tendsto_const_nhds
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hev : ∀ᶠ k in atTop, uSeq k x < c := hu.eventually (gt_mem_nhds hlt)
      have hlim : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x = 0 := Set.indicator_of_notMem (show x ∉ {y | c < u y} from not_lt.mpr hlt.le) g
      rw [hlim]
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with k hk
      exact (Set.indicator_of_notMem (show x ∉ {y | c < uSeq k y} from not_lt.mpr hk.le) g).symm
    · have hev : ∀ᶠ k in atTop, c < uSeq k x := hu.eventually (lt_mem_nhds hgt)
      have hlim : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x = g x := Set.indicator_of_mem (show x ∈ {y | c < u y} from hgt) g
      rw [hlim]
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with k hk
      exact (Set.indicator_of_mem (show x ∈ {y | c < uSeq k y} from hk) g).symm

/-- Along AE value convergence and strong physical-gradient convergence,
truncation gradients converge in the physical Lp norm. The level-set zero
fact is derived internally from the original global weak gradient. -/
private theorem global_levelGradient_tendsto_of_ae {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q volume) (hg : MemLp g p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u (fun x => (g x).toVec)) (c : ℝ)
    {uSeq : ℕ → PParabolic.Space n → ℝ} {gSeq : ℕ → PParabolic.Space n → PParabolic.HilbertVec n}
    (huSeq : ∀ k, AEStronglyMeasurable (uSeq k) volume)
    (hgSeq : ∀ k, AEStronglyMeasurable (gSeq k) volume)
    (hvalue : ∀ᵐ x ∂volume, Tendsto (fun k => uSeq k x) atTop (𝓝 (u x)))
    (hgradient : Tendsto (fun k => eLpNorm (fun x => gSeq k x - g x) p.q volume)
      atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (uSeq k) (gSeq k) x - PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x) p.q volume)
      atTop (𝓝 0) := by
  have hz := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level p hu hg hw c
  let B : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun k => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (uSeq k) g
  let target := PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g
  have hBm (k : ℕ) : MemLp (B k) p.q volume := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient (huSeq k) hg c
  have htm : MemLp target p.q volume := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hu.aestronglyMeasurable hg c
  have hBlim : Tendsto (fun k => eLpNorm (fun x => B k x - target x) p.q volume)
      atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (hBm k).aestronglyMeasurable) htm hg
    · intro k
      exact Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
    · filter_upwards [hvalue, hz] with x hx hzx
      exact tendsto_levelGradient_point c x hx hzx
  let A : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun k =>
    PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (uSeq k) (fun x => gSeq k x - g x)
  have hAlim : Tendsto (fun k => eLpNorm (A k) p.q volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradient
      (fun _ => zero_le) (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_levelGradient_le c (uSeq k) _ (huSeq k) ((hgSeq k).sub hg.aestronglyMeasurable))
  have hsplit (k : ℕ) : (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (uSeq k) (gSeq k) x - target x) =
      fun x => A k x + (B k x - target x) := by
    funext x
    dsimp only [A, B, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient]
    by_cases hx : c < uSeq k x <;>
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ite_true, ite_false,
        zero_add, sub_add_sub_cancel, zero_sub]
  have hbound (k : ℕ) : eLpNorm
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (uSeq k) (gSeq k) x - target x) p.q volume ≤
      eLpNorm (A k) p.q volume + eLpNorm (fun x => B k x - target x) p.q volume := by
    rw [hsplit k]
    exact eLpNorm_add_le Fact.out
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hAlim.add hBlim) (fun _ => zero_le) hbound

/-- Strong global Sobolev convergence preserves truncation. There is no
Lipschitz assertion for the gradient map; subsequences and level-set vanishing
supply its continuity. The approximating states have no extra state caps. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_truncation_tendsto {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q volume) (hg : MemLp g p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u (fun x => (g x).toVec)) (c : ℝ)
    {uSeq : ℕ → PParabolic.Space n → ℝ} {gSeq : ℕ → PParabolic.Space n → PParabolic.HilbertVec n}
    (huSeq : ∀ k, AEStronglyMeasurable (uSeq k) volume)
    (hgSeq : ∀ k, AEStronglyMeasurable (gSeq k) volume)
    (hvalue : Tendsto (fun k => eLpNorm (fun x => uSeq k x - u x) p.q volume)
      atTop (𝓝 0))
    (hgradient : Tendsto (fun k => eLpNorm (fun x => gSeq k x - g x) p.q volume)
      atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (uSeq k x) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)) p.q volume)
      atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (uSeq k) (gSeq k) x - PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u g x) p.q volume)
      atTop (𝓝 0) := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalue
    (fun _ => zero_le) (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_centeredPositivePart_sub_le c (uSeq k) u (huSeq k) hu.aestronglyMeasurable), ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' (hvalue.comp hns)).exists_seq_tendsto_ae
  exact ⟨ms, Wiener.SobolevTruncation.global_levelGradient_tendsto_of_ae p hu hg hw c
    (fun k => huSeq (ns (ms k))) (fun k => hgSeq (ns (ms k))) hae (hgradient.comp (hns.comp hms.tendsto_atTop))⟩

/-- The one-sided primitive is smooth, so supported smooth compositions
remain admissible in the literal zero-trace definition. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty (c δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨(PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c δ).differentiable (by norm_num), ?_⟩
  have he : deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ) = PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ := funext (PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox c δ)
  rw [he]
  exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_contDiff c δ

end
end Wiener.SobolevTruncation
