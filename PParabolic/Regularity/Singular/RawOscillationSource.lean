/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Regularity.Hot.Delayed
import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.Regularity.Degenerate.ReplacementFlux.AEOpenCover
import Mathlib.Data.Nat.Nth
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular

private theorem eLpNorm_two_sq_le_bounded_power_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : PParabolic.Exponent)
    (f : X → ℝ) {ω : ℝ} (hω : 0 < ω) (hp2 : p.val < 2)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ ω) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ≤ (ENNReal.ofReal ω ^ (2-p.val) *
      (∫⁻ x, ENNReal.ofReal (|f x| ^ p.val) ∂μ)) ^ (1/2:ℝ) := by
  have hpoint : ∀ᵐ x ∂μ,
      ENNReal.ofReal (|f x| ^ 2) ≤
        ENNReal.ofReal ω ^ (2-p.val) * ENNReal.ofReal (|f x| ^ p.val) := by
    filter_upwards [hb] with x hx
    have hexp : 0 ≤ 2-p.val := by linarith
    have hreal : |f x| ^ (2:ℝ) ≤ ω^(2-p.val) * |f x|^p.val := by
      calc
        |f x| ^ (2:ℝ) = |f x|^(p.val+(2-p.val)) := by rw [show p.val+(2-p.val)=2 by ring]
        _ = |f x|^p.val * |f x|^(2-p.val) :=
          Real.rpow_add_of_nonneg (abs_nonneg _) (le_of_lt p.pos) hexp
        _ ≤ |f x|^p.val * ω^(2-p.val) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hx hexp) (Real.rpow_nonneg (abs_nonneg _) _)
        _ = ω^(2-p.val) * |f x|^p.val := by ring
    rw [ENNReal.ofReal_rpow_of_nonneg hω.le hexp,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hω.le _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast (|f x|) 2]
    exact hreal
  have hInt : (∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂μ) ≤
      ENNReal.ofReal ω ^ (2-p.val) *
        (∫⁻ x, ENNReal.ofReal (|f x| ^ p.val) ∂μ) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal ω ^ (2-p.val) * ENNReal.ofReal (|f x| ^ p.val) ∂μ :=
        lintegral_mono_ae hpoint
      _ = _ := by rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ENNReal) ≠ 0)
    (by norm_num : (2:ENNReal) ≠ ∞) hf]
  have hformula : (∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [] with x
    simp [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : 0 ≤ (2:ℝ))]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [hformula]
  exact ENNReal.rpow_le_rpow hInt (by positivity)


private theorem good_bottom_l2_trace
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (u : X × ℝ → ℝ) {a b t m M : ℝ}
    (ht : t ∈ Ioo a b) (hp2 : p.val < 2) (hmM : m < M)
    (hSlice : MemLp (fun x => u (x,t)) p.q μ)
    (hProd : MemLp u p.q (μ.prod (volume.restrict (Ioo a b))))
    (hBounds : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂μ, m ≤ u (x,τ) ∧ u (x,τ) ≤ M)
    (hBoundsT : ∀ᵐ x ∂μ, m ≤ u (x,t) ∧ u (x,t) ≤ M)
    (hPow : Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ τ in Ioo (t-h) (t+h), ∫⁻ x, ENNReal.ofReal (|u (x,τ)-u (x,t)|^p.val) ∂μ)
      (𝓝[>] 0) (𝓝 0)) :
    MemLp (fun x => u (x,t)) 2 μ ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => u (x,τ)-u (x,t)) 2 μ)
        (𝓝[>] 0) (𝓝 0) := by
  let ν := volume.restrict (Ioo a b)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let C : ℝ := max |m| |M|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsliceBound : ∀ᵐ x ∂μ, ‖u (x,t)‖ ≤ C := by
    filter_upwards [hBoundsT] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · calc
        -C ≤ -|m| := neg_le_neg (le_max_left _ _)
        _ ≤ m := neg_abs_le m
        _ ≤ u (x,t) := hx.1
    · exact hx.2.trans (le_trans (le_abs_self M) (le_max_right _ _))
  have hL2 : MemLp (fun x => u (x,t)) 2 μ :=
    MemLp.of_bound hSlice.aestronglyMeasurable C hsliceBound
  let A : ℝ → ℝ≥0∞ := fun τ =>
    ∫⁻ x, ENNReal.ofReal (|u (x,τ)-u (x,t)|^p.val) ∂μ
  have hDiffLp : MemLp (fun z : X × ℝ => u z-u (z.1,t)) p.q
      (μ.prod ν) := hProd.sub (hSlice.comp_fst ν)
  have hp0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hptop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hIntDiff : Integrable (fun z : X × ℝ => |u z-u (z.1,t)|^p.val) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, PParabolic.Exponent.q_toReal] using
      hDiffLp.integrable_norm_rpow hp0 hptop
  have hAemeas : AEMeasurable A ν :=
    hIntDiff.aestronglyMeasurable.aemeasurable.ennreal_ofReal.lintegral_prod_left'
  let Cpow : ℝ≥0∞ := ENNReal.ofReal (M-m) ^ (2-p.val)
  let Croot : ℝ≥0∞ := Cpow ^ (1/2:ℝ)
  have hNormBound : ∀ᵐ τ ∂ν,
      eLpNorm (fun x => u (x,τ)-u (x,t)) 2 μ ≤ (Cpow*A τ)^(1/2:ℝ) := by
    filter_upwards [hBounds, hDiffLp.aestronglyMeasurable.prodMk_right] with τ hτ hm
    have hdiff : ∀ᵐ x ∂μ, |u (x,τ)-u (x,t)| ≤ M-m := by
      filter_upwards [hτ,hBoundsT] with x hτx htx
      have hlo : -(M-m) ≤ u (x,τ)-u (x,t) := by linarith [hτx.1,htx.2]
      have hhi : u (x,τ)-u (x,t) ≤ M-m := by linarith [hτx.2,htx.1]
      exact abs_le.mpr ⟨hlo,hhi⟩
    simpa only [A,Cpow] using
      eLpNorm_two_sq_le_bounded_power_integral μ p
        (fun x => u (x,τ)-u (x,t)) (sub_pos.mpr hmM) hp2 hdiff hm
  have htimeWidth : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (t-a) (b-t) := by
    have hta : 0 < t-a := sub_pos.mpr ht.1
    have hbt : 0 < b-t := sub_pos.mpr ht.2
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (t-a) (b-t) :=
      (eventually_lt_nhds (lt_min hta hbt)).filter_mono nhdsWithin_le_nhds
    exact hsmall
  have hCauchy : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ENNReal.ofReal h⁻¹ * (∫⁻ τ in Ioo t (t+h), A τ^(1/2:ℝ)) ≤
        (ENNReal.ofReal h⁻¹ * (∫⁻ τ in Ioo t (t+h), A τ))^(1/2:ℝ) := by
    filter_upwards [htimeWidth,self_mem_nhdsWithin] with h hh hhpos
    let I := Ioo t (t+h)
    let μI := volume.restrict I
    have hvol : volume I = ENNReal.ofReal h := by
      rw [Real.volume_Ioo, show t+h-t=h by ring]
    have hμIvol : μI univ = ENNReal.ofReal h := by
      simp [μI, I, hvol]
    have hAμ : AEMeasurable A μI :=
      hAemeas.mono_measure (Measure.restrict_mono (by
        intro τ hτ
        have hhbt : h < b-t := lt_of_lt_of_le hh (min_le_right _ _)
        have htend : t+h < b := by linarith
        exact ⟨lt_trans ht.1 hτ.1, hτ.2.trans htend⟩) le_rfl)
    have hroot : AEMeasurable (fun τ => A τ^(1/2:ℝ)) μI := hAμ.pow_const _
    have hhold := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr
      (p := (1:ℝ)) (q := (2:ℝ)) (r := (2:ℝ))
      ⟨by norm_num, by norm_num, by norm_num⟩ μI
      (f := fun _ : ℝ => (1:ℝ≥0∞)) (g := fun τ => A τ^(1/2:ℝ))
      (aemeasurable_const (b := (1:ℝ≥0∞))) hroot
    have hsquare : (∫⁻ τ, (A τ^(1/2:ℝ))^2 ∂μI) =
        ∫⁻ τ, A τ ∂μI := by
      apply lintegral_congr_ae
      filter_upwards [] with τ
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hsquareSet : (∫⁻ τ in I, (A τ^(1/2:ℝ))^2) =
        ∫⁻ τ in I, A τ := by
      exact hsquare
    have hholderRaw : (∫⁻ τ in I, A τ^(1/2:ℝ)) ≤
        (∫⁻ τ in I, (1:ℝ≥0∞)^2)^(1/2:ℝ) *
          (∫⁻ τ in I, (A τ^(1/2:ℝ))^2)^(1/2:ℝ) := by
      simpa [μI, I, ENNReal.rpow_one] using hhold
    have hholder : (∫⁻ τ in Ioo t (t+h), A τ^(1/2:ℝ)) ≤
        (ENNReal.ofReal h)^(1/2:ℝ) * (∫⁻ τ in Ioo t (t+h), A τ)^(1/2:ℝ) := by
      rw [hsquareSet] at hholderRaw
      simp only [lintegral_const, one_pow] at hholderRaw
      simp only [one_mul] at hholderRaw
      rw [hμIvol] at hholderRaw
      simpa [I] using hholderRaw
    have hscale : ENNReal.ofReal h⁻¹ * (ENNReal.ofReal h)^(1/2:ℝ) =
        (ENNReal.ofReal h⁻¹)^(1/2:ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos hhpos]
      let x : ℝ≥0∞ := ENNReal.ofReal h
      have hx0 : x ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hhpos
      have hxTop : x ≠ ∞ := ENNReal.ofReal_ne_top
      have hi : x⁻¹ = x^(-1:ℝ) := (ENNReal.rpow_neg_one x).symm
      have hr : (x⁻¹)^(1/2:ℝ) = x^(-(1/2:ℝ)) := by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      calc
        x⁻¹ * x^(1/2:ℝ) = x^(-1:ℝ) * x^(1/2:ℝ) := by rw [hi]
        _ = x^(-1+(1/2:ℝ)) := by rw [← ENNReal.rpow_add _ _ hx0 hxTop]
        _ = x^(-(1/2:ℝ)) := by congr 1; norm_num
        _ = (x⁻¹)^(1/2:ℝ) := hr.symm
    have hhold' : ENNReal.ofReal h⁻¹ * (∫⁻ τ in Ioo t (t+h), A τ^(1/2:ℝ)) ≤
        (ENNReal.ofReal h⁻¹ * (∫⁻ τ in Ioo t (t+h), A τ))^(1/2:ℝ) := by
      calc
        _ ≤ ENNReal.ofReal h⁻¹ * ((ENNReal.ofReal h)^(1/2:ℝ) *
            (∫⁻ τ in Ioo t (t+h), A τ)^(1/2:ℝ)) := mul_le_mul le_rfl hholder bot_le bot_le
        _ = (ENNReal.ofReal h⁻¹ * (∫⁻ τ in Ioo t (t+h), A τ))^(1/2:ℝ) := by
          rw [← mul_assoc, hscale, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤(1/2:ℝ))]
    exact hhold'
  let B : ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal ((2*h)⁻¹) *
    ∫⁻ τ in Ioo (t-h) (t+h), A τ
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa only [B,A] using hPow
  have hB2 : Tendsto (fun h => (2:ℝ≥0∞)*B h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hB (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞))
  have hBroot : Tendsto (fun h => ((2:ℝ≥0∞)*B h)^(1/2:ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2)] using
      hB2.ennrpow_const (1/2:ℝ)
  have hupper : Tendsto (fun h => Croot*((2:ℝ≥0∞)*B h)^(1/2:ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hBroot (Or.inr (by dsimp [Croot,Cpow]; finiteness))
  have hmainBound : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ENNReal.ofReal h⁻¹ *
        (∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => u (x,τ)-u (x,t)) 2 μ) ≤
          Croot*((2:ℝ≥0∞)*B h)^(1/2:ℝ) := by
    filter_upwards [hCauchy, htimeWidth, self_mem_nhdsWithin] with h hcauchy hw hhpos
    let I := Ioo t (t+h)
    have hsubTime : I ⊆ Ioo a b := by
      intro τ hτ
      have hwbt : h < b-t := lt_of_lt_of_le hw (min_le_right _ _)
      have htend : t+h < b := by linarith
      exact ⟨lt_trans ht.1 hτ.1, hτ.2.trans htend⟩
    have hnormI := ae_restrict_of_ae_restrict_of_subset hsubTime hNormBound
    have hnormIntegral := lintegral_mono_ae hnormI
    have hfactor : ∫⁻ τ in I, (Cpow*A τ)^(1/2:ℝ) =
        Croot*(∫⁻ τ in I, A τ^(1/2:ℝ)) := by
      calc
        ∫⁻ τ in I, (Cpow*A τ)^(1/2:ℝ) =
            ∫⁻ τ in I, Cpow^(1/2:ℝ) * A τ^(1/2:ℝ) := by
          apply lintegral_congr_ae
          filter_upwards [] with τ
          rw [ENNReal.mul_rpow_of_nonneg Cpow (A τ) (by positivity)]
        _ = Croot*(∫⁻ τ in I, A τ^(1/2:ℝ)) := by
          rw [lintegral_const_mul' _ _ (by dsimp [Croot,Cpow]; finiteness)]
    have hnormAvg := calc
      ENNReal.ofReal h⁻¹ * (∫⁻ τ in I, eLpNorm (fun x => u (x,τ)-u (x,t)) 2 μ)
          ≤ ENNReal.ofReal h⁻¹ * (∫⁻ τ in I, (Cpow*A τ)^(1/2:ℝ)) := by gcongr
      _ = Croot * (ENNReal.ofReal h⁻¹ * (∫⁻ τ in I, A τ^(1/2:ℝ))) := by rw [hfactor]; ring
      _ ≤ Croot * (ENNReal.ofReal h⁻¹ * (∫⁻ τ in I, A τ))^(1/2:ℝ) := by
        gcongr
    have hIle : ∫⁻ τ in I, A τ ≤ ∫⁻ τ in Ioo (t-h) (t+h), A τ :=
      lintegral_mono_set (by
        intro τ hτ
        have hhpos' : 0 < h := hhpos
        exact ⟨by linarith [hτ.1, hhpos'], hτ.2⟩)
    have hcoeff : ENNReal.ofReal h⁻¹ = 2*ENNReal.ofReal ((2*h)⁻¹) := by
      calc
        ENNReal.ofReal h⁻¹ = ENNReal.ofReal (2*((2*h)⁻¹)) := by congr 1; field_simp
        _ = ENNReal.ofReal 2 * ENNReal.ofReal ((2*h)⁻¹) := ENNReal.ofReal_mul (by norm_num)
        _ = 2*ENNReal.ofReal ((2*h)⁻¹) := by norm_num
    have hfinish : ENNReal.ofReal h⁻¹ * (∫⁻ τ in I, A τ) ≤ (2:ℝ≥0∞)*B h := by
      rw [hcoeff]
      dsimp [B]
      calc
        2 * ENNReal.ofReal ((2*h)⁻¹) * (∫⁻ τ in I, A τ) =
            2 * (ENNReal.ofReal ((2*h)⁻¹) * (∫⁻ τ in I, A τ)) := by ac_rfl
        _ ≤ 2 * (ENNReal.ofReal ((2*h)⁻¹) *
            (∫⁻ τ in Ioo (t-h) (t+h), A τ)) := by
          apply mul_le_mul le_rfl (mul_le_mul le_rfl hIle bot_le bot_le) bot_le bot_le
    calc
      _ ≤ Croot * (ENNReal.ofReal h⁻¹ * (∫⁻ τ in I, A τ))^(1/2:ℝ) := hnormAvg
      _ ≤ Croot*((2:ℝ≥0∞)*B h)^(1/2:ℝ) := by gcongr

  have hlim : Tendsto
      (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        (∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => u (x,τ)-u (x,t)) 2 μ))
      (𝓝[>] 0) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    have hup := (ENNReal.tendsto_nhds_zero.mp hupper) ε hε
    filter_upwards [hmainBound, hup] with h hb hu
    exact hb.trans hu
  exact ⟨hL2, hlim⟩

private theorem ae_raw_good_bottom_l2_trace {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {R H s m M : ℝ} (hR : 0 < R) (hH : 0 < H) (hmM : m < M)
    (hp2 : p.val < 2)
    (hQ : closure (PParabolic.euclideanBall (n := n) (8*R)) ×ˢ Icc s (s+H) ⊆ U)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hBounds : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (8*R) ×ˢ Ioo s (s+H)),
      m ≤ u z ∧ u z ≤ M) :
    ∀ᵐ t ∂volume.restrict (Ioo s (s+H)),
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) (7*R))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => u (x,τ)-u (x,t)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (7*R)))) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall (n := n) (7*R))
  let ν : Measure ℝ := volume.restrict (Ioo s (s+H))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (7*R)).measure_lt_top.ne
  let : Fact (p.q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  have hBall : closure (PParabolic.euclideanBall (n := n) (7*R)) ⊆
      PParabolic.euclideanBall (n := n) (8*R) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by nlinarith)
  have hQ7 : closure (PParabolic.euclideanBall (n := n) (7*R)) ×ˢ Icc s (s+H) ⊆ U := by
    intro z hz
    exact hQ ⟨subset_closure (hBall hz.1), hz.2⟩
  rcases hu.1 with ⟨_hrawValue,_hrawGradient,hEnergy⟩
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (n := n) (7*R)) s (s+H) u G :=
    hEnergy (PParabolic.euclideanBall (n := n) (7*R)) (PParabolic.Analysis.isOpen_euclideanBall (7*R))
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure
        (PParabolic.Analysis.isBounded_euclideanBall (7*R)).closure)
      s (s+H) (by linarith) hQ7
  have hProd : MemLp u p.q (μ.prod ν) := by
    simpa only [μ, ν, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hE.value_memLp
  have hsubset : (PParabolic.euclideanBall (n := n) (7*R) ×ˢ Ioo s (s+H)) ⊆
      PParabolic.euclideanBall (n := n) (8*R) ×ˢ Ioo s (s+H) :=
    prod_mono (fun x hx => hBall (subset_closure hx)) Subset.rfl
  have hBounds7 : ∀ᵐ z ∂(μ.prod ν), m ≤ u z ∧ u z ≤ M := by
    have h := ae_restrict_of_ae_restrict_of_subset hsubset hBounds
    simpa only [μ, ν, Measure.prod_restrict, ← Measure.volume_eq_prod] using h
  have hGood := PParabolic.Regularity.Internal.LocalEnergy.Hot.ae_strong_time_average_on_product μ p s (s+H) u hProd
  have hBoundsTime := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hBounds7
  filter_upwards [hGood,hBoundsTime,ae_restrict_mem measurableSet_Ioo] with t ht hbt htime
  exact good_bottom_l2_trace μ p u htime hp2 hmM ht.1 hProd hBoundsTime hbt ht.2

private theorem exists_strict_ae_sequence_to_left_endpoint {a b : ℝ} (hab : a < b)
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∃ seq : ℕ → ℝ, StrictAnti seq ∧ Tendsto seq atTop (𝓝 a) ∧
      ∀ j, seq j ∈ Ioo a b ∧ P (seq j) := by
  let Q : Set ℝ := {t | t ∈ Ioo a b ∧ P t}
  have hleft : ∀ c : ℝ, a < c → ∃ t, t ∈ Ioo a (min c b) ∧ P t := by
    intro c hac
    have hupper : a < min c b := lt_min hac hab
    let J := Ioo a (min c b)
    have hJmeas : MeasurableSet J := measurableSet_Ioo
    have hJsubset : J ⊆ Ioo a b := by
      intro t ht
      exact ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right c b)⟩
    have hJvol : 0 < volume J := by
      dsimp [J]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hupper)
    have hμne : volume.restrict J ≠ 0 := by
      intro hz
      have hzero : (volume.restrict J) univ = 0 := by rw [hz]; simp
      have hzero' : volume J = 0 := by simpa [hJmeas] using hzero
      exact (ne_of_gt hJvol) hzero'
    let : NeBot (ae (volume.restrict J)) := (ae_neBot).2 hμne
    have hPJ : ∀ᵐ t ∂volume.restrict J, P t :=
      ae_restrict_of_ae_restrict_of_subset hJsubset hP
    have hmemJ : ∀ᵐ t ∂volume.restrict J, t ∈ J := ae_restrict_mem hJmeas
    obtain ⟨t,htP,htJ⟩ := (hPJ.and hmemJ).exists
    exact ⟨t,htJ,htP⟩
  have hQne : Q.Nonempty := by
    obtain ⟨t,ht,hPt⟩ := hleft b hab
    exact ⟨t,⟨⟨ht.1,by simpa using ht.2⟩,hPt⟩⟩
  have hglb : IsGLB Q a := by
    rw [isGLB_iff_le_iff]
    intro y
    simp only [mem_lowerBounds]
    constructor
    · intro hya t ht
      exact hya.trans ht.1.1.le
    · intro hy
      by_contra hya
      have hay : a < y := lt_of_not_ge hya
      obtain ⟨t,ht,hPt⟩ := hleft y hay
      have htQ : t ∈ Q := ⟨⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right y b)⟩,hPt⟩
      exact (not_lt_of_ge (hy t htQ)) (lt_of_lt_of_le ht.2 (min_le_left y b))
  have haQ : a ∉ Q := by
    intro h
    exact (lt_irrefl a) h.1.1
  obtain ⟨seq,hanti,hseqgt,hseqlim,hseqQ⟩ :=
    hglb.exists_seq_strictAnti_tendsto_of_notMem haQ hQne
  refine ⟨seq,hanti,hseqlim,?_⟩
  intro j
  have hj := hseqQ j
  exact ⟨hj.1,hj.2⟩

private theorem one_sided_l2_average_tendsto_mono_measure {X : Type*}
    [MeasurableSpace X] {μ ν : Measure X} {t : ℝ} {f : X × ℝ → ℝ}
    (hνμ : ν ≤ μ)
    (hμ : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => f (x,τ)-f (x,t)) 2 μ)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => f (x,τ)-f (x,t)) 2 ν)
      (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hbound := (ENNReal.tendsto_nhds_zero.mp hμ) ε hε
  filter_upwards [hbound] with h hh
  have hInt : (∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => f (x,τ)-f (x,t)) 2 ν) ≤
      ∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => f (x,τ)-f (x,t)) 2 μ := by
    apply lintegral_mono
    intro τ
    exact eLpNorm_mono_measure _ hνμ
  calc
    _ ≤ ENNReal.ofReal h⁻¹ *
        (∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => f (x,τ)-f (x,t)) 2 μ) :=
      mul_le_mul le_rfl hInt bot_le bot_le
    _ ≤ ε := hh

private theorem ae_of_approaching_ball_time_cylinders {n : ℕ} {R s H : ℝ}
    {rseq sseq : ℕ → ℝ} (hr : Tendsto rseq atTop (𝓝 R))
    (hs : Tendsto sseq atTop (𝓝 s))
    (P : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ j, ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (rseq j) ×ˢ
        Ioo (sseq j+(s+H-sseq j)/2) (s+H)), P z) :
    ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (s+H/2) (s+H)), P z := by
  let S : Set (PParabolic.Space n × ℝ) :=
    PParabolic.euclideanBall (n := n) R ×ˢ Ioo (s+H/2) (s+H)
  let V : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    PParabolic.euclideanBall (n := n) (rseq j) ×ˢ
      Ioo (sseq j+(s+H-sseq j)/2) (s+H)
  let mid : ℕ → ℝ := fun j => sseq j+(s+H-sseq j)/2
  have hmidEq : (fun j => mid j) = fun j => ((s+H)+sseq j)/2 := by
    funext j
    dsimp [mid]
    ring
  have hmid : Tendsto mid atTop (𝓝 (s+H/2)) := by
    change Tendsto (fun j => mid j) atTop (𝓝 (s+H/2))
    rw [hmidEq]
    have hlim : s+H/2 = ((s+H)+s)/2 := by ring
    rw [hlim]
    exact (tendsto_const_nhds.add hs).div_const 2
  have hcover : S ⊆ ⋃ j, V j := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall (n := n) R ∧
      z.2 ∈ Ioo (s+H/2) (s+H) at hz
    have hball : ∀ᶠ j : ℕ in atTop, PParabolic.spatialLength z.1 < rseq j :=
      hr.eventually (eventually_gt_nhds hz.1)
    have htime : ∀ᶠ j : ℕ in atTop, mid j < z.2 :=
      hmid.eventually (eventually_lt_nhds hz.2.1)
    obtain ⟨j,hjball,hjtime⟩ := hball.and htime |>.exists
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    change z.1 ∈ PParabolic.euclideanBall (n := n) (rseq j) ∧
      z.2 ∈ Ioo (sseq j+(s+H-sseq j)/2) (s+H)
    exact ⟨hjball, ⟨by simpa [mid] using hjtime, hz.2.2⟩⟩
  have hSopen : IsOpen S := by
    dsimp [S]
    exact IsOpen.prod (PParabolic.Analysis.isOpen_euclideanBall R) isOpen_Ioo
  have hSm : MeasurableSet S := hSopen.measurableSet
  have hVopen (j : ℕ) : IsOpen (V j) := by
    dsimp [V]
    exact IsOpen.prod (PParabolic.Analysis.isOpen_euclideanBall (rseq j)) isOpen_Ioo
  have hP' (j : ℕ) : ∀ᵐ z ∂(volume.prod volume).restrict (V j), P z := by
    simpa only [V, Measure.prod_restrict, ← Measure.volume_eq_prod] using hP j
  have hfix := PParabolic.Regularity.Internal.Necessity.ae_restrict_of_open_cover
    (volume.prod volume) S (HereditarilyLindelofSpace.isLindelof S) hSm V
    hVopen hcover P hP'
  simpa only [S, Measure.prod_restrict, ← Measure.volume_eq_prod] using hfix

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution
/-- Structural improved side from raw homogeneous solutions, with no supplied comparison path. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_raw_singular_improved_side {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2) :
    ∃ K ε : ℝ, 0 < K ∧ ε ∈ Ioo 0 1 ∧
    ∀ R ω s m M : ℝ, 0 < R → 0 < ω → M-m=ω →
    let H := K*ω^(2-p.val)*R^p.val
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
    closure (PParabolic.euclideanBall (n := n) (8*R)) ×ˢ Icc s (s+H) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    PParabolic.IsWeakSupersolutionWith p U (fun z => -u z) (fun z => -G z) →
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) (8*R) ×ˢ Ioo s (s+H)),
      m ≤ u z ∧ u z ≤ M) →
    ∃ (sseq rseq : ℕ → ℝ),
    StrictAnti sseq ∧ Monotone rseq ∧ Tendsto sseq atTop (𝓝 s) ∧ Tendsto rseq atTop (𝓝 R) ∧
    (∀ j, sseq j ∈ Ioo s (s+H) ∧ 0 < rseq j ∧ rseq j ≤ R ∧
      (rseq j)^p.val = R^p.val-(sseq j-s)/(K*ω^(2-p.val)) ∧
      sseq j+K*ω^(2-p.val)*(rseq j)^p.val=s+H ∧
      MemLp (fun x => u (x,sseq j)) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo (sseq j) (sseq j+h),
          eLpNorm (fun x => u (x,t)-u (x,sseq j)) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j)))) (𝓝[>] 0) (𝓝 0)) ∧
    (((∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) (rseq j) ×ˢ
        Ioo (sseq j+(s+H-sseq j)/2) (s+H)), m+ε*ω ≤ u z ∧ u z ≤ M) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (s+H/2) (s+H)),
        m+ε*ω ≤ u z ∧ u z ≤ M)) ∨
    ((∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) (rseq j) ×ˢ
        Ioo (sseq j+(s+H-sseq j)/2) (s+H)), m ≤ u z ∧ u z ≤ M-ε*ω) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (s+H/2) (s+H)),
        m ≤ u z ∧ u z ≤ M-ε*ω))) := by
  obtain ⟨cStar,c,K,ε,hcStar,hc,hK,_hKbound,_hεeq,hε,hGB⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_good_bottom_comparison_and_gain _hn p _hpLow _hpHigh
  refine ⟨K,ε,hK,hε,?_⟩
  intro R ω s m M hR hω hwidth
  dsimp only
  intro U hU hQ u G hu hneg hBounds
  let H := K*ω^(2-p.val)*R^p.val
  have hH : 0 < H := mul_pos (mul_pos hK (Real.rpow_pos_of_pos hω _))
    (Real.rpow_pos_of_pos hR _)
  have hmM : m < M := by linarith [hwidth,hω]
  have hGood : ∀ᵐ t ∂volume.restrict (Ioo s (s+H)),
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) (7*R))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => u (x,τ)-u (x,t)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (7*R)))) (𝓝[>] 0) (𝓝 0) :=
    Wiener.LocalEnergy.Singular.ae_raw_good_bottom_l2_trace p hR hH hmM _hpHigh hQ hu hBounds
  obtain ⟨sseq,hAnti,hseqTend,hseqGood⟩ :=
    Wiener.LocalEnergy.Singular.exists_strict_ae_sequence_to_left_endpoint (P := fun t =>
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) (7*R))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ τ in Ioo t (t+h), eLpNorm (fun x => u (x,τ)-u (x,t)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (7*R)))) (𝓝[>] 0) (𝓝 0))
      (by linarith [hH]) hGood
  let den := K*ω^(2-p.val)
  let A : ℕ → ℝ := fun j => R^p.val-(sseq j-s)/den
  let rseq : ℕ → ℝ := fun j => (A j)^(1/p.val)
  have hden : 0 < den := mul_pos hK (Real.rpow_pos_of_pos hω _)
  have hRp : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hHden : H = den*R^p.val := by dsimp [H,den]
  have hApos (j : ℕ) : 0 < A j := by
    have hj := (hseqGood j).1
    have hdelta : 0 < sseq j-s := sub_pos.mpr hj.1
    have hdeltaH : sseq j-s < H := by linarith [hj.2,hH]
    have hdiv : (sseq j-s)/den < R^p.val := by
      apply (div_lt_iff₀ hden).2
      calc
        sseq j-s < H := hdeltaH
        _ = R^p.val*den := by rw [hHden]; ring
    dsimp [A]
    exact sub_pos.mpr hdiv
  have hAle (j : ℕ) : A j ≤ R^p.val := by
    dsimp [A]
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (le_of_lt ((hseqGood j).1.1))) hden.le)
  have hrpos (j : ℕ) : 0 < rseq j := by
    dsimp [rseq]
    exact Real.rpow_pos_of_pos (hApos j) _
  have hrle (j : ℕ) : rseq j ≤ R := by
    have hpRoot : 0 < 1/p.val := one_div_pos.mpr p.pos
    have hle := Real.rpow_le_rpow (hApos j).le (hAle j) hpRoot.le
    have hroot : (R^p.val)^(1/p.val) = R := by
      rw [one_div, Real.rpow_rpow_inv hR.le p.pos.ne']
    simpa only [rseq,A,hroot] using hle
  have hIdentity (j : ℕ) : (rseq j)^p.val = A j := by
    dsimp [rseq]
    rw [← Real.rpow_mul (hApos j).le, one_div, inv_mul_cancel₀ p.pos.ne', Real.rpow_one]
  have hMon : Monotone rseq := by
    apply monotone_nat_of_le_succ
    intro j
    have hs : sseq (j+1) ≤ sseq j := (hAnti (Nat.lt_succ_self j)).le
    have hdiv : (sseq (j+1)-s)/den ≤ (sseq j-s)/den :=
      div_le_div_of_nonneg_right (sub_le_sub_right hs s) hden.le
    have hA : A j ≤ A (j+1) := by
      dsimp [A]
      exact sub_le_sub_left hdiv _
    exact Real.rpow_le_rpow (hApos j).le hA (one_div_nonneg.mpr p.pos.le)
  have hseqR : Tendsto rseq atTop (𝓝 R) := by
    have hdelta : Tendsto (fun j : ℕ => sseq j-s) atTop (𝓝 0) := by
      simpa using hseqTend.sub_const s
    have hA : Tendsto A atTop (𝓝 (R^p.val)) := by
      dsimp [A]
      simpa [sub_zero] using tendsto_const_nhds.sub (hdelta.div_const den)
    have hroot := (Real.continuousAt_rpow_const (R^p.val) (1/p.val)
      (Or.inl hRp.ne')).tendsto.comp hA
    simpa [Function.comp_def, rseq, one_div,
      Real.rpow_rpow_inv hR.le p.pos.ne'] using hroot
  have hGoodTrace (j : ℕ) := (hseqGood j).2
  have hprofile (j : ℕ) :
      sseq j ∈ Ioo s (s+H) ∧ 0 < rseq j ∧ rseq j ≤ R ∧
        (rseq j)^p.val = R^p.val-(sseq j-s)/(K*ω^(2-p.val)) ∧
        sseq j+K*ω^(2-p.val)*(rseq j)^p.val=s+H ∧
        MemLp (fun x => u (x,sseq j)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j))) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ t in Ioo (sseq j) (sseq j+h),
            eLpNorm (fun x => u (x,t)-u (x,sseq j)) 2
              (volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j)))) (𝓝[>] 0) (𝓝 0) := by
    have hj := (hseqGood j).1
    refine ⟨hj,hrpos j,hrle j,?_,?_,?_⟩
    · simpa only [A,den] using hIdentity j
    · rw [hIdentity]
      dsimp [A,H,den]
      field_simp [hden.ne']
      ring
    · have hball : PParabolic.euclideanBall (n := n) (7*rseq j) ⊆
          PParabolic.euclideanBall (n := n) (7*R) := by
        intro x hx
        change PParabolic.spatialLength x < 7*rseq j at hx
        change PParabolic.spatialLength x < 7*R
        exact lt_of_lt_of_le hx (by nlinarith [hrle j])
      have hmeasure : volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j)) ≤
          volume.restrict (PParabolic.euclideanBall (n := n) (7*R)) :=
        Measure.restrict_mono_set volume hball
      exact ⟨(hGoodTrace j).1.mono_measure hmeasure,
        Wiener.LocalEnergy.Singular.one_sided_l2_average_tendsto_mono_measure hmeasure (hGoodTrace j).2⟩
  let upperSide (j : ℕ) : Prop :=
    ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (rseq j) ×ˢ
        Ioo (sseq j+(s+H-sseq j)/2) (s+H)),
      m+ε*ω ≤ u z ∧ u z ≤ M
  let lowerSide (j : ℕ) : Prop :=
    ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (rseq j) ×ˢ
        Ioo (sseq j+(s+H-sseq j)/2) (s+H)),
      m ≤ u z ∧ u z ≤ M-ε*ω
  have hside : ∀ j, upperSide j ∨ lowerSide j := by
    intro j
    let Hj := K*ω^(2-p.val)*(rseq j)^p.val
    have hHj : 0 < Hj := by
      dsimp [Hj]
      exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos hω _))
        (Real.rpow_pos_of_pos (hrpos j) _)
    have htop : sseq j+Hj = s+H := by
      rw [show Hj = den*(rseq j)^p.val by dsimp [Hj,den]]
      rw [hIdentity j]
      dsimp [A]
      field_simp [hden.ne']
      ring
    have hHjdiff : Hj = s+H-sseq j := by linarith [htop]
    have hball8 : PParabolic.euclideanBall (n := n) (8*rseq j) ⊆
        PParabolic.euclideanBall (n := n) (8*R) := by
      intro x hx
      change PParabolic.spatialLength x < 8*rseq j at hx
      change PParabolic.spatialLength x < 8*R
      exact lt_of_lt_of_le hx (by nlinarith [hrle j])
    have hclosure8 : closure (PParabolic.euclideanBall (n := n) (8*rseq j)) ⊆
        closure (PParabolic.euclideanBall (n := n) (8*R)) := closure_mono hball8
    have hQj : closure (PParabolic.euclideanBall (n := n) (8*rseq j)) ×ˢ
        Icc (sseq j) (sseq j+Hj) ⊆ U := by
      intro z hz
      apply hQ
      exact ⟨hclosure8 hz.1,
        ⟨le_trans (le_of_lt ((hprofile j).1.1)) hz.2.1,
          calc
            z.2 ≤ sseq j+Hj := hz.2.2
            _ = s+H := htop⟩⟩
    have htime : Ioo (sseq j) (sseq j+Hj) ⊆ Ioo s (s+H) := by
      intro t ht
      exact ⟨lt_trans ((hprofile j).1.1) ht.1,
        calc
          t < sseq j+Hj := ht.2
          _ = s+H := htop⟩
    have hBoundsj : ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (8*rseq j) ×ˢ Ioo (sseq j) (sseq j+Hj)),
        m ≤ u z ∧ u z ≤ M :=
      ae_restrict_of_ae_restrict_of_subset
        (prod_mono hball8 htime) hBounds
    have hball7 : PParabolic.euclideanBall (n := n) (7*rseq j) ⊆
        PParabolic.euclideanBall (n := n) (7*R) := by
      intro x hx
      change PParabolic.spatialLength x < 7*rseq j at hx
      change PParabolic.spatialLength x < 7*R
      exact lt_of_lt_of_le hx (by nlinarith [hrle j])
    have hmeasure : volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j)) ≤
        volume.restrict (PParabolic.euclideanBall (n := n) (7*R)) :=
      Measure.restrict_mono_set volume hball7
    have htrace :
        MemLp (fun x => u (x,sseq j)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j))) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ t in Ioo (sseq j) (sseq j+h),
            eLpNorm (fun x => u (x,t)-u (x,sseq j)) 2
              (volume.restrict (PParabolic.euclideanBall (n := n) (7*rseq j))))
          (𝓝[>] 0) (𝓝 0) :=
      ⟨(hGoodTrace j).1.mono_measure hmeasure,
        Wiener.LocalEnergy.Singular.one_sided_l2_average_tendsto_mono_measure hmeasure (hGoodTrace j).2⟩
    obtain ⟨v,J,hmode,hrest⟩ :=
      hGB (rseq j) ω (sseq j) m M (hrpos j) hω hwidth hHj U hU hQj
        u G hu hneg hBoundsj htrace
    rcases hrest with
      ⟨P,z,d,w0,w,hFull,hForced,hWitnessEq,hInit,hW0,hMass,hEvolution,
        hBoundW,hBelowP,hLower,hMassPositive,hHorizon,hCriticalLower,
        hExtension,hPbottom,hGBside,hOneMinus⟩
    have hTopProducer :
        sseq j + K*ω^(2-p.val)*(rseq j)^p.val = s+H := by
      simpa only [Hj] using htop
    have hRadProducer : K*ω^(2-p.val)*(rseq j)^p.val = s+H-sseq j := by
      linarith [hTopProducer]
    have hMidProducer :
        sseq j + (K*ω^(2-p.val)*(rseq j)^p.val)/2 =
          sseq j+(s+H-sseq j)/2 := by
      rw [hRadProducer]
    rcases hGBside with hup | hlo
    · left
      simpa only [hMidProducer, hTopProducer] using hup
    · right
      simpa only [hMidProducer, hTopProducer] using hlo
  let S : Set ℕ := {j | upperSide j}
  by_cases hS : S.Infinite
  · let idx : ℕ → ℕ := Nat.nth (fun j => j ∈ S)
    have hSpred : (Set.ofPred (fun j => j ∈ S)).Infinite := by
      change S.Infinite
      exact hS
    have hidx : StrictMono idx := by
      exact Nat.nth_strictMono hSpred
    have hidxS (j : ℕ) : idx j ∈ S := by
      exact Nat.nth_mem_of_infinite hSpred j
    have hidxTop : Tendsto idx atTop atTop := hidx.tendsto_atTop
    have hsChosen : Tendsto (fun j => sseq (idx j)) atTop (𝓝 s) :=
      hseqTend.comp hidxTop
    have hrChosen : Tendsto (fun j => rseq (idx j)) atTop (𝓝 R) :=
      hseqR.comp hidxTop
    have hAntiChosen : StrictAnti (fun j => sseq (idx j)) := by
      intro a b hab
      exact hAnti (hidx hab)
    have hMonoChosen : Monotone (fun j => rseq (idx j)) :=
      hMon.comp hidx.monotone
    have hUpperChosen (j : ℕ) : upperSide (idx j) := by
      simpa only [S, Set.mem_ofPred_eq] using hidxS j
    refine ⟨fun j => sseq (idx j), fun j => rseq (idx j),
      hAntiChosen, hMonoChosen, hsChosen, hrChosen, ?_, ?_⟩
    · intro j
      exact hprofile (idx j)
    · left
      constructor
      · exact hUpperChosen
      · exact Wiener.LocalEnergy.Singular.ae_of_approaching_ball_time_cylinders hrChosen hsChosen
          (fun z => m+ε*ω ≤ u z ∧ u z ≤ M) hUpperChosen
  · have hFinite : S.Finite := by
      by_contra hnot
      exact hS hnot
    have hComp : Sᶜ.Infinite := hFinite.infinite_compl
    let idx : ℕ → ℕ := Nat.nth (fun j => j ∈ Sᶜ)
    have hCpred : (Set.ofPred (fun j => j ∈ Sᶜ)).Infinite := by
      change Sᶜ.Infinite
      exact hComp
    have hidx : StrictMono idx := by
      exact Nat.nth_strictMono hCpred
    have hidxComp (j : ℕ) : idx j ∈ Sᶜ :=
      Nat.nth_mem_of_infinite hCpred j
    have hidxTop : Tendsto idx atTop atTop := hidx.tendsto_atTop
    have hsChosen : Tendsto (fun j => sseq (idx j)) atTop (𝓝 s) :=
      hseqTend.comp hidxTop
    have hrChosen : Tendsto (fun j => rseq (idx j)) atTop (𝓝 R) :=
      hseqR.comp hidxTop
    have hAntiChosen : StrictAnti (fun j => sseq (idx j)) := by
      intro a b hab
      exact hAnti (hidx hab)
    have hMonoChosen : Monotone (fun j => rseq (idx j)) :=
      hMon.comp hidx.monotone
    have hLowerChosen (j : ℕ) : lowerSide (idx j) := by
      have hnot : ¬ upperSide (idx j) := by
        simpa only [Set.mem_compl_iff, S, Set.mem_ofPred_eq] using hidxComp j
      rcases hside (idx j) with hup | hlo
      · exact (hnot hup).elim
      · exact hlo
    refine ⟨fun j => sseq (idx j), fun j => rseq (idx j),
      hAntiChosen, hMonoChosen, hsChosen, hrChosen, ?_, ?_⟩
    · intro j
      exact hprofile (idx j)
    · right
      constructor
      · exact hLowerChosen
      · exact Wiener.LocalEnergy.Singular.ae_of_approaching_ball_time_cylinders hrChosen hsChosen
          (fun z => m ≤ u z ∧ u z ≤ M-ε*ω) hLowerChosen
end Wiener.LocalEnergy.Singular
