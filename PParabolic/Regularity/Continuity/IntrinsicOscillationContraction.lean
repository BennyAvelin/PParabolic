/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
import PParabolic.Regularity.Continuity.DRPOS
import PParabolic.Regularity.Continuity.TranslatedEnergyTrace
import PParabolic.Regularity.Continuity.OscillationDonorSlices
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

namespace Wiener.Resolutivity.Regularity

open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology

private theorem dr9_fourth_rpow (x q : ℝ) (hx : 0 < x) :
    (x / 4) ^ q = x ^ q * (4 : ℝ) ^ (-q) := by
  have hdiv : x / 4 = x * (4 : ℝ)⁻¹ := by ring
  rw [hdiv, Real.mul_rpow (le_of_lt hx) (by norm_num), Real.inv_rpow (by norm_num)]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4) q]

private theorem dr9_pos_time_match (p : PParabolic.Exponent)
    (eta delta b omega r : ℝ) (heta : 0 < eta) (homega : 0 < omega) :
    (if 2 < p.val then
        b ^ (p.val - 2) * (eta * (omega / 4)) ^ (2 - p.val) * delta * r ^ p.val
      else if p.val = 2 then delta * r ^ (2 : ℝ)
      else delta * (omega / 4) ^ (2 - p.val) * r ^ p.val) =
      (2 * (if 2 < p.val then
        b ^ (p.val - 2) * eta ^ (2 - p.val) * delta else delta) *
        4 ^ (p.val - 2) * omega ^ (2 - p.val) * r ^ p.val) / 2 := by
  by_cases hp : 2 < p.val
  · simp only [if_pos hp]
    rw [Real.mul_rpow (le_of_lt heta) (by positivity : 0 ≤ omega / 4)]
    rw [dr9_fourth_rpow omega (2 - p.val) homega]
    ring_nf
  · by_cases hp2 : p.val = 2
    · simp [hp2, Real.rpow_zero]
      ring_nf
    · simp only [if_neg hp, if_neg hp2]
      rw [dr9_fourth_rpow omega (2 - p.val) homega]
      ring_nf

private theorem dr9_zero_oscillation_from_bounds {n : ℕ}
    (beta : ℝ) (hbeta : beta < 1)
    (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n) (e m r H : ℝ)
    (hr : 0 < r) (hH : 0 < H)
    (houter : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m) :
    ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e), u z = m := by
  have heq : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), u z = m := by
    filter_upwards [houter] with z hz
    exact le_antisymm hz.2 hz.1
  have hcubeSub : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y := by
    intro x hx i
    exact lt_of_lt_of_le (hx i) (by nlinarith [hr])
  have htimeSub : Ioo (e-beta*H) e ⊆ Ioo (e-H) e := by
    intro t ht
    constructor
    · nlinarith [hbeta,hH,ht.1]
    · exact ht.2
  have hsubset : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e ⊆
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e := by
    intro z hz
    exact ⟨hcubeSub hz.1,htimeSub hz.2⟩
  exact heq.filter_mono (ae_mono (Measure.restrict_mono hsubset le_rfl))

private theorem dr9_lp_one_norm_eq_setIntegral {n : ℕ} (D : Set (PParabolic.Space n))
    (f : Lp ℝ 1 (volume.restrict D)) :
    ‖f‖ = ∫ x in D, |(f : PParabolic.Space n → ℝ) x| := by
  have hq0 : (1 : ℝ≥0∞) ≠ 0 := by norm_num
  have hqtop : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable f)]
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, Real.norm_eq_abs]

private theorem dr9_restrict_real_eq_inter {n : ℕ} (D A : Set (PParabolic.Space n))
    (hD : MeasurableSet D) :
    (volume.restrict D).real A = volume.real (D ∩ A) := by
  rw [Measure.real_def, Measure.real_def, Measure.restrict_apply' hD,
    Set.inter_comm]

private theorem dr9_l1_right_time_trace_of_average {n : ℕ}
    (D : Set (PParabolic.Space n))
    (F : ℝ → Lp ℝ 1 (volume.restrict D)) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hFint : IntegrableOn F (Ioo a b) volume)
    (hFsec : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t))
    (s : ℝ) (hs : s ∈ Ioo a b)
    (hFs : (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,s))
    (J : Set ℝ) (hJ : Ioo a b ⊆ J)
    (hLeb : Tendsto
      (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t - F s‖)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
      ∀ h : ℝ, 0 < h → h < d →
        (∫ t in Ioo s (s+h), ∫ x in D,
          |u (x,t)-u (x,s)|) < eps*h := by
  have hFdiffInt : Integrable (fun t : ℝ => F t-F s)
      (volume.restrict (Ioo a b)) := by
    exact hFint.sub (integrable_const _)
  have hgInt : Integrable (fun t : ℝ => ‖F t-F s‖)
      (volume.restrict (Ioo a b)) := hFdiffInt.norm
  intro eps heps
  have hnear : ∀ᶠ rho : ℝ in 𝓝[>] 0,
      (⨍ t in Metric.closedBall s rho, ‖J.indicator F t-F s‖) < eps/4 := by
    have hball := (Metric.tendsto_nhds.1 hLeb (eps/4) (by positivity))
    filter_upwards [hball] with rho hrho
    have hdist : |(⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t-F s‖) - 0| < eps/4 := by
      simpa only [Real.dist_eq, sub_zero] using hrho
    simpa using (abs_lt.mp hdist).2
  rcases Metric.nhdsWithin_basis_ball.mem_iff.mp hnear with
    ⟨d0,hd0,hd0spec⟩
  let d : ℝ := min d0 (min (s-a) (b-s))
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min hd0 (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
  refine ⟨d,hd,?_⟩
  intro h hh hhd
  have hhd0 : h < d0 := lt_of_lt_of_le hhd (min_le_left _ _)
  have hleft : h < s-a := lt_of_lt_of_le hhd
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hright : h < b-s := lt_of_lt_of_le hhd
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hmeanIndicator :
      (⨍ t in Metric.closedBall s h, ‖J.indicator F t-F s‖) < eps/4 := by
    apply hd0spec
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]
      exact hhd0
    · exact hh
  let B : Set ℝ := Metric.closedBall s h
  have hBsub : B ⊆ Ioo a b := by
    intro t ht
    change t ∈ Metric.closedBall s h at ht
    rw [Real.closedBall_eq_Icc] at ht
    constructor <;> nlinarith [ht.1,ht.2,hleft,hright,hs.1,hs.2]
  have hIooSub : Ioo s (s+h) ⊆ B := by
    intro t ht
    change t ∈ Metric.closedBall s h
    rw [Real.closedBall_eq_Icc]
    rcases ht with ⟨hst,hth⟩
    constructor <;> linarith
  have hFIndicatorAE : (fun t : ℝ => ‖J.indicator F t-F s‖) =ᵐ[
      volume.restrict B] fun t => ‖F t-F s‖ := by
    filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet)]
      with t ht
    have hJt : t ∈ J := hJ (hBsub ht)
    simp only [Set.indicator_of_mem hJt]
  have hmeanEq : (⨍ t in B, ‖J.indicator F t-F s‖) =
      (⨍ t in B, ‖F t-F s‖) := by
    rw [MeasureTheory.average_eq, MeasureTheory.average_eq]
    congr 1
    exact integral_congr_ae hFIndicatorAE
  have hvol : (volume.restrict B).real Set.univ = 2*h := by
    dsimp [B]
    rw [Measure.real_def, Measure.restrict_apply_univ,
      Real.closedBall_eq_Icc, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ (s+h)-(s-h))]
    ring
  have hmeanFormula : (⨍ t in B, ‖F t-F s‖) =
      (2*h)⁻¹ * ∫ t in B, ‖F t-F s‖ := by
    rw [MeasureTheory.average_eq]
    simp only [smul_eq_mul]
    rw [hvol]
  have hmean : (⨍ t in B, ‖F t-F s‖) < eps/4 := by
    rw [← hmeanEq]
    exact hmeanIndicator
  have hIntegralB : (∫ t in B, ‖F t-F s‖) < eps*h/2 := by
    have hmul := mul_lt_mul_of_pos_left hmean (by positivity : 0 < 2*h)
    rw [hmeanFormula] at hmul
    field_simp [ne_of_gt (by positivity : 0 < 2*h)] at hmul
    nlinarith
  have hBint : IntegrableOn (fun t : ℝ => ‖F t-F s‖) B volume :=
    hgInt.mono_measure (Measure.restrict_mono hBsub le_rfl)
  have hclosedControl : ∫ t in Ioo s (s+h), ‖F t-F s‖ ≤
      ∫ t in B, ‖F t-F s‖ := by
    apply MeasureTheory.setIntegral_mono_set hBint
    · exact ae_of_all _ (fun t => norm_nonneg _)
    · exact Filter.Eventually.of_forall hIooSub
  have hsmallSub : Ioo s (s+h) ⊆ Ioo a b := hIooSub.trans hBsub
  have hFsecSub : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)),
      (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t) :=
    hFsec.filter_mono (ae_mono (Measure.restrict_mono hsmallSub le_rfl))
  have hinnerEq : (fun t : ℝ => ∫ x in D, |u (x,t)-u (x,s)|) =ᵐ[
      volume.restrict (Ioo s (s+h))] fun t => ‖F t-F s‖ := by
    filter_upwards [hFsecSub] with t hFt
    have hdiff : (F t-F s : Lp ℝ 1 (volume.restrict D)) =ᵐ[
        volume.restrict D] fun x => u (x,t)-u (x,s) := by
      filter_upwards [Lp.coeFn_sub (F t) (F s),hFt,hFs] with x hsub ht hsx
      simp only [hsub,Pi.sub_apply,ht,hsx]
    symm
    rw [dr9_lp_one_norm_eq_setIntegral D (F t-F s)]
    apply integral_congr_ae
    filter_upwards [hdiff] with x hx
    simp only [hx]
  have htimeEq : (∫ t in Ioo s (s+h),
      ∫ x in D, |u (x,t)-u (x,s)|) =
      ∫ t in Ioo s (s+h), ‖F t-F s‖ := by
    exact integral_congr_ae hinnerEq
  calc
    (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u (x,s)|) =
        ∫ t in Ioo s (s+h), ‖F t-F s‖ := htimeEq
    _ ≤ ∫ t in B, ‖F t-F s‖ := hclosedControl
    _ < eps*h := by nlinarith [hIntegralB,heps,hh]

private def dr9_l1_restrict_profile {n : ℕ} {D E : Set (PParabolic.Space n)}
    (hED : E ⊆ D) (hEmeas : MeasurableSet E)
    (F : ℝ → Lp ℝ 1 (volume.restrict D)) :
    ℝ → Lp ℝ 1 (volume.restrict E) := fun t =>
  MemLp.toLp (F t : PParabolic.Space n → ℝ) (by
    have hmem0 : MemLp (F t : PParabolic.Space n → ℝ) 1
        ((volume.restrict D).restrict E) := (Lp.memLp (F t)).restrict E
    have hmeasure : (volume.restrict D).restrict E = volume.restrict E := by
      rw [Measure.restrict_restrict hEmeas]
      congr 1
      exact Set.inter_eq_left.mpr hED
    rw [← hmeasure]
    exact hmem0)

private theorem dr9_l1_restrict_profile_coe {n : ℕ} {D E : Set (PParabolic.Space n)}
    (hED : E ⊆ D) (hEmeas : MeasurableSet E)
    (F : ℝ → Lp ℝ 1 (volume.restrict D)) (t : ℝ) :
    (dr9_l1_restrict_profile hED hEmeas F t : PParabolic.Space n → ℝ) =ᵐ[
      volume.restrict E] (F t : PParabolic.Space n → ℝ) := by
  dsimp [dr9_l1_restrict_profile]
  exact MemLp.coeFn_toLp _

private theorem dr9_l1_restrict_profile_norm_le {n : ℕ} {D E : Set (PParabolic.Space n)}
    (hED : E ⊆ D) (hEmeas : MeasurableSet E)
    (F : ℝ → Lp ℝ 1 (volume.restrict D)) (s t : ℝ) :
    ‖dr9_l1_restrict_profile hED hEmeas F t -
      dr9_l1_restrict_profile hED hEmeas F s‖ ≤ ‖F t-F s‖ := by
  have hbigSub : ((F t-F s : Lp ℝ 1 (volume.restrict D)) : PParabolic.Space n → ℝ) =ᵐ[
      volume.restrict E] (fun x => (F t : PParabolic.Space n → ℝ) x - (F s : PParabolic.Space n → ℝ) x) := by
    exact (Lp.coeFn_sub (F t) (F s)).filter_mono
      (ae_mono (Measure.restrict_mono hED le_rfl))
  have hdiff : (dr9_l1_restrict_profile hED hEmeas F t -
      dr9_l1_restrict_profile hED hEmeas F s : Lp ℝ 1 (volume.restrict E)) =ᵐ[
      volume.restrict E] fun x =>
        ((F t-F s : Lp ℝ 1 (volume.restrict D)) : PParabolic.Space n → ℝ) x := by
    filter_upwards [Lp.coeFn_sub
        (dr9_l1_restrict_profile hED hEmeas F t)
        (dr9_l1_restrict_profile hED hEmeas F s),
      dr9_l1_restrict_profile_coe hED hEmeas F t,
      dr9_l1_restrict_profile_coe hED hEmeas F s,
      hbigSub] with x hsub ht hs hb
    calc
      (dr9_l1_restrict_profile hED hEmeas F t -
          dr9_l1_restrict_profile hED hEmeas F s : Lp ℝ 1 (volume.restrict E)) x =
          (dr9_l1_restrict_profile hED hEmeas F t : PParabolic.Space n → ℝ) x -
            (dr9_l1_restrict_profile hED hEmeas F s : PParabolic.Space n → ℝ) x := by
              simpa only [Pi.sub_apply] using hsub
      _ = (F t : PParabolic.Space n → ℝ) x - (F s : PParabolic.Space n → ℝ) x := by rw [ht, hs]
      _ = ((F t-F s : Lp ℝ 1 (volume.restrict D)) : PParabolic.Space n → ℝ) x := hb.symm
  have hbigSubD : ((F t-F s : Lp ℝ 1 (volume.restrict D)) :
      PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (fun x => (F t : PParabolic.Space n → ℝ) x - (F s : PParabolic.Space n → ℝ) x) :=
    Lp.coeFn_sub (F t) (F s)
  have hDint : Integrable (fun x : PParabolic.Space n =>
      |(F t : PParabolic.Space n → ℝ) x - (F s : PParabolic.Space n → ℝ) x|)
      (volume.restrict D) := by
    have hdiffInt0 : Integrable ((F t-F s : Lp ℝ 1 (volume.restrict D)) :
        PParabolic.Space n → ℝ) (volume.restrict D) :=
      memLp_one_iff_integrable.mp (Lp.memLp (F t-F s))
    have hdiffInt := hdiffInt0.congr hbigSubD
    simpa only [Real.norm_eq_abs] using hdiffInt.norm
  calc
    ‖dr9_l1_restrict_profile hED hEmeas F t -
        dr9_l1_restrict_profile hED hEmeas F s‖ =
        ∫ x in E, |(dr9_l1_restrict_profile hED hEmeas F t -
          dr9_l1_restrict_profile hED hEmeas F s : Lp ℝ 1 (volume.restrict E)) x| :=
      dr9_lp_one_norm_eq_setIntegral E _
    _ = ∫ x in E, |(F t-F s : PParabolic.Space n → ℝ) x| := by
          apply integral_congr_ae
          filter_upwards [hdiff, hbigSub] with x hsmall hbig
          simpa only [Pi.sub_apply] using congrArg abs (hsmall.trans hbig)
    _ ≤ ∫ x in D, |(F t : PParabolic.Space n → ℝ) x - (F s : PParabolic.Space n → ℝ) x| := by
      apply MeasureTheory.setIntegral_mono_set hDint
      · exact ae_of_all _ (fun x => abs_nonneg _)
      · exact Filter.Eventually.of_forall hED
    _ = ∫ x in D, |((F t-F s : Lp ℝ 1 (volume.restrict D)) :
          PParabolic.Space n → ℝ) x| := by
      apply integral_congr_ae
      filter_upwards [hbigSubD] with x hx
      rw [hx]
    _ = ‖F t-F s‖ := (dr9_lp_one_norm_eq_setIntegral D (F t-F s)).symm

private theorem dr9_l1_restrict_average_tendsto {n : ℕ}
    {D E : Set (PParabolic.Space n)} (hED : E ⊆ D) (hEmeas : MeasurableSet E)
    (F : ℝ → Lp ℝ 1 (volume.restrict D)) (a b : ℝ)
    (hFint : IntegrableOn F (Ioo a b) volume)
    (hFsmallInt : IntegrableOn (dr9_l1_restrict_profile hED hEmeas F)
      (Ioo a b) volume) (s : ℝ) (hs : s ∈ Ioo a b)
    (J : Set ℝ) (hJ : Ioo a b ⊆ J)
    (hLeb : Tendsto
      (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t-F s‖)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
      ‖J.indicator (dr9_l1_restrict_profile hED hEmeas F) t -
        dr9_l1_restrict_profile hED hEmeas F s‖)
      (𝓝[>] 0) (𝓝 0) := by
  let Fsmall := dr9_l1_restrict_profile hED hEmeas F
  have hsmallInt : IntegrableOn Fsmall (Ioo a b) volume := hFsmallInt
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hsmall := fun rho =>
    ⨍ t in Metric.closedBall s rho,
      ‖J.indicator Fsmall t-Fsmall s‖
  let hbig := fun rho =>
    ⨍ t in Metric.closedBall s rho, ‖J.indicator F t-F s‖
  have hsmallNonneg : ∀ᶠ rho : ℝ in 𝓝[>] 0, 0 ≤ hsmall rho := by
    filter_upwards [] with rho
    change 0 ≤ ⨍ t in Metric.closedBall s rho,
      ‖J.indicator Fsmall t-Fsmall s‖
    rw [MeasureTheory.average_eq]
    simp only [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun t => norm_nonneg _)
  have hsmallLe : ∀ᶠ rho : ℝ in 𝓝[>] 0, hsmall rho ≤ hbig rho := by
    have hradius : ∀ᶠ rho : ℝ in 𝓝[>] 0,
        rho < min (s-a) (b-s) := by
      exact (eventually_lt_nhds
        (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))).filter_mono
          nhdsWithin_le_nhds
    filter_upwards [hradius, self_mem_nhdsWithin] with rho hrho hρpos
    let B : Set ℝ := Metric.closedBall s rho
    have hBsub : B ⊆ Ioo a b := by
      intro t ht
      change t ∈ Metric.closedBall s rho at ht
      rw [Real.closedBall_eq_Icc] at ht
      constructor
      · have hleft : a < s-rho := by
          have hρa := (lt_of_lt_of_le hrho (min_le_left _ _))
          linarith
        exact lt_of_lt_of_le hleft ht.1
      · have hright : s+rho < b := by
          have hρb := (lt_of_lt_of_le hrho (min_le_right _ _))
          linarith
        exact lt_of_le_of_lt ht.2 hright
    have hsmallAE : (fun t : ℝ => ‖J.indicator Fsmall t-Fsmall s‖) =ᵐ[
        volume.restrict B] fun t => ‖Fsmall t-Fsmall s‖ := by
      filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet)]
        with t ht
      have htJ := hJ (hBsub ht)
      simp only [Set.indicator_of_mem htJ]
    have hbigAE : (fun t : ℝ => ‖J.indicator F t-F s‖) =ᵐ[
        volume.restrict B] fun t => ‖F t-F s‖ := by
      filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet)]
        with t ht
      have htJ := hJ (hBsub ht)
      simp only [Set.indicator_of_mem htJ]
    have hsmallBint : Integrable (fun t : ℝ => ‖Fsmall t-Fsmall s‖)
        (volume.restrict B) := by
      have hI : Integrable (fun t : ℝ => ‖Fsmall t-Fsmall s‖)
          (volume.restrict (Ioo a b)) :=
        (hsmallInt.sub (integrable_const _)).norm
      exact hI.mono_measure (Measure.restrict_mono hBsub le_rfl)
    have hbigBint : Integrable (fun t : ℝ => ‖F t-F s‖)
        (volume.restrict B) := by
      have hI : Integrable (fun t : ℝ => ‖F t-F s‖)
          (volume.restrict (Ioo a b)) :=
        (hFint.sub (integrable_const _)).norm
      exact hI.mono_measure (Measure.restrict_mono hBsub le_rfl)
    have hsmallIntegralLe :
        (∫ t in B, ‖Fsmall t-Fsmall s‖) ≤
          ∫ t in B, ‖F t-F s‖ := by
      apply integral_mono_ae hsmallBint hbigBint
      filter_upwards [] with t
      exact dr9_l1_restrict_profile_norm_le hED hEmeas F s t
    have hmeanSmallEq : hsmall rho =
        ⨍ t in B, ‖Fsmall t-Fsmall s‖ := by
      change (⨍ t in Metric.closedBall s rho,
        ‖J.indicator Fsmall t-Fsmall s‖) = _
      rw [show Metric.closedBall s rho = B from rfl]
      rw [MeasureTheory.average_eq, MeasureTheory.average_eq]
      congr 1
      exact integral_congr_ae hsmallAE
    have hmeanBigEq : hbig rho =
        ⨍ t in B, ‖F t-F s‖ := by
      change (⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t-F s‖) = _
      rw [show Metric.closedBall s rho = B from rfl]
      rw [MeasureTheory.average_eq, MeasureTheory.average_eq]
      congr 1
      exact integral_congr_ae hbigAE
    rw [hmeanSmallEq, hmeanBigEq, MeasureTheory.average_eq,
      MeasureTheory.average_eq]
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hsmallIntegralLe
      (inv_nonneg.mpr measureReal_nonneg)
  have hsmallNonneg' : ∀ᶠ rho : ℝ in 𝓝[>] 0, 0 ≤
      (⨍ t in Metric.closedBall s rho,
        ‖J.indicator Fsmall t-Fsmall s‖) := by
    simpa [hsmall] using hsmallNonneg
  have hsmallLe' : ∀ᶠ rho : ℝ in 𝓝[>] 0,
      (⨍ t in Metric.closedBall s rho,
        ‖J.indicator Fsmall t-Fsmall s‖) ≤
      (⨍ t in Metric.closedBall s rho, ‖J.indicator F t-F s‖) := by
    simpa [hsmall,hbig] using hsmallLe
  exact tendsto_const_nhds.squeeze' hLeb hsmallNonneg' hsmallLe' 

section DR9Step3

private theorem dr9_step3_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
 :
    ∃ eta delta epsilon b : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)),
            0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2 : ℝ) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z) ∧
      ∃ K beta theta : ℝ,
        K = 2 * (if 2 < p.val then
          b ^ (p.val-2) * eta ^ (2-p.val) * delta else delta) *
          4 ^ (p.val-2) ∧
        beta = (1-(if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon))/2 ∧
        theta = 1-eta/4 ∧
        0 < K ∧ 0 < beta ∧ beta < 1 ∧ 0 < theta ∧ theta < 1 ∧
        (∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
          (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSolution p U u)
          (y : PParabolic.Space n) (e m r omega : ℝ) (_hr : 0 < r) (_homega : 0 < omega),
          let H : ℝ := K * omega ^ (2-p.val) * r ^ p.val
          (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
          (houter : ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
            m ≤ u z ∧ u z ≤ m+omega) →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
          ∃ (s : ℕ → ℝ) (v : PParabolic.Space n × ℝ → ℝ),
            (v = (fun z => u z-m) ∨ v = (fun z => m+omega-u z)) ∧
            ((v = (fun z => u z-m) ∧
                PParabolic.IsWeakSupersolutionWith p U
                  (fun z => u z-m) G) ∨
              (v = (fun z => m+omega-u z) ∧
                PParabolic.IsWeakSupersolutionWith p U
                  (fun z => m+omega-u z) (fun z => -G z))) ∧
            StrictMono s ∧ Tendsto s atTop (𝓝 (e-H/2)) ∧
            (∀ j, e-H < s j ∧ s j < e-H/2) ∧
            (∀ᵐ t₀ ∂volume.restrict (Ioo (e-H) (e-H/2)),
              (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y),
                m ≤ u (x,t₀) ∧ u (x,t₀) ≤ m+omega) ∧
              ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
                ∀ h : ℝ, 0 < h → h < d →
                  (∫ tau in Ioo t₀ (t₀+h), ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y,
                    |u (x,tau)-u (x,t₀)|) < eps*h) ∧
            (∀ j, ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y),
              (omega/2 ≤ u (x,s j)-m) ∨
                (omega/2 ≤ m+omega-u (x,s j))) ∧
            (∀ j, volume.real
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y ∩ {x | omega/4 ≤ v (x,s j)}) ≥
              (1/2:ℝ) * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y)).toReal) ∧
            (∀ j, Integrable (fun x : PParabolic.Space n => v (x,s j))
              (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y))) ∧
            (∀ j, ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
              ∀ h : ℝ, 0 < h → h < d →
                (∫ t in Ioo (s j) (s j+h), ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y,
                  |v (x,t)-v (x,s j)|) < eps*h) ∧
            PParabolic.IsWeakSupersolution p U v ∧
            (∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ v z) ∧
            (∀ j, e-H < s j ∧ s j+H/2 < e) ∧
            (∀ j, closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (s j) (s j+H/2) ⊆ U) ∧
            (∀ j, ∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (s j) (s j+H/2)), 0 ≤ v z) ∧
            (∀ j, ∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ
                Ioo (s j+(if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon)*(H/2))
                  (s j+H/2)),
              eta*(omega/4) ≤ v z) ∧
            (∀ t, e-beta*H < t → t < e →
              ∃ j, s j+(if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon)*(H/2) < t ∧
                t < s j+H/2) ∧
            Ioo (e-(1-(if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon))*(H/2)) e =
              Ioo (e-beta*H) e ∧
            (∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
              eta*(omega/4) ≤ v z) ∧
            ((v = (fun z => u z-m)) →
              ∀ᵐ z ∂volume.restrict
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
                m+eta*omega/4 ≤ u z ∧ u z ≤ m+omega) ∧
            ((v = (fun z => m+omega-u z)) →
              ∀ᵐ z ∂volume.restrict
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
                m ≤ u z ∧ u z ≤ m+omega-eta*omega/4) ∧
            (∃ a b : ℝ, b-a=theta*omega ∧
              ∀ᵐ z ∂volume.restrict
                (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
                a ≤ u z ∧ u z ≤ b)) ∧
        (∀ (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n) (e m r H : ℝ),
          0 < r → 0 < H →
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
            m ≤ u z ∧ u z ≤ m) →
          ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e), u z = m) := by
  obtain ⟨eta,delta,epsilon,b,c,lambda,K,beta,vartheta,hnum,hmain⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_step2 hn p
  rcases hnum with ⟨heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hb,hcpos,
    hlam0,hlambda1,hKpos,hbetapos,hbetalt,hvartheta0,hvartheta1,hc,hscale,
    hlambda,hpos,hKsource,hbetasource,hvartheta,hclock⟩
  let theta : ℝ := vartheta
  have htheta : theta = 1-eta/4 := by simpa [theta] using hvartheta
  have hK : K = 2 * (if 2 < p.val then
      b ^ (p.val-2) * eta ^ (2-p.val) * delta else delta) *
      4^(p.val-2) := by
    rw [hKsource,hc]
  have hbetaposOut : 0 < beta := hbetapos
  have hthetaposit : 0 < theta := by simpa [theta] using hvartheta0
  have hthetaless : theta < 1 := by simpa [theta] using hvartheta1
  refine ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hb,hpos,K,beta,theta,hK,?_,?_,hKpos,hbetaposOut,hbetalt,
    hthetaposit,hthetaless,?_,?_⟩
  · rw [hbetasource,hlambda]
  · exact htheta
  · intro U hU u hu y e m r omega hr homega
    dsimp only
    intro hcover houter
    let H : ℝ := K*omega^(2-p.val)*r^p.val
    have hHpos : 0 < H := by dsimp [H]; positivity
    have hstep := hmain omega homega r hr H rfl U hU u hu y e m hcover houter
    rcases hstep with ⟨G,hG,hcube16,hcube1,F,hgoodF,s0,k,hs0Strict,
      hs0Limit,hAt,hk,hSign⟩
    let s : ℕ → ℝ := fun j => s0 (k j)
    have hsmono : StrictMono s := hs0Strict.comp hk
    have hslim : Tendsto s atTop (𝓝 (e-H/2)) :=
      hs0Limit.comp hk.tendsto_atTop
    let plusFn : PParabolic.Space n × ℝ → ℝ := fun z => u z-m
    let minusFn : PParabolic.Space n × ℝ → ℝ := fun z => m+omega-u z
    let PlusProps : Prop :=
      (∀ j, (volume.restrict (Metric.ball y r)).real
        {x | omega/2 ≤ u (x,s0 (k j))-m} ≥
          (volume.restrict (Metric.ball y r)).real Set.univ / 2) ∧
      PParabolic.IsWeakSupersolutionWith p U plusFn G ∧
      PParabolic.IsWeakSupersolution p U plusFn ∧
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ plusFn z) ∧
      (∀ j, (volume.restrict (Metric.ball y r)).real
        {x | omega/4 ≤ u (x,s0 (k j))-m} ≥
          (volume.restrict (Metric.ball y r)).real Set.univ / 2)
    let MinusProps : Prop :=
      (∀ j, (volume.restrict (Metric.ball y r)).real
        {x | omega/2 ≤ m+omega-u (x,s0 (k j))} ≥
          (volume.restrict (Metric.ball y r)).real Set.univ / 2) ∧
      PParabolic.IsWeakSupersolutionWith p U minusFn (fun z => -G z) ∧
      PParabolic.IsWeakSupersolution p U minusFn ∧
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ minusFn z) ∧
      (∀ j, (volume.restrict (Metric.ball y r)).real
        {x | omega/4 ≤ m+omega-u (x,s0 (k j))} ≥
          (volume.restrict (Metric.ball y r)).real Set.univ / 2)
    have hSignExists : ∃ w : PParabolic.Space n × ℝ → ℝ,
        (w = plusFn ∧ PlusProps) ∨ (w = minusFn ∧ MinusProps) := by
      rcases hSign with hp | hm
      · exact ⟨plusFn, Or.inl ⟨rfl,hp⟩⟩
      · exact ⟨minusFn, Or.inr ⟨rfl,hm⟩⟩
    let v : PParabolic.Space n × ℝ → ℝ := Classical.choose hSignExists
    have hvData := Classical.choose_spec hSignExists
    have hvsign : v = (fun z => u z-m) ∨ v = (fun z => m+omega-u z) := by
      rcases hvData with ⟨hv,hp⟩ | ⟨hv,hm⟩
      · exact Or.inl (by simpa [plusFn] using hv)
      · exact Or.inr (by simpa [minusFn] using hv)
    have hvsup : PParabolic.IsWeakSupersolution p U v := by
      rcases hvData with ⟨hv,hp⟩ | ⟨hv,hm⟩
      · rcases hp with ⟨_,_,hweak,_,_⟩
        simpa [v,hv] using hweak
      · rcases hm with ⟨_,_,hweak,_,_⟩
        simpa [v,hv] using hweak
    have hvnonneg : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ v z := by
      rcases hvData with ⟨hv,hp⟩ | ⟨hv,hm⟩
      · rcases hp with ⟨_,_,_,hn,_⟩
        simpa [v,hv] using hn
      · rcases hm with ⟨_,_,_,hn,_⟩
        simpa [v,hv] using hn
    have hsrange : ∀ j, e-H < s j ∧ s j < e-H/2 := by
      intro j
      rcases hAt (k j) with ⟨hrange,_,_,_,_,_⟩
      simpa [s] using hrange
    have hcoverHalf : ∀ j, ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y),
        (omega/2 ≤ u (x,s j)-m) ∨ (omega/2 ≤ m+omega-u (x,s j)) := by
      intro j
      rcases hAt (k j) with ⟨_,_,_,_,hhalf,_⟩
      simpa [s,hcube1] using hhalf
    let aTime : ℝ := e-H
    let bTime : ℝ := e-H/2
    have habTime : aTime < bTime := by dsimp [aTime,bTime]; linarith
    have hclosure16 : closure (PParabolic.spaceTimeCylinder
        (Metric.ball y (16*r)) aTime bTime) =
        Metric.closedBall y (16*r) ×ˢ Icc aTime bTime := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq,
        closure_ball y (ne_of_gt (by positivity : 0 < 16*r)),
        closure_Ioo habTime.ne]
    have hcompact16 : IsCompact (closure (PParabolic.spaceTimeCylinder
        (Metric.ball y (16*r)) aTime bTime)) := by
      rw [hclosure16]
      exact (isCompact_closedBall y (16*r)).prod isCompact_Icc
    have hcontain16 : closure (PParabolic.spaceTimeCylinder
        (Metric.ball y (16*r)) aTime bTime) ⊆ U := by
      rw [hclosure16]
      intro z hz
      apply hcover
      refine ⟨?_, ?_⟩
      · rw [hcube16, closure_ball y (ne_of_gt (by positivity : 0 < 16*r))]
        exact hz.1
      · constructor
        · exact hz.2.1
        · exact le_trans hz.2.2 (by dsimp [bTime]; linarith)
    have hEnergy16 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (Metric.ball y (16*r)) aTime bTime u G :=
      hG.2 (Metric.ball y (16*r)) Metric.isOpen_ball aTime bTime habTime
        hcompact16 hcontain16
    obtain ⟨Fenergy16,hFenergy16Int,hFenergy16Sec,_,_,hFenergy16Unique⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace p
        (Metric.ball y (16*r)) (Metric.isBounded_ball) aTime bTime u G hEnergy16
    have hFsecHalf : ∀ᵐ t ∂volume.restrict (Ioo aTime bTime),
        (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
          fun x => u (x,t) := by
      filter_upwards [hgoodF] with t ht
      exact ht.2.1
    have hFenergyEq : F =ᵐ[volume.restrict (Ioo aTime bTime)] Fenergy16 :=
      hFenergy16Unique F hFsecHalf
    have hFint : IntegrableOn F (Ioo aTime bTime) volume :=
      hFenergy16Int.congr_fun_ae hFenergyEq.symm
    have hballSub : Metric.ball y r ⊆ Metric.ball y (16*r) :=
      Metric.ball_subset_ball (by nlinarith [hr])
    let Fsmall : ℝ → Lp ℝ 1 (volume.restrict (Metric.ball y r)) :=
      dr9_l1_restrict_profile hballSub Metric.isOpen_ball.measurableSet F
    have hFsmallSec : ∀ᵐ t ∂volume.restrict (Ioo aTime bTime),
        (Fsmall t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y r)]
          fun x => u (x,t) := by
      filter_upwards [hFsecHalf] with t ht
      filter_upwards [dr9_l1_restrict_profile_coe hballSub
          Metric.isOpen_ball.measurableSet F t,
        ht.filter_mono (ae_mono (Measure.restrict_mono hballSub le_rfl))]
        with x hsmall hbig
      exact hsmall.trans hbig
    have hclosure1 : closure (PParabolic.spaceTimeCylinder
        (Metric.ball y r) aTime bTime) =
        Metric.closedBall y r ×ˢ Icc aTime bTime := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq,
        closure_ball y (ne_of_gt hr), closure_Ioo habTime.ne]
    have hcompact1 : IsCompact (closure (PParabolic.spaceTimeCylinder
        (Metric.ball y r) aTime bTime)) := by
      rw [hclosure1]
      exact (isCompact_closedBall y r).prod isCompact_Icc
    have hcontain1 : closure (PParabolic.spaceTimeCylinder
        (Metric.ball y r) aTime bTime) ⊆ U := by
      rw [hclosure1]
      intro z hz
      apply hcover
      refine ⟨?_, ?_⟩
      · have hsmallClosure : closure (Metric.ball y r) ⊆
            closure (Metric.ball y (16*r)) :=
          closure_mono (Metric.ball_subset_ball (by nlinarith [hr]))
        rw [hcube16, closure_ball y (ne_of_gt (by positivity : 0 < 16*r))]
        have hsmallClosed : z.1 ∈ closure (Metric.ball y (16*r)) :=
          hsmallClosure (by simpa [closure_ball y (ne_of_gt hr)] using hz.1)
        rw [closure_ball y (ne_of_gt (by positivity : 0 < 16*r))] at hsmallClosed
        exact hsmallClosed
      · constructor
        · exact hz.2.1
        · exact le_trans hz.2.2 (by dsimp [bTime]; linarith)
    have hEnergy1 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (Metric.ball y r)
        aTime bTime u G :=
      hG.2 (Metric.ball y r) Metric.isOpen_ball aTime bTime habTime
        hcompact1 hcontain1
    obtain ⟨Fenergy1,hFenergy1Int,_,_,_,hFenergy1Unique⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace p
        (Metric.ball y r) Metric.isBounded_ball aTime bTime u G hEnergy1
    have hFsmallEnergyEq : Fsmall =ᵐ[volume.restrict (Ioo aTime bTime)]
        Fenergy1 := hFenergy1Unique Fsmall hFsmallSec
    have hFsmallInt : IntegrableOn Fsmall (Ioo aTime bTime) volume :=
      hFenergy1Int.congr_fun_ae hFsmallEnergyEq.symm
    have hJ : Ioo aTime bTime ⊆ Ioo (e-H) e := by
      simpa [aTime,bTime] using
        (Ioo_subset_Ioo (show e-H ≤ e-H from le_rfl)
          (show e-H/2 ≤ e from by linarith [hHpos]))
    have hgood : ∀ᵐ t₀ ∂volume.restrict (Ioo (e-H) (e-H/2)),
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y),
          m ≤ u (x,t₀) ∧ u (x,t₀) ≤ m+omega) ∧
        ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
          ∀ h : ℝ, 0 < h → h < d →
            (∫ tau in Ioo t₀ (t₀+h), ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y,
              |u (x,tau)-u (x,t₀)|) < eps*h := by
      have htimeMem : ∀ᵐ t ∂volume.restrict (Ioo (e-H) (e-H/2)),
          t ∈ Ioo (e-H) (e-H/2) := by
        exact ae_restrict_mem
          (measurableSet_Ioo : MeasurableSet (Ioo (e-H) (e-H/2)))
      filter_upwards [htimeMem, hgoodF] with t htmem ht
      rcases ht with ⟨hLeb,hsection,hbound⟩
      have htime : t ∈ Ioo aTime bTime := by
        simpa [aTime,bTime] using htmem
      refine ⟨?_, ?_⟩
      · simpa [hcube16] using hbound
      · simpa [hcube16] using dr9_l1_right_time_trace_of_average
          (Metric.ball y (16*r)) F aTime bTime u hFint hFsecHalf
          t htime hsection (Ioo (e-H) e) hJ hLeb
    have hTmatch := dr9_pos_time_match p eta delta b omega r heta homega
    let Tpos : ℝ := if 2 < p.val then
        b^(p.val-2)*(eta*(omega/4))^(2-p.val)*delta*r^p.val
      else if p.val = 2 then delta*r^(2:ℝ)
      else delta*(omega/4)^(2-p.val)*r^p.val
    have hT : Tpos = H/2 := by
      calc
        Tpos = (2 * (if 2 < p.val then
            b^(p.val-2)*eta^(2-p.val)*delta else delta) *
            4^(p.val-2) * omega^(2-p.val) * r^p.val) / 2 := by
              simpa [Tpos] using hTmatch
        _ = K * omega^(2-p.val) * r^p.val / 2 := by rw [hK]
        _ = H/2 := rfl
    have hlam : lambda = if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon := hlambda
    have hsup : PParabolic.IsWeakSupersolution p U v := hvsup
    have hnonneg : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ v z := hvnonneg
    have hlevel : ∀ j, volume.real
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y ∩ {x | omega/4 ≤ v (x,s j)}) ≥
          (1/2:ℝ) * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y)).toReal := by
      intro j
      rcases hvData with ⟨hv,hp⟩ | ⟨hv,hm⟩
      · rcases hp with ⟨_,_,_,_,hq⟩
        have hq' := hq j
        rw [dr9_restrict_real_eq_inter (Metric.ball y r)
          {x | omega/4 ≤ u (x,s0 (k j))-m} Metric.isOpen_ball.measurableSet] at hq'
        rw [show (volume.restrict (Metric.ball y r)).real Set.univ =
          (volume (Metric.ball y r)).toReal by
            simp [Measure.real_def]] at hq'
        rw [Measure.real_def] at hq'
        have hq'' : (1/2:ℝ) * (volume (Metric.ball y r)).toReal ≤
            volume.real (Metric.ball y r ∩
              {x | omega/4 ≤ u (x,s0 (k j))-m}) := by
          change (1/2:ℝ) * (volume (Metric.ball y r)).toReal ≤
            (volume (Metric.ball y r ∩
              {x | omega/4 ≤ u (x,s0 (k j))-m})).toReal
          change (volume (Metric.ball y r)).toReal / 2 ≤
            (volume (Metric.ball y r ∩
              {x | omega/4 ≤ u (x,s0 (k j))-m})).toReal at hq'
          nlinarith [hq']
        simpa [s,hcube1,v,plusFn,hv] using hq''
      · rcases hm with ⟨_,_,_,_,hq⟩
        have hq' := hq j
        rw [dr9_restrict_real_eq_inter (Metric.ball y r)
          {x | omega/4 ≤ m+omega-u (x,s0 (k j))} Metric.isOpen_ball.measurableSet] at hq'
        rw [show (volume.restrict (Metric.ball y r)).real Set.univ =
          (volume (Metric.ball y r)).toReal by
            simp [Measure.real_def]] at hq'
        rw [Measure.real_def] at hq'
        have hq'' : (1/2:ℝ) * (volume (Metric.ball y r)).toReal ≤
            volume.real (Metric.ball y r ∩
              {x | omega/4 ≤ m+omega-u (x,s0 (k j))}) := by
          change (1/2:ℝ) * (volume (Metric.ball y r)).toReal ≤
            (volume (Metric.ball y r ∩
              {x | omega/4 ≤ m+omega-u (x,s0 (k j))})).toReal
          change (volume (Metric.ball y r)).toReal / 2 ≤
            (volume (Metric.ball y r ∩
              {x | omega/4 ≤ m+omega-u (x,s0 (k j))})).toReal at hq'
          nlinarith [hq']
        simpa [s,hcube1,v,minusFn,hv] using hq''
    have hint : ∀ j, Integrable (fun x : PParabolic.Space n => v (x,s j))
        (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y)) := by
      intro j
      let : IsFiniteMeasure (volume.restrict (Metric.ball y r)) :=
        isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
      rcases hAt (k j) with ⟨_,_,hsec,_,_,_⟩
      have hsec' : (F (s j) : PParabolic.Space n → ℝ) =ᵐ[
          volume.restrict (Metric.ball y (16*r))] fun x => u (x,s j) := by
        simpa [s] using hsec
      have hbigInt : Integrable (fun x : PParabolic.Space n =>
          (F (s j) : PParabolic.Space n → ℝ) x)
          (volume.restrict (Metric.ball y (16*r))) :=
        memLp_one_iff_integrable.mp (Lp.memLp (F (s j)))
      have hsmallInt : Integrable (fun x : PParabolic.Space n =>
          (F (s j) : PParabolic.Space n → ℝ) x)
          (volume.restrict (Metric.ball y r)) :=
        hbigInt.mono_measure (Measure.restrict_mono hballSub le_rfl)
      have huInt : Integrable (fun x : PParabolic.Space n => u (x,s j))
          (volume.restrict (Metric.ball y r)) :=
        hsmallInt.congr (hsec'.filter_mono
          (ae_mono (Measure.restrict_mono hballSub le_rfl)))
      have hvInt : Integrable (fun x : PParabolic.Space n => v (x,s j))
          (volume.restrict (Metric.ball y r)) := by
        rcases hvsign with hplus | hminus
        · rw [hplus]
          change Integrable (fun x : PParabolic.Space n => u (x,s j)-m)
            (volume.restrict (Metric.ball y r))
          have hfun : (fun x : PParabolic.Space n => u (x,s j)-m) =
              (fun x => u (x,s j)) - (fun _ : PParabolic.Space n => m) := by
            funext x
            rfl
          rw [hfun]
          exact huInt.sub (integrable_const m)
        · rw [hminus]
          change Integrable (fun x : PParabolic.Space n => m+omega-u (x,s j))
            (volume.restrict (Metric.ball y r))
          have hfun : (fun x : PParabolic.Space n => m+omega-u (x,s j)) =
              (fun _ : PParabolic.Space n => m+omega) - (fun x => u (x,s j)) := by
            funext x
            rfl
          rw [hfun]
          exact (integrable_const (m+omega)).sub huInt
      simpa [hcube1] using hvInt
    have htrace : ∀ j, ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
        ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo (s j) (s j+h), ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y,
            |v (x,t)-v (x,s j)|) < eps*h := by
      intro j eps heps
      rcases hAt (k j) with ⟨hrange,hLeb,hsec,_,_,_⟩
      have hs : s j ∈ Ioo aTime bTime := by
        simpa [s,aTime,bTime] using hrange
      have hLebSmall := dr9_l1_restrict_average_tendsto hballSub
        Metric.isOpen_ball.measurableSet F aTime bTime hFint hFsmallInt
        (s j) hs (Ioo (e-H) e) hJ hLeb
      have hsecSmall : (Fsmall (s j) : PParabolic.Space n → ℝ) =ᵐ[
          volume.restrict (Metric.ball y r)] fun x => u (x,s j) := by
        filter_upwards [dr9_l1_restrict_profile_coe hballSub
            Metric.isOpen_ball.measurableSet F (s j),
          hsec.filter_mono
            (ae_mono (Measure.restrict_mono hballSub le_rfl))]
          with x hx hy
        exact hx.trans hy
      have htraceU := dr9_l1_right_time_trace_of_average
        (Metric.ball y r) Fsmall aTime bTime u hFsmallInt hFsmallSec
        (s j) hs hsecSmall (Ioo (e-H) e) hJ hLebSmall
      rcases htraceU eps heps with ⟨d,hd,hsmall⟩
      refine ⟨d,hd,?_⟩
      intro h hh hhd
      have hinner (t : ℝ) :
          (∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y, |v (x,t)-v (x,s j)|) =
            ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y, |u (x,t)-u (x,s j)| := by
        apply integral_congr_ae
        filter_upwards [] with x
        have habs : |v (x,t)-v (x,s j)| = |u (x,t)-u (x,s j)| := by
          rcases hvsign with hplus | hminus
          · simp [hplus]
          · calc
              |v (x,t)-v (x,s j)| =
                  |(m+omega-u (x,t))-(m+omega-u (x,s j))| := by simp [hminus]
              _ = |u (x,t)-u (x,s j)| := by
                  have hneg : (m+omega-u (x,t))-(m+omega-u (x,s j)) =
                      -(u (x,t)-u (x,s j)) := by ring
                  rw [hneg, abs_neg]
        exact habs
      have houterEq :
          (∫ t in Ioo (s j) (s j+h),
            ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y, |v (x,t)-v (x,s j)|) =
          ∫ t in Ioo (s j) (s j+h),
            ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y, |u (x,t)-u (x,s j)| := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hinner
      calc
        (∫ t in Ioo (s j) (s j+h),
          ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y, |v (x,t)-v (x,s j)|) =
            ∫ t in Ioo (s j) (s j+h),
              ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y, |u (x,t)-u (x,s j)| := houterEq
        _ = ∫ t in Ioo (s j) (s j+h),
              ∫ x in Metric.ball y r, |u (x,t)-u (x,s j)| := by
              simp [hcube1]
        _ < eps*h := hsmall h hh hhd
    have hhalf (j : ℕ) : e-H < s j ∧ s j+Tpos < e := by
      have hj := hsrange j
      constructor
      · exact hj.1
      · calc
          s j+Tpos = s j+H/2 := by rw [hT]
          _ < e := by linarith [hj.2]
    have hclosed (j : ℕ) :
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (s j) (s j+Tpos) ⊆ U := by
      intro z hz
      exact hcover ⟨hz.1,
        ⟨le_trans (le_of_lt (hhalf j).1) hz.2.1,
          le_trans hz.2.2 (le_of_lt (hhalf j).2)⟩⟩
    have hnonnegj (j : ℕ) : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (s j) (s j+Tpos)), 0 ≤ v z := by
      have hsubset :
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (s j) (s j+Tpos) ⊆
            PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e := by
        intro z hz
        exact ⟨hz.1, ⟨lt_trans (hhalf j).1 hz.2.1,
          lt_trans hz.2.2 (hhalf j).2⟩⟩
      exact hvnonneg.filter_mono
        (ae_mono (Measure.restrict_mono hsubset le_rfl))
    have hreceiver (j : ℕ) : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (s j+lambda*Tpos) (s j+Tpos)),
        eta*(omega/4) ≤ v z := by
      have hpj := hpos y (s j) (omega/4) r (by positivity) hr U hU v hsup
      dsimp only at hpj
      have hdonor : volume.real
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y ∩ {x | omega/4 ≤ v (x,s j)}) ≥
          (1/2:ℝ) * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y)).toReal := hlevel j
      have hInt : Integrable (fun x : PParabolic.Space n => v (x,s j))
          (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y)) := hint j
      have htrace' := htrace j
      have hraw := hpj (hnonnegj j) (hclosed j) hInt htrace' hdonor
      have hgreater : 2 < p.val → 2 ≤ p.val := by
        intro hp
        linarith
      simpa [Tpos, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, hlambda, hgreater] using hraw
    have hcoverTerminal (t : ℝ) (htlo : e-beta*H < t) (hthi : t < e) :
        ∃ j, s j+lambda*(H/2) < t ∧ t < s j+H/2 := by
      have hlimlt : t-Tpos < e-H/2 := by linarith
      have hlarge : ∀ᶠ j : ℕ in atTop, t-Tpos < s j :=
        hslim.eventually (eventually_gt_nhds hlimlt)
      obtain ⟨j,hj⟩ := hlarge.exists
      have hsupper : s j < e-H/2 := (hsrange j).2
      have hthreshold : (e-H/2)+lambda*Tpos = e-beta*H := by
        rw [hT]
        rw [hbetasource,hlambda]
        ring
      refine ⟨j, ?_, ?_⟩
      · calc
          s j+lambda*(H/2) = s j+lambda*Tpos := by rw [hT]
          _ < (e-H/2)+lambda*Tpos := by linarith
          _ = e-beta*H := hthreshold
          _ < t := htlo
      · calc
          t < s j+Tpos := by linarith
          _ = s j+H/2 := by rw [hT]
    have hterminalWindow :
        Ioo (e-(1-(if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon))*(H/2)) e =
          Ioo (e-beta*H) e := by
      have hleft : e-(1-(if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon))*(H/2) =
          e-beta*H := by
        rw [hbetasource,hlambda]
        ring
      rw [hleft]
    have hcube2open : IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y) := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity : 0 < 2*r) y]
      exact Metric.isOpen_ball
    have htargetOpen : IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e) :=
      hcube2open.prod isOpen_Ioo
    have hreceiverOpen (j : ℕ) :
        IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (s j+lambda*(H/2)) (s j+H/2)) :=
      hcube2open.prod isOpen_Ioo
    have hreceiverAll : ∀ᵐ z ∂volume, ∀ j : ℕ,
        z ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (s j+lambda*(H/2)) (s j+H/2) →
          eta*(omega/4) ≤ v z := by
      apply ae_all_iff.mpr
      intro j
      exact (ae_restrict_iff' (hreceiverOpen j).measurableSet).mp
        (by simpa [hT] using hreceiver j)
    have hterminal : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
        eta*(omega/4) ≤ v z := by
      apply (ae_restrict_iff' htargetOpen.measurableSet).2
      filter_upwards [hreceiverAll] with z hz hzTarget
      obtain ⟨j,hlo,hhi⟩ := hcoverTerminal z.2 hzTarget.2.1 hzTarget.2.2
      exact hz j ⟨hzTarget.1, ⟨hlo,hhi⟩⟩
    have hcubeSub : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y := by
      intro x hx i
      exact lt_of_lt_of_le (hx i) (by nlinarith [hr])
    have htimeSub : Ioo (e-beta*H) e ⊆ Ioo (e-H) e := by
      intro t ht
      constructor
      · have hbh : beta*H < H := by
          calc
            beta*H < 1*H := mul_lt_mul_of_pos_right hbetalt hHpos
            _ = H := one_mul H
        exact lt_trans (sub_lt_sub_left hbh e) ht.1
      · exact ht.2
    have houterSub :
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e ⊆
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e := by
      intro z hz
      exact ⟨hcubeSub hz.1, htimeSub hz.2⟩
    have houterSmall : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
        m ≤ u z ∧ u z ≤ m+omega :=
      houter.filter_mono (ae_mono (Measure.restrict_mono houterSub le_rfl))
    have hintervalPlus : (v = fun z => u z-m) →
        ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
          m+eta*omega/4 ≤ u z ∧ u z ≤ m+omega := by
      intro hplus
      filter_upwards [houterSmall,hterminal] with z hz hv
      rw [hplus] at hv
      constructor <;> linarith
    have hintervalMinus : (v = fun z => m+omega-u z) →
        ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
          m ≤ u z ∧ u z ≤ m+omega-eta*omega/4 := by
      intro hminus
      filter_upwards [houterSmall,hterminal] with z hz hv
      rw [hminus] at hv
      constructor <;> linarith
    have hvrawsign :
        ((v = (fun z => u z-m) ∧
          PParabolic.IsWeakSupersolutionWith p U
            (fun z => u z-m) G) ∨
         (v = (fun z => m+omega-u z) ∧
          PParabolic.IsWeakSupersolutionWith p U
            (fun z => m+omega-u z) (fun z => -G z))) := by
      rcases hvData with ⟨hv,hp⟩ | ⟨hv,hm⟩
      · rcases hp with ⟨_,hraw,_,_,_⟩
        left
        refine ⟨by simpa [v,plusFn] using hv, ?_⟩
        simpa [plusFn] using hraw
      · rcases hm with ⟨_,hraw,_,_,_⟩
        right
        refine ⟨by simpa [v,minusFn] using hv, ?_⟩
        simpa [minusFn] using hraw
    refine ⟨G,hG,s,v,hvsign,hvrawsign,hsmono,hslim,hsrange,hgood,hcoverHalf,hlevel,
      hint,htrace,hsup,hnonneg,?_,?_,?_,?_,?_,hterminalWindow,?_,?_,?_,?_⟩
    · intro j
      have hj := hhalf j
      constructor
      · exact hj.1
      · calc
          s j+H/2 = s j+Tpos := by rw [hT]
          _ < e := hj.2
    · intro j
      simpa [hT] using hclosed j
    · intro j
      simpa [hT] using hnonnegj j
    · intro j
      simpa [hT, hlam] using hreceiver j
    · intro t htlo hthi
      obtain ⟨j,hlo,hhi⟩ := hcoverTerminal t htlo hthi
      exact ⟨j, by simpa [hlambda] using hlo, hhi⟩
    · exact hterminal
    · exact hintervalPlus
    · exact hintervalMinus
    · rcases hvsign with hplus | hminus
      · refine ⟨m+eta*omega/4,m+omega,?_,hintervalPlus hplus⟩
        rw [htheta]
        ring
      · refine ⟨m,m+omega-eta*omega/4,?_,hintervalMinus hminus⟩
        rw [htheta]
        ring
  · intro u y e m r H hr hH hzero
    exact dr9_zero_oscillation_from_bounds beta hbetalt u y e m r H hr hH hzero

end DR9Step3

alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_step3_claim2 := dr9_step3_claim1

alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_step3 := dr9_step3_claim1

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_intrinsic_oscillation_contraction {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
 :
    ∃ K beta theta : ℝ, 0 < K ∧ 0 < beta ∧ beta < 1 ∧
      0 < theta ∧ theta < 1 ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
          (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSolution p U u)
          (y : PParabolic.Space n) (e m r omega : ℝ) (_hr : 0 < r) (_homega : 0 < omega),
          let H : ℝ := K * omega ^ (2-p.val) * r ^ p.val
          (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
            m ≤ u z ∧ u z ≤ m+omega) →
          ∃ a b : ℝ, b-a=theta*omega ∧
            ∀ᵐ z ∂volume.restrict
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
              a ≤ u z ∧ u z ≤ b) ∧
        (∀ (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n) (e m r H : ℝ),
          0 < r → 0 < H →
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
            m ≤ u z ∧ u z ≤ m) →
          ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e), u z = m) := by
  obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hb,hpos,hconstants⟩ :=
      Wiener.Resolutivity.Regularity.dr9_step3_claim1 (hn := hn) (p := p)
  rcases hconstants with ⟨K,beta,theta,hK,hbeta,htheta,hKpos,hbetapos,
    hbetalt,hthetapos,hthetalt,hmain,hzeroMain⟩
  refine ⟨K,beta,theta,hKpos,hbetapos,hbetalt,hthetapos,hthetalt,?_,?_⟩
  · intro U hU u hu y e m r omega hr homega
    dsimp only
    intro hcover houter
    have hresult := hmain U hU u hu y e m r omega hr homega hcover houter
    rcases hresult with ⟨G,hG,hresult⟩
    rcases hresult with ⟨s,v,hvsign,_hvraw,hsmono,hslim,hsrange,hgood,hcoverHalf,
      hlevel,hint,htrace,hvsup,hnonneg,hhalf,hclosed,hnonnegj,hreceiver,
      hcoverTerminal,_hterminalWindow,hterminal,hintervalPlus,hintervalMinus,hinterval⟩
    exact hinterval
  · intro u y e m r H hr hH hzero
    exact hzeroMain u y e m r H hr hH hzero

end Wiener.Resolutivity.Regularity
