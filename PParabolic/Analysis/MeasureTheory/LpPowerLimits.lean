/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import PParabolic.Analysis.ConjugateExponent
import PParabolic.Analysis.FiniteLpConvergence
import PParabolic.Analysis.L1LqCompactness
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Limits and estimates for extended Lp seminorms. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic

/-- Vanishing integrals of finite exponent powers imply vanishing extended Lp norms. -/
theorem tendsto_eLpNorm_zero_of_tendsto_integral_norm_rpow_zero
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} (r : Exponent) (f : ℕ → α → X)
    (hf : ∀ j, MemLp (f j) r.q μ)
    (ht : Tendsto (fun j => ∫ t, ‖f j t‖ ^ r.val ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) r.q μ) atTop (𝓝 0) := by
  have heq (j : ℕ) : eLpNorm (f j) r.q μ =
      ENNReal.ofReal ((∫ t, ‖f j t‖ ^ r.val ∂μ) ^ r.val⁻¹) := by
    simpa only [Exponent.q_toReal] using
      (hf j).eLpNorm_eq_integral_rpow_norm r.q_ne_zero r.q_lt_top.ne
  simp_rw [heq]
  have hroot := ht.rpow_const (Or.inr (inv_pos.mpr r.pos).le)
  simpa only [Real.zero_rpow (inv_pos.mpr r.pos).ne', ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal hroot

/-- Uniform boundedness and finite exponent convergence imply convergence in L2
on a finite measure space. -/
theorem tendsto_eLpNorm_two_zero_of_bounded_of_tendsto_eLpNorm_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : Exponent) {u : ℕ → α → ℝ} {C : ℝ}
    (hbound : ∀ i, ∀ᵐ x ∂μ, |u i x| ≤ C)
    (hmem : ∀ i, MemLp (u i) p.q μ)
    (hlim : Tendsto (fun i => eLpNorm (u i) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i) 2 μ) atTop (𝓝 0) := by
  have hlim1 := PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent
    μ p u (fun _ => 0) hmem (by simp) (by simpa only [Pi.sub_apply, sub_zero] using hlim)
  have hlim1' : Tendsto (fun i => eLpNorm (u i) 1 μ) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, sub_zero] using hlim1
  have htheta : 0 < PParabolic.Analysis.l1LqInterpolationExponent 3 :=
    PParabolic.Analysis.l1LqInterpolationExponent_pos (by norm_num)
  have htheta' : 0 ≤ 1 - PParabolic.Analysis.l1LqInterpolationExponent 3 :=
    sub_nonneg.mpr (PParabolic.Analysis.Internal.l1LqInterpolationExponent_lt_one (by norm_num)).le
  let B : ℝ≥0∞ := μ Set.univ ^ ((1 : ℝ) / 3) * ENNReal.ofReal C
  have hB : B ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
    · exact ENNReal.ofReal_ne_top
  have hbound3 (i : ℕ) : eLpNorm (u i) (ENNReal.ofReal 3) μ ≤ B := by
    have h := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal 3)
      (f := u i) (C := C) (hmem i).aestronglyMeasurable (hbound i)
    simpa only [B, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), one_div] using h
  have hlim2 := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (ENNReal.rpow_ne_top_of_nonneg htheta' hB) htheta).comp hlim1'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun i => ?_)
  calc
    eLpNorm (u i) 2 μ ≤ eLpNorm (u i) 1 μ ^
        PParabolic.Analysis.l1LqInterpolationExponent 3 *
          eLpNorm (u i) (ENNReal.ofReal 3) μ ^
            (1 - PParabolic.Analysis.l1LqInterpolationExponent 3) :=
      PParabolic.Analysis.Internal.eLpNorm_two_le_one_rpow_mul_q_rpow
        (hmem i).aestronglyMeasurable (by norm_num)
    _ ≤ B ^ (1 - PParabolic.Analysis.l1LqInterpolationExponent 3) *
        eLpNorm (u i) 1 μ ^ PParabolic.Analysis.l1LqInterpolationExponent 3 := by
      calc
        _ ≤ eLpNorm (u i) 1 μ ^ PParabolic.Analysis.l1LqInterpolationExponent 3 *
            B ^ (1 - PParabolic.Analysis.l1LqInterpolationExponent 3) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow (hbound3 i) htheta') bot_le
        _ = _ := mul_comm _ _

namespace Analysis

/-- Measurable approximants converging in extended Lp to an Lp function are
eventually in Lp. -/
theorem eventually_memLp_of_tendsto_eLpNorm_sub_zero
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {q : ℝ≥0∞} {f : α → E} {r : ℕ → α → E}
    (hq : q ≠ 0) (hf : MemLp f q μ) (hr : ∀ j, AEStronglyMeasurable (r j) μ)
    (hlim : Tendsto (fun j => eLpNorm (r j - f) q μ) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, MemLp (r j) q μ := by
  have hsmall : ∀ᶠ j in atTop, eLpNorm (r j - f) q μ < 1 :=
    Filter.Tendsto.eventually_lt_const
      (by norm_num : (0 : ℝ≥0∞) < 1) hlim
  filter_upwards [hsmall] with j hj
  have hdiff : MemLp (r j - f) q μ :=
    (memLp_iff_eLpNorm_of_ne_zero hq).2 (hj.trans ENNReal.one_lt_top)
  have hsum := hdiff.add hf
  have heq : r j = fun x => (r j x - f x) + f x := by
    funext x
    exact (sub_add_cancel (r j x) (f x)).symm
  exact heq ▸ hsum

end Analysis

/-- An almost-everywhere bound by `B` bounds the squared extended L2 seminorm by `B` times the extended L1
seminorm. -/
theorem eLpNorm_two_sq_le_of_ae_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ᵐ z ∂μ, ‖f z‖ ≤ B) :
    eLpNorm f 2 μ ^ 2 ≤ ENNReal.ofReal B * eLpNorm f 1 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · have hBpos : 0 < B := by
      by_contra! h
      have hzero : f =ᵐ[μ] 0 := hbound.mono fun z hz => norm_eq_zero.mp (le_antisymm (hz.trans h) (norm_nonneg _))
      exact hf (aestronglyMeasurable_zero.congr hzero.symm)
    simp only [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)]
    simp [ENNReal.ofReal_ne_zero_iff.mpr hBpos]
  have hpoint : ∀ᵐ z ∂μ,
      ‖‖f z‖ ^ (2 : ℝ)‖ₑ ≤ ENNReal.ofReal B * ‖f z‖ₑ := by
    filter_upwards [hbound] with z hz
    have hpow : ‖f z‖ ^ (2 : ℝ) ≤ B * ‖f z‖ := by
      calc
        ‖f z‖ ^ (2 : ℝ) = ‖f z‖ ^ (2 : ℕ) := Real.rpow_natCast _ _
        _ = ‖f z‖ * ‖f z‖ := by rw [pow_two]
        _ ≤ B * ‖f z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    calc
      _ = ENNReal.ofReal (‖f z‖ ^ 2) :=
        Real.enorm_eq_ofReal (by positivity)
      _ ≤ ENNReal.ofReal (B * ‖f z‖) := ENNReal.ofReal_le_ofReal hpow
      _ = ENNReal.ofReal B * ENNReal.ofReal ‖f z‖ :=
        ENNReal.ofReal_mul hB
      _ = ENNReal.ofReal B * ‖f z‖ₑ := by rw [ofReal_norm]
  calc
    _ = eLpNorm (fun z => ‖f z‖ ^ (2 : ℝ)) 1 μ := by
      rw [eLpNorm_norm_rpow f hf zero_lt_two]
      norm_num
    _ = ∫⁻ z, ‖‖f z‖ ^ (2 : ℝ)‖ₑ ∂μ := eLpNorm_one_eq_lintegral_eNorm (hf.norm.aemeasurable.pow_const (2 : ℝ)).aestronglyMeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal B * ‖f z‖ₑ ∂μ := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal B * eLpNorm f 1 μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← eLpNorm_one_eq_lintegral_eNorm hf]

/-- Boundedness and support in a finite time slab imply L2 membership. -/
theorem memLp_two_of_ae_bound_of_time_support_Icc {n : ℕ}
    (D : Set (Space n)) (hDb : Bornology.IsBounded D) (s t : ℝ)
    (f : Space n × ℝ → ℝ)
    (hf : AEStronglyMeasurable f ((volume.restrict D).prod (volume : Measure ℝ)))
    {K : ℝ}
    (hbound : ∀ᵐ z ∂((volume.restrict D).prod (volume : Measure ℝ)), ‖f z‖ ≤ K)
    (hsupport : ∀ z, z ∉ (univ : Set (Space n)) ×ˢ Icc s t → f z = 0) :
    MemLp f 2 ((volume.restrict D).prod (volume : Measure ℝ)) := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let S : Set (Space n × ℝ) := univ ×ˢ Icc s t
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Icc s t)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hSfinite : IsFiniteMeasure (μ.restrict S) := by
    change IsFiniteMeasure (((volume.restrict D).prod volume).restrict S)
    rw [show S = (univ : Set (Space n)) ×ˢ Icc s t by rfl,
      Measure.restrict_prod_eq_prod_univ]
    rw [Measure.restrict_restrict (measurableSet_prod.mpr
      (Or.inl ⟨MeasurableSet.univ, measurableSet_Icc⟩))]
    have hset : (D ×ˢ univ) ∩ (univ ×ˢ Icc s t) = D ×ˢ Icc s t := by
      ext z
      simp
    rw [Set.inter_comm (univ ×ˢ Icc s t) (D ×ˢ univ), hset,
      ← Measure.prod_restrict]
    infer_instance
  have htop : MemLp f ∞ μ := memLp_top_of_bound hf K hbound
  have hzero : ∀ z, z ∉ S → f z = 0 := by
    intro z hz
    exact hsupport z (by simpa only [S] using hz)
  have hμS : μ S ≠ ∞ := by
    simpa [S] using measure_ne_top (μ.restrict S) univ
  exact htop.mono_exponent_of_measure_support_ne_top hzero
    hμS (by norm_num)

/-- The extended Lp norm of a function on a terminal ray vanishes as the ray
moves to infinity. -/
theorem tendsto_eLpNorm_restrict_Ioi_atTop_zero
    {X : Type*} [NormedAddCommGroup X] {p : Exponent}
    (f : ℝ → X) (hf : MemLp f p.q volume) :
    Tendsto (fun T => eLpNorm f p.q (volume.restrict (Ioi T))) atTop (𝓝 0) := by
  have hEnergy : Integrable (fun t => ‖f t‖ ^ p.val) volume := by
    simpa only [p.q_toReal] using hf.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hEnergyTail : Tendsto
      (fun T => ∫ t in Ioi T, ‖f t‖ ^ p.val ∂volume) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hEnergyTailENN : Tendsto
      (fun T => ENNReal.ofReal (∫ t in Ioi T, ‖f t‖ ^ p.val ∂volume)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ fun T => ∫ t in Ioi T, ‖f t‖ ^ p.val ∂volume)
      atTop (𝓝 0)
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hEnergyTail
  have hRoot : Tendsto
      (fun T => (ENNReal.ofReal (∫ t in Ioi T, ‖f t‖ ^ p.val ∂volume)) ^ (1 / p.val))
      atTop (𝓝 0) := by
    have hpow : 0 < 1 / p.val := one_div_pos.mpr p.pos
    have hroot : Tendsto (fun x : ℝ≥0∞ => x ^ (1 / p.val)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos hpow] using
        (ENNReal.continuous_rpow_const (y := 1 / p.val)).continuousAt.tendsto (x := 0)
    exact hroot.comp hEnergyTailENN
  have hformula (T : ℝ) :
      eLpNorm f p.q (volume.restrict (Ioi T)) =
        (ENNReal.ofReal (∫ t in Ioi T, ‖f t‖ ^ p.val ∂volume)) ^ (1 / p.val) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne
      (hf.restrict (Ioi T)).aestronglyMeasurable, p.q_toReal]
    have hEnergyT : Integrable (fun t => ‖f t‖ ^ p.val)
        (volume.restrict (Ioi T)) := hEnergy.restrict (s := Ioi T)
    have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi T)] fun t => ‖f t‖ ^ p.val :=
      Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hlin := ofReal_integral_eq_lintegral_ofReal hEnergyT hNonneg
    have hpow : ∀ t, ENNReal.ofReal (‖f t‖ ^ p.val) = ‖f t‖ₑ ^ p.val := by
      intro t
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    have hlin' : ENNReal.ofReal (∫ t in Ioi T, ‖f t‖ ^ p.val ∂volume) =
        ∫⁻ t, ‖f t‖ₑ ^ p.val ∂volume.restrict (Ioi T) := by
      rw [ofReal_integral_eq_lintegral_ofReal hEnergyT hNonneg]
      exact lintegral_congr_ae (Eventually.of_forall fun t => hpow t)
    rw [← hlin']
  simpa only [hformula] using hRoot

set_option linter.style.haveILetI false in
/-- The L2 norm of a linear image on a time window is controlled by its Lp tail. -/
theorem eLpNorm_two_comp_restrict_Ioc_le_tail
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : Exponent} (hp : 2 < p.val) (J : X →L[ℝ] H)
    (f : ℝ → X) (hf : MemLp f p.q volume) (T : ℝ) (hT : 1 ≤ T) :
    (eLpNorm (fun t => J (f t)) 2 (volume.restrict (Ioc T (2 * T)))).toReal ≤
      ‖J‖ * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
        T ^ (1 / 2 - 1 / p.val) := by
  let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
  have hwindow : μ univ = ENNReal.ofReal T := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    congr 1
    ring
  have hμfinite : μ univ < ⊤ := by
    rw [hwindow]
    exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hq2 : (2 : ℝ≥0∞) ≤ p.q := by
    have hreal : (2 : ℝ) ≤ p.q.toReal := by simpa [p.q_toReal] using hp.le
    have hq : ENNReal.ofReal (2 : ℝ) ≤ p.q := by
      rw [← ENNReal.ofReal_toReal p.q_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal hreal
    simpa using hq
  have hJwindow : MemLp (fun t => J (f t)) p.q μ :=
    J.comp_memLp' (hf.restrict (Ioc T (2 * T)))
  have hJtail : MemLp (fun t => J (f t)) p.q (volume.restrict (Ioi T)) :=
    J.comp_memLp' (hf.restrict (Ioi T))
  have hJwindow2 : MemLp (fun t => J (f t)) 2 μ := hJwindow.mono_exponent hq2
  have hwindowSubset : Ioc T (2 * T) ⊆ Ioi T := by
    intro t ht
    exact ht.1
  have hmeasure : μ ≤ volume.restrict (Ioi T) := by
    dsimp [μ]
    exact Measure.restrict_mono hwindowSubset le_rfl
  have hnormMono := eLpNorm_mono_measure (p := p.q) (fun t => J (f t)) hmeasure
  have hnormMonoReal :
      (eLpNorm (fun t => J (f t)) p.q μ).toReal ≤
        (eLpNorm (fun t => J (f t)) p.q (volume.restrict (Ioi T))).toReal :=
    ENNReal.toReal_mono hJtail.eLpNorm_ne_top hnormMono
  have hJtailBound :
      (eLpNorm (fun t => J (f t)) p.q (volume.restrict (Ioi T))).toReal ≤
        ‖J‖ * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal := by
    have hmul := MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (μ := volume.restrict (Ioi T)) (f := fun t => J (f t)) (g := f) (c := ‖J‖)
      hJtail.aestronglyMeasurable (Eventually.of_forall fun t => J.le_opNorm (f t)) p.q
    have hmulNeTop : ENNReal.ofReal ‖J‖ *
        eLpNorm f p.q (volume.restrict (Ioi T)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.restrict (Ioi T)).eLpNorm_ne_top
    have hreal := ENNReal.toReal_mono hmulNeTop hmul
    simpa [ENNReal.toReal_mul, (hf.restrict (Ioi T)).eLpNorm_ne_top] using hreal
  have hJwindowBound :
      (eLpNorm (fun t => J (f t)) p.q μ).toReal ≤
        ‖J‖ * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal :=
    hnormMonoReal.trans hJtailBound
  have halpha : 0 ≤ 1 / 2 - 1 / p.val := by
    rw [show 1 / 2 - 1 / p.val = (p.val - 2) / (2 * p.val) by field_simp]
    positivity
  have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (2 : ℝ≥0∞)) (q := p.q) hq2 hJwindow.aestronglyMeasurable
  have hcompare' :
      eLpNorm (fun t => J (f t)) 2 μ ≤
        eLpNorm (fun t => J (f t)) p.q μ * μ univ ^ (1 / 2 - 1 / p.val) := by
    simpa [p.q_toReal] using hcompare
  have hfactorFinite : μ univ ^ (1 / 2 - 1 / p.val) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg halpha hμfinite.ne
  have hcompareReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hJwindow.eLpNorm_ne_top hfactorFinite) hcompare'
  have hcompareReal' :
      (eLpNorm (fun t => J (f t)) 2 μ).toReal ≤
        (eLpNorm (fun t => J (f t)) p.q μ).toReal *
          T ^ (1 / 2 - 1 / p.val) := by
    calc
      _ ≤ (eLpNorm (fun t => J (f t)) p.q μ *
          μ univ ^ (1 / 2 - 1 / p.val)).toReal := hcompareReal
      _ = (eLpNorm (fun t => J (f t)) p.q μ).toReal *
          T ^ (1 / 2 - 1 / p.val) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hwindow]
        simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ T)]
  calc
    _ ≤ (eLpNorm (fun t => J (f t)) p.q μ).toReal *
        T ^ (1 / 2 - 1 / p.val) := hcompareReal'
    _ ≤ (‖J‖ * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal) *
        T ^ (1 / 2 - 1 / p.val) :=
      mul_le_mul_of_nonneg_right hJwindowBound
        (Real.rpow_nonneg (by linarith : 0 ≤ T) _)

end PParabolic
