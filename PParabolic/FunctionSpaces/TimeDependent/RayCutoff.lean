/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.RayDualDensity
public import PParabolic.Regularity.Moser.Cutoff.Transition
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-! Smooth cutoff estimates on a ray and the associated Bochner dual derivative. -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Evolution

/--
On a finite-measure strip, a bounded scalar cutoff derivative times the value embedding
has the expected Lp-to-Lp-prime bound. For a strip of length `R`, the measure factor
combines with `R⁻¹` to give the required `R^(-2/p)` scale.
-/
theorem eLpNorm_smul_map_le_on_finiteMeasure
    {α X Y : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] Y) (v : α → X) (η' : α → ℝ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hη' : ∀ t, ‖η' t‖ ≤ C / R) (hηm : AEStronglyMeasurable η' μ)
    (hv : MemLp v p.q μ) :
    eLpNorm (fun t => η' t • j (v t)) p.dual.q μ ≤
      ENNReal.ofReal (C / R * ‖j‖) *
        (eLpNorm v p.q μ * μ Set.univ ^ (1 / p.dual.val - 1 / p.val)) := by
  have hpconj : p.dual.val < p.val := by
    dsimp [PParabolic.Exponent.dual_val, PParabolic.Exponent.conjugate]
    apply (div_lt_iff₀ (by linarith : 0 < p.val - 1)).2
    nlinarith
  have hpq : p.dual.q ≤ p.q := by
    rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hpconj.le
  have hc : 0 ≤ C / R * ‖j‖ := by positivity
  have hpoint (t : α) :
      ‖η' t • j (v t)‖ ≤ (C / R * ‖j‖) * ‖v t‖ := by
    rw [norm_smul]
    calc
      ‖η' t‖ * ‖j (v t)‖ ≤ (C / R) * (‖j‖ * ‖v t‖) :=
        mul_le_mul (hη' t) (j.le_opNorm (v t)) (norm_nonneg _) (by positivity)
      _ = (C / R * ‖j‖) * ‖v t‖ := by ring
  calc
    eLpNorm (fun t => η' t • j (v t)) p.dual.q μ ≤
        eLpNorm (fun t => (C / R * ‖j‖) * ‖v t‖) p.dual.q μ :=
      eLpNorm_mono_ae_real
        (hηm.smul (j.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable))
        (Eventually.of_forall hpoint)
    _ ≤ ENNReal.ofReal (C / R * ‖j‖) *
        eLpNorm (fun t => ‖v t‖) p.dual.q μ := by
      calc
        eLpNorm (fun t => (C / R * ‖j‖) * ‖v t‖) p.dual.q μ ≤
            ‖C / R * ‖j‖‖ₑ * eLpNorm (fun t => ‖v t‖) p.dual.q μ := by
          simpa only [Pi.smul_def, smul_eq_mul] using
            (eLpNorm_const_smul_le (c := C / R * ‖j‖)
              (f := fun t => ‖v t‖) (p := p.dual.q) (μ := μ))
        _ = ENNReal.ofReal (C / R * ‖j‖) * eLpNorm (fun t => ‖v t‖) p.dual.q μ := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc]
    _ ≤ ENNReal.ofReal (C / R * ‖j‖) *
        (eLpNorm v p.q μ * μ Set.univ ^ (1 / p.dual.val - 1 / p.val)) := by
      rw [eLpNorm_norm _ hv.aestronglyMeasurable]
      simpa only [PParabolic.Exponent.q_toReal] using
        mul_le_mul_of_nonneg_left
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hv.aestronglyMeasurable)
          (by positivity)


/-- The one-bottom cutoff on the positive continuation ray. It equals one
through `b + R`, vanishes from `b + 2R` onward, and has a derivative bound
with a universal transition constant. -/
noncomputable def rayCutoff (b R t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - (b + R)) / R)


/-- A chosen global bound for the absolute derivative of `Real.smoothTransition`. -/
noncomputable def cutoffTransitionDerivBound : ℝ :=
  Classical.choose PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound


theorem cutoffTransitionDerivBound_spec :
    0 ≤ cutoffTransitionDerivBound ∧
      ∀ t, |deriv Real.smoothTransition t| ≤ cutoffTransitionDerivBound :=
  Classical.choose_spec PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound


theorem cutoff_tail_eLpNorm_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    Tendsto
      (fun n : ℕ => eLpNorm
        ((Ioi (b + ((n : ℝ) + 1))).indicator v) p.q (volume.restrict (Ioi b)))
      atTop (𝓝 0) := by
  let μ := volume.restrict (Ioi b)
  let tail : ℕ → Set ℝ := fun n => Ioi (b + ((n : ℝ) + 1))
  let F : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (tail n).indicator (fun t => ‖v t‖ₑ ^ p.val)
  have hp0 : p.q ≠ 0 := p.q_ne_zero
  have hptop : p.q ≠ (∞ : ℝ≥0∞) := p.q_lt_top.ne
  have hfin : ∫⁻ t, ‖v t‖ₑ ^ p.val ∂μ < (∞ : ℝ≥0∞) := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hptop hv.eLpNorm_lt_top
    simpa [μ, PParabolic.Exponent.q_toReal] using h
  have hmeas (n : ℕ) : AEMeasurable (F n) μ := by
    exact (hv.aestronglyMeasurable.enorm.pow_const p.val).indicator measurableSet_Ioi
  have hanti : ∀ᵐ t ∂μ, Antitone (fun n => F n t) := by
    apply ae_of_all
    intro t n m hnm
    have hsub : tail m ⊆ tail n := by
      intro x hx
      change b + ((n : ℝ) + 1) < x
      calc
        b + ((n : ℝ) + 1) ≤ b + ((m : ℝ) + 1) := by
          have hnmreal : (n : ℝ) ≤ m := by exact_mod_cast hnm
          nlinarith
        _ < x := hx
    by_cases hm : t ∈ tail m
    · have hn : t ∈ tail n := hsub hm
      simp [F, hn, hm]
    · simp [F, hm]
  have h0 : ∫⁻ t, F 0 t ∂μ ≠ (∞ : ℝ≥0∞) := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ hfin
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ tail 0 <;> simp [F, ht]
  have hpoint (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (t - b)
    have htN : t ≤ b + ((N : ℝ) + 1) := by linarith
    have hevent : ∀ᶠ n : ℕ in atTop, F n t = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have htn : t ≤ b + ((n : ℝ) + 1) := by
        have hNn : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hn 1
        linarith
      simp [F, tail, not_lt.mpr htn]
    have heq : (fun _ : ℕ => (0 : ℝ≥0∞)) =ᶠ[atTop] (fun n => F n t) :=
      hevent.mono fun _ h => h.symm
    exact tendsto_const_nhds.congr' heq
  have hlin : Tendsto (fun n => ∫⁻ t, F n t ∂μ) atTop (𝓝 0) := by
    simpa [F] using
      (lintegral_tendsto_of_tendsto_of_antitone hmeas hanti h0
        (Eventually.of_forall hpoint))
  have htail : Tendsto
      (fun n => ∫⁻ t in tail n, ‖v t‖ₑ ^ p.val ∂μ) atTop (𝓝 0) := by
    simpa [F, tail, μ] using hlin
  have hnorm (n : ℕ) :
      eLpNorm ((tail n).indicator v) p.q μ =
        (∫⁻ t in tail n, ‖v t‖ₑ ^ p.val ∂μ) ^ (1 / p.val) := by
    have hs : MeasurableSet (tail n) := measurableSet_Ioi
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hv.aestronglyMeasurable.restrict]
    simp [tail, μ, PParabolic.Exponent.q_toReal]
  have hroot : Tendsto
      (fun n => (∫⁻ t in tail n, ‖v t‖ₑ ^ p.val ∂μ) ^ (1 / p.val))
      atTop (𝓝 0) := by
    have hpR : 0 < 1 / p.val := one_div_pos.mpr p.pos
    simpa only [ENNReal.zero_rpow_of_pos hpR] using htail.ennrpow_const (1 / p.val)
  exact hroot.congr' (Eventually.of_forall fun n => (hnorm n).symm)


theorem cutoff_tail_eLpNorm_tendsto_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    Tendsto
      (fun R : ℝ => eLpNorm ((Ioi (b + R)).indicator v) p.q
        (volume.restrict (Ioi b)))
      atTop (𝓝 0) := by
  have hnat := cutoff_tail_eLpNorm_tendsto p b v hv
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact (ENNReal.not_lt_zero ha).elim
  · intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop,
        eLpNorm ((Ioi (b + ((n : ℝ) + 1))).indicator v) p.q
          (volume.restrict (Ioi b)) < ε :=
      hnat.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with R hR
    have hsubset : Ioi (b + R) ⊆ Ioi (b + ((N : ℝ) + 1)) := by
      intro t ht
      change b + R < t at ht
      change b + ((N : ℝ) + 1) < t
      exact lt_of_le_of_lt (by nlinarith) ht
    have hmono :
        eLpNorm ((Ioi (b + R)).indicator v) p.q (volume.restrict (Ioi b)) ≤
          eLpNorm ((Ioi (b + ((N : ℝ) + 1))).indicator v) p.q
            (volume.restrict (Ioi b)) := by
      apply eLpNorm_mono_ae (hv.aestronglyMeasurable.indicator measurableSet_Ioi)
      apply Eventually.of_forall
      intro t
      by_cases ht : t ∈ Ioi (b + R)
      · have htN : t ∈ Ioi (b + ((N : ℝ) + 1)) := hsubset ht
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem htN]
      · by_cases htN : t ∈ Ioi (b + ((N : ℝ) + 1))
        · simp [Set.indicator_of_notMem ht, Set.indicator_of_mem htN]
        · simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem htN]
    exact lt_of_le_of_lt hmono (hN N le_rfl)


/--
The one-bottom cutoffs converge to the identity in the full-ray `Lp(X)` norm
as the real radius tends to infinity. -/
theorem tendsto_eLpNorm_rayCutoff_smul_sub
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    Tendsto
      (fun R : ℝ => eLpNorm
        (fun t => rayCutoff b R t • v t - v t)
        p.q (volume.restrict (Ioi b)))
      atTop (𝓝 0) := by
  have htail := cutoff_tail_eLpNorm_tendsto_real p b v hv
  have hle {R : ℝ} (hR : 0 < R) :
      eLpNorm
        (fun t => rayCutoff b R t • v t - v t)
        p.q (volume.restrict (Ioi b)) ≤
      eLpNorm ((Ioi (b + R)).indicator v) p.q
        (volume.restrict (Ioi b)) := by
    have hRange (t : ℝ) :
        0 ≤ rayCutoff b R t ∧
          rayCutoff b R t ≤ 1 := by
      dsimp [rayCutoff]
      constructor
      · linarith [Real.smoothTransition.le_one ((t - (b + R)) / R)]
      · linarith [Real.smoothTransition.nonneg ((t - (b + R)) / R)]
    have hPlateau (t : ℝ) (ht : t ≤ b + R) :
        rayCutoff b R t = 1 := by
      dsimp [rayCutoff]
      have harg : (t - (b + R)) / R ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · linarith
        · exact hR.le
      rw [Real.smoothTransition.zero_of_nonpos harg]
      ring
    have hm : Continuous (rayCutoff b R) := by
      unfold rayCutoff
      fun_prop
    apply eLpNorm_mono_ae ((hm.aestronglyMeasurable.smul hv.aestronglyMeasurable).sub
      hv.aestronglyMeasurable)
    apply Eventually.of_forall
    intro t
    have hsmul :
        rayCutoff b R t • v t - v t =
          (rayCutoff b R t - 1) • v t := by
      rw [sub_smul, one_smul]
    change ‖rayCutoff b R t • v t - v t‖ ≤ _
    rw [hsmul]
    by_cases ht : t ∈ Ioi (b + R)
    · have hcoef :
          |rayCutoff b R t - 1| ≤ 1 := by
        apply abs_le.mpr
        constructor <;> linarith [hRange t]
      simpa [norm_smul, Real.norm_eq_abs, Set.indicator_of_mem ht] using
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg (v t))
    · have htle : t ≤ b + R := le_of_not_gt ht
      simp [Set.indicator_of_notMem ht, hPlateau t htle]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htail ?_ ?_
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hle hR


private theorem continuationCutoff_deriv (b R t : ℝ) :
    deriv (rayCutoff b R) t =
      -deriv Real.smoothTransition ((t - (b + R)) / R) * R⁻¹ := by
  let g : ℝ → ℝ := fun s => (s - (b + R)) / R
  have hg : HasDerivAt g R⁻¹ t := by
    have h := (((hasDerivAt_id t).sub_const (b + R)).div_const R)
    simpa [g, one_div] using h
  have hσCD : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hσ := (hσCD.differentiable (by simp) (g t)).hasDerivAt
  have hcomp := hσ.comp t hg
  change HasDerivAt (fun s => Real.smoothTransition (g s)) _ t at hcomp
  have hcut := (hasDerivAt_const t (1 : ℝ)).sub hcomp
  change HasDerivAt (rayCutoff b R) _ t at hcut
  calc
    deriv (rayCutoff b R) t =
        0 - deriv Real.smoothTransition (g t) * R⁻¹ := by
      simpa [rayCutoff, g, Function.comp_def] using hcut.deriv
    _ = -deriv Real.smoothTransition (g t) * R⁻¹ := by ring
    _ = _ := rfl


/--
The explicit smooth cutoff profile on the positive continuation ray. -/
theorem rayCutoff_spec (b : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ContDiff ℝ (⊤ : ℕ∞) (rayCutoff b R) ∧
      (∀ t, 0 ≤ rayCutoff b R t ∧
        rayCutoff b R t ≤ 1) ∧
      (∀ t, t ≤ b + R → rayCutoff b R t = 1) ∧
      (∀ t, b + 2 * R ≤ t → rayCutoff b R t = 0) ∧
      (∀ t, ‖deriv (rayCutoff b R) t‖ ≤ C / R) := by
  let C := cutoffTransitionDerivBound
  have hC0 := cutoffTransitionDerivBound_spec.1
  have hC := cutoffTransitionDerivBound_spec.2
  refine ⟨C, hC0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rayCutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const R))
  · intro t
    constructor
    · dsimp [rayCutoff]
      linarith [Real.smoothTransition.le_one ((t - (b + R)) / R)]
    · dsimp [rayCutoff]
      linarith [Real.smoothTransition.nonneg ((t - (b + R)) / R)]
  · intro t ht
    unfold rayCutoff
    have harg : (t - (b + R)) / R ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact hR.le
    rw [Real.smoothTransition.zero_of_nonpos harg]
    ring
  · intro t ht
    unfold rayCutoff
    have harg : 1 ≤ (t - (b + R)) / R := by
      apply (le_div_iff₀ hR).2
      nlinarith
    rw [Real.smoothTransition.one_of_one_le harg]
    ring
  · intro t
    rw [continuationCutoff_deriv]
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have habs : |R⁻¹| = R⁻¹ := abs_of_nonneg (inv_nonneg.mpr hR.le)
    rw [habs]
    calc
      |deriv Real.smoothTransition ((t - (b + R)) / R)| * R⁻¹ ≤ C * R⁻¹ :=
        mul_le_mul_of_nonneg_right (hC _) (inv_nonneg.mpr hR.le)
      _ = C / R := by rw [div_eq_mul_inv]


/--
One fixed constant controls the derivative of the entire cutoff family. -/
theorem exists_uniform_deriv_rayCutoff_bound (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 0 < R → ∀ t,
      ‖deriv (rayCutoff b R) t‖ ≤ C / R := by
  refine ⟨cutoffTransitionDerivBound,
    cutoffTransitionDerivBound_spec.1, ?_⟩
  intro R hR t
  rw [continuationCutoff_deriv, Real.norm_eq_abs, abs_mul, abs_neg]
  have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  rw [abs_of_nonneg hRinv]
  calc
    |deriv Real.smoothTransition ((t - (b + R)) / R)| * R⁻¹ ≤
        cutoffTransitionDerivBound * R⁻¹ :=
      mul_le_mul_of_nonneg_right
        (cutoffTransitionDerivBound_spec.2 _) hRinv
    _ = cutoffTransitionDerivBound / R := by rw [div_eq_mul_inv]


/--
Each cutoff path remains in the full-ray value `Lp` space. -/
theorem continuation_cutoff_value_memLp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b R : ℝ) (hR : 0 < R) (v : ℝ → X)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    MemLp (fun t => rayCutoff b R t • v t) p.q
      (volume.restrict (Ioi b)) := by
  obtain ⟨C, hC, hCD, hRange, hPlateau, hZero, hDeriv⟩ :=
    rayCutoff_spec b hR
  have hmeas : AEStronglyMeasurable
      (fun t => rayCutoff b R t • v t) (volume.restrict (Ioi b)) :=
    hCD.continuous.aestronglyMeasurable.smul hv.aestronglyMeasurable
  apply hv.of_le hmeas
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hRange t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hRange t).2


theorem continuationCutoff_deriv_eq_zero_left
    (b R t : ℝ) (hR : 0 < R) (ht : t < b + R) :
    deriv (rayCutoff b R) t = 0 := by
  have he : rayCutoff b R =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    dsimp [rayCutoff]
    change s < b + R at hs
    have harg : (s - (b + R)) / R ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact hR.le
    rw [Real.smoothTransition.zero_of_nonpos harg]
    ring
  exact he.deriv_eq.trans (deriv_const t 1)


theorem continuationCutoff_deriv_eq_zero_right
    (b R t : ℝ) (hR : 0 < R) (ht : b + 2 * R < t) :
    deriv (rayCutoff b R) t = 0 := by
  have he : rayCutoff b R =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    dsimp [rayCutoff]
    change b + 2 * R < s at hs
    have harg : 1 ≤ (s - (b + R)) / R := by
      apply (le_div_iff₀ hR).2
      nlinarith
    rw [Real.smoothTransition.one_of_one_le harg]
    ring
  exact he.deriv_eq.trans (deriv_const t 0)


theorem continuationCutoff_deriv_term_restrict_eq
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : X →L[ℝ] Y) (v : ℝ → X) (b R : ℝ) (hR : 0 < R)
    (q : ℝ≥0∞) :
    eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t)) q
        (volume.restrict (Ioi b)) =
      eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t)) q
        (volume.restrict (Ioo (b + R) (b + 2 * R))) := by
  let low := b + R
  let high := b + 2 * R
  let s := Ioo low high
  let f : ℝ → Y := fun t => deriv (rayCutoff b R) t • j (v t)
  let μ := volume.restrict (Ioi b)
  have hsubset : s ⊆ Ioi b := by
    intro t ht
    exact lt_trans (by dsimp [low]; linarith) ht.1
  have hμsingle (c : ℝ) : μ {c} = 0 := by
    change volume.restrict (Ioi b) {c} = 0
    rw [Measure.restrict_apply (by measurability)]
    apply le_antisymm
    · calc
        volume ({c} ∩ Ioi b) ≤ volume {c} := measure_mono inter_subset_left
        _ = 0 := Real.volume_singleton
    · exact bot_le
  have hnotLow : ∀ᵐ t ∂μ, t ≠ low := by
    rw [ae_iff]
    simp only [not_not]
    exact hμsingle low
  have hnotHigh : ∀ᵐ t ∂μ, t ≠ high := by
    rw [ae_iff]
    simp only [not_not]
    exact hμsingle high
  have hf : f =ᵐ[μ] s.indicator f := by
    filter_upwards [hnotLow, hnotHigh] with t htl hth
    by_cases hs : t ∈ s
    · simp [s, hs]
    · have hsplit : t ≤ low ∨ high ≤ t := by
        have hnot : ¬ (low < t ∧ t < high) := by
          simpa [s, mem_Ioo] using hs
        rcases not_and_or.mp hnot with hleft | hright
        · exact Or.inl (le_of_not_gt hleft)
        · exact Or.inr (le_of_not_gt hright)
      rcases hsplit with hleft | hright
      · have hlt : t < low := by
          by_contra h
          have hle : low ≤ t := le_of_not_gt h
          have heq : t = low := le_antisymm hleft hle
          exact htl heq
        dsimp [f]
        rw [continuationCutoff_deriv_eq_zero_left b R t hR (by dsimp [low] at hlt ⊢; exact hlt)]
        simp [s, hs]
      · have hgt : high < t := by
          by_contra h
          have hle : t ≤ high := le_of_not_gt h
          have heq : t = high := le_antisymm hle hright
          exact hth heq
        dsimp [f]
        rw [continuationCutoff_deriv_eq_zero_right b R t hR (by dsimp [high] at hgt ⊢; exact hgt)]
        simp [s, hs]
  calc
    eLpNorm f q μ = eLpNorm (s.indicator f) q μ := eLpNorm_congr_ae hf
    _ = eLpNorm f q (μ.restrict s) := eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet
    _ = eLpNorm f q (volume.restrict s) := by
      rw [Measure.restrict_restrict_of_subset hsubset]
    _ = eLpNorm f q (volume.restrict (Ioo (b + R) (b + 2 * R))) := rfl
    _ = _ := rfl


/--
Compact time data lie in the plateau of the cutoff once its transition is moved
past the compact set. -/
theorem rayCutoff_eventually_eq_one_on_compact
    {K : Set ℝ} (hK : IsCompact K) (b : ℝ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ t ∈ K,
      rayCutoff b R t = 1 := by
  obtain ⟨M, hM⟩ := hK.bddAbove
  refine ⟨max 1 (M - b), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro R hR t ht
  have hRpos : 0 < R := by
    have hR1 : 1 ≤ R := (le_max_left (1 : ℝ) (M - b)).trans hR
    linarith
  obtain ⟨C, hC, hCD, hRange, hPlateau, hZero, hDeriv⟩ :=
    rayCutoff_spec b hRpos
  apply hPlateau t
  have hMR : M - b ≤ R := (le_max_right (1 : ℝ) (M - b)).trans hR
  linarith [hM ht]


/--
The tail estimate on the actual transition strip has the exact power `R^(-2/p)`.
-/
theorem eLpNorm_deriv_rayCutoff_smul_le_on_strip
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] Y) (v : ℝ → X) (b R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C)
    (hη' : ∀ t, ‖deriv (rayCutoff b R) t‖ ≤ C / R)
    (hv : MemLp v p.q (volume.restrict (Ioo (b + R) (b + 2 * R)))) :
    eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioo (b + R) (b + 2 * R))) ≤
      ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) *
        eLpNorm v p.q (volume.restrict (Ioo (b + R) (b + 2 * R))) := by
  let μ := volume.restrict (Ioo (b + R) (b + 2 * R))
  have hμ : μ Set.univ = ENNReal.ofReal R := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    ring
  have hexp : 1 / p.dual.val - 1 / p.val = 1 - 2 / p.val := by
    rw [PParabolic.Exponent.dual_val, PParabolic.Exponent.conjugate]
    have hp0 : p.val ≠ 0 := ne_of_gt p.pos
    have hp1 : p.val - 1 ≠ 0 := ne_of_gt (by linarith [p.one_lt])
    field_simp
    ring
  have hscale : C / R * ‖j‖ * R ^ (1 - 2 / p.val) =
      C * ‖j‖ * R ^ (-(2 / p.val)) := by
    rw [Real.rpow_sub hR 1 (2 / p.val), Real.rpow_one, Real.rpow_neg hR.le]
    have hpow : 0 < R ^ (2 / p.val) := Real.rpow_pos_of_pos hR _
    field_simp [ne_of_gt hR, ne_of_gt hpow]
  have hbase := eLpNorm_smul_map_le_on_finiteMeasure
    p hp2 j v (fun t => deriv (rayCutoff b R) t) hC hR hη'
    ((rayCutoff_spec b hR).choose_spec.2.1.continuous_deriv (by simp)).aestronglyMeasurable hv
  change eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
      p.dual.q μ ≤ _ at hbase
  rw [hμ, hexp] at hbase
  have hcoef :
      ENNReal.ofReal (C / R * ‖j‖) * ENNReal.ofReal R ^ (1 - 2 / p.val) =
        ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) := by
    rw [ENNReal.ofReal_rpow_of_pos hR]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C / R * ‖j‖)]
    rw [hscale]
  calc
    eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q μ ≤
      ENNReal.ofReal (C / R * ‖j‖) *
        (eLpNorm v p.q μ * ENNReal.ofReal R ^ (1 - 2 / p.val)) := hbase
    _ = ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) * eLpNorm v p.q μ := by
      calc
        ENNReal.ofReal (C / R * ‖j‖) *
            (eLpNorm v p.q μ * ENNReal.ofReal R ^ (1 - 2 / p.val)) =
          (ENNReal.ofReal (C / R * ‖j‖) * ENNReal.ofReal R ^ (1 - 2 / p.val)) *
            eLpNorm v p.q μ := by ac_rfl
        _ = ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) * eLpNorm v p.q μ := by
          rw [hcoef]
    _ = _ := rfl


/--
The strip estimate can be measured against the single global continuation
`Lp` norm. -/
theorem eLpNorm_deriv_rayCutoff_smul_le_of_memLp_ray
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] Y) (v : ℝ → X) (b R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C)
    (hη' : ∀ t, ‖deriv (rayCutoff b R) t‖ ≤ C / R)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioo (b + R) (b + 2 * R))) ≤
      ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) *
        eLpNorm v p.q (volume.restrict (Ioi b)) := by
  have hstrip_subset : Ioo (b + R) (b + 2 * R) ⊆ Ioi b := by
    intro t ht
    exact lt_trans (by linarith) ht.1
  have hmeas : volume.restrict (Ioo (b + R) (b + 2 * R)) ≤
      volume.restrict (Ioi b) := Measure.restrict_mono_set volume hstrip_subset
  have hvstrip : MemLp v p.q (volume.restrict (Ioo (b + R) (b + 2 * R))) :=
    hv.mono_measure hmeas
  calc
    eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioo (b + R) (b + 2 * R))) ≤
      ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) *
        eLpNorm v p.q (volume.restrict (Ioo (b + R) (b + 2 * R))) :=
      eLpNorm_deriv_rayCutoff_smul_le_on_strip
        p hp2 j v b R C hR hC hη' hvstrip
    _ ≤ ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) *
        eLpNorm v p.q (volume.restrict (Ioi b)) :=
      mul_le_mul_of_nonneg_left (eLpNorm_mono_measure v hmeas) (by positivity)


/--
The exact transition-strip estimate holds for the derivative error measured on
the entire continuation ray. -/
theorem eLpNorm_deriv_rayCutoff_smul_le_on_ray
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] Y) (v : ℝ → X) (b R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C)
    (hη' : ∀ t, ‖deriv (rayCutoff b R) t‖ ≤ C / R)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) *
        eLpNorm v p.q (volume.restrict (Ioo (b + R) (b + 2 * R))) := by
  have hstrip := eLpNorm_deriv_rayCutoff_smul_le_on_strip
    p hp2 j v b R C hR hC hη'
      (hv.mono_measure (Measure.restrict_mono_set volume (by
        intro t ht
        exact lt_trans (by linarith) ht.1)))
  rw [continuationCutoff_deriv_term_restrict_eq j v b R hR p.dual.q]
  exact hstrip


/--
The derivative error restricted to the transition strip tends to zero by the
exact strip estimate and the single global continuation `Lp` norm. -/
theorem tendsto_eLpNorm_deriv_rayCutoff_smul_on_strip
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] Y) (v : ℝ → X) (b : ℝ)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    Tendsto
      (fun R => eLpNorm
        (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioo (b + R) (b + 2 * R))))
      atTop (𝓝 0) := by
  let C := cutoffTransitionDerivBound
  have hreal : Tendsto (fun R : ℝ => (C * ‖j‖) * R ^ (-(2 / p.val)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ => R ^ (-(2 / p.val))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by positivity : 0 < 2 / p.val)
    simpa using tendsto_const_nhds.mul hpow
  have hcoeff : Tendsto
      (fun R : ℝ => ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hreal
    simpa using h
  have hbound : Tendsto
      (fun R : ℝ => ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) *
        eLpNorm v p.q (volume.restrict (Ioi b))) atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.mul_const hcoeff
      (Or.inr (ne_of_lt hv.eLpNorm_lt_top))
    simpa using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · exact Eventually.of_forall fun R => bot_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact eLpNorm_deriv_rayCutoff_smul_le_of_memLp_ray
      p hp2 j v b R C hR cutoffTransitionDerivBound_spec.1
      (fun t => by
        rw [continuationCutoff_deriv, Real.norm_eq_abs,
          abs_mul, abs_neg]
        have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
        rw [abs_of_nonneg hRinv]
        calc
          |deriv Real.smoothTransition ((t - (b + R)) / R)| * R⁻¹ ≤
              cutoffTransitionDerivBound * R⁻¹ :=
            mul_le_mul_of_nonneg_right (cutoffTransitionDerivBound_spec.2 _) hRinv
          _ = cutoffTransitionDerivBound / R := by
            rw [div_eq_mul_inv])
      hv


/--
The cutoff-derivative error tends to zero in the full-ray dual `Lp` norm. Its
support is confined to the transition strip up to its measure-zero endpoints. -/
theorem tendsto_eLpNorm_deriv_rayCutoff_smul_on_ray
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] Y) (v : ℝ → X) (b : ℝ)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    Tendsto
      (fun R => eLpNorm
        (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioi b)))
      atTop (𝓝 0) := by
  have hstrip := tendsto_eLpNorm_deriv_rayCutoff_smul_on_strip
    p hp2 j v b hv
  have heq :
      (fun R => eLpNorm
        (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioi b))) =ᶠ[atTop]
      (fun R => eLpNorm
        (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioo (b + R) (b + 2 * R)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact continuationCutoff_deriv_term_restrict_eq j v b R hR p.dual.q
  exact hstrip.congr' heq.symm


/--
For each positive radius, the derivative error belongs to the global dual `Lp`
carrier. -/
theorem continuation_cutoff_derivative_error_memLp
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] Y) (v : ℝ → X) (b R : ℝ) (hR : 0 < R)
    (hv : MemLp v p.q (volume.restrict (Ioi b))) :
    MemLp (fun t => deriv (rayCutoff b R) t • j (v t))
      p.dual.q (volume.restrict (Ioi b)) := by
  let strip := Ioo (b + R) (b + 2 * R)
  have hsubset : strip ⊆ Ioi b := by
    intro t ht
    exact lt_trans (by linarith) ht.1
  have hmeasure : volume.restrict strip ≤ volume.restrict (Ioi b) :=
    Measure.restrict_mono_set volume hsubset
  have hvstrip : MemLp v p.q (volume.restrict strip) := hv.mono_measure hmeasure
  obtain ⟨C, hC, hCD, hRange, hPlateau, hZero, hDeriv⟩ :=
    rayCutoff_spec b hR
  have hstrip := eLpNorm_deriv_rayCutoff_smul_le_on_strip
    p hp2 j v b R C hR hC hDeriv hvstrip
  have hfinite :
      eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict strip) < (∞ : ℝ≥0∞) := by
    apply lt_of_le_of_lt hstrip
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvstrip.eLpNorm_lt_top
  have hnorm := continuationCutoff_deriv_term_restrict_eq
    j v b R hR p.dual.q
  have hfull :
      eLpNorm (fun t => deriv (rayCutoff b R) t • j (v t))
        p.dual.q (volume.restrict (Ioi b)) < (∞ : ℝ≥0∞) := by
    rw [hnorm]
    simpa only [strip] using hfinite
  have hmeas : AEStronglyMeasurable
      (fun t => deriv (rayCutoff b R) t • j (v t))
      (volume.restrict (Ioi b)) := by
    have hderivContinuous : Continuous (deriv (rayCutoff b R)) :=
      hCD.continuous_deriv (by simp)
    exact hderivContinuous.aestronglyMeasurable.smul
      (j.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  exact (memLp_iff_eLpNorm_of_ne_zero p.dual.q_ne_zero).2 hfull


/--
The same cutoff family converges to the identity in the exact dual `Lp` norm. -/
theorem tendsto_eLpNorm_rayCutoff_smul_sub_dual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PParabolic.Exponent) (b : ℝ) (d : ℝ → Y)
    (hd : MemLp d p.dual.q (volume.restrict (Ioi b))) :
    Tendsto
      (fun R : ℝ => eLpNorm
        (fun t => rayCutoff b R t • d t - d t)
        p.dual.q (volume.restrict (Ioi b)))
      atTop (𝓝 0) := by
  exact tendsto_eLpNorm_rayCutoff_smul_sub p.dual b d hd


end PParabolic.FunctionSpaces.Internal.Evolution

namespace PParabolic.FunctionSpaces.Internal.Evolution

private theorem rayCutoff_spec_with_derivative_bound (b : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (rayCutoff b R) ∧
    (∀ t, 0 ≤ rayCutoff b R t ∧ rayCutoff b R t ≤ 1) ∧
    (∀ t, t ≤ b + R → rayCutoff b R t = 1) ∧
    (∀ t, b + 2 * R ≤ t → rayCutoff b R t = 0) ∧
    (∀ t, ‖deriv (rayCutoff b R) t‖ ≤ cutoffTransitionDerivBound / R) := by
  let C := cutoffTransitionDerivBound
  have hC0 := cutoffTransitionDerivBound_spec.1
  have hC := cutoffTransitionDerivBound_spec.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold rayCutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const R))
  · intro t
    constructor
    · dsimp [rayCutoff]
      linarith [Real.smoothTransition.le_one ((t - (b + R)) / R)]
    · dsimp [rayCutoff]
      linarith [Real.smoothTransition.nonneg ((t - (b + R)) / R)]
  · intro t ht
    unfold rayCutoff
    have harg : (t - (b + R)) / R ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact hR.le
    rw [Real.smoothTransition.zero_of_nonpos harg]
    ring
  · intro t ht
    unfold rayCutoff
    have harg : 1 ≤ (t - (b + R)) / R := by
      apply (le_div_iff₀ hR).2
      nlinarith
    rw [Real.smoothTransition.one_of_one_le harg]
    ring
  · intro t
    have hderiv (s : ℝ) :
        deriv (rayCutoff b R) s =
          -deriv Real.smoothTransition ((s - (b + R)) / R) * R⁻¹ := by
      let g : ℝ → ℝ := fun r => (r - (b + R)) / R
      have hg : HasDerivAt g R⁻¹ s := by
        have h := (((hasDerivAt_id s).sub_const (b + R)).div_const R)
        simpa [g, one_div] using h
      have hσCD : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
        Real.smoothTransition.contDiff
      have hσ := (hσCD.differentiable (by simp) (g s)).hasDerivAt
      have hcomp := hσ.comp s hg
      change HasDerivAt (fun r => Real.smoothTransition (g r)) _ s at hcomp
      have hcut := (hasDerivAt_const s (1 : ℝ)).sub hcomp
      change HasDerivAt
        (rayCutoff b R) _ s at hcut
      calc
        deriv (rayCutoff b R) s =
            -(deriv Real.smoothTransition (g s) * R⁻¹) := by
          simpa only [zero_sub] using hcut.deriv
        _ = -deriv Real.smoothTransition (g s) * R⁻¹ := by ring
        _ = -deriv Real.smoothTransition ((s - (b + R)) / R) * R⁻¹ := rfl
    rw [hderiv, Real.norm_eq_abs, abs_mul, abs_neg]
    rw [abs_of_nonneg (inv_nonneg.mpr hR.le)]
    calc
      |deriv Real.smoothTransition ((t - (b + R)) / R)| * R⁻¹ ≤ C * R⁻¹ :=
        mul_le_mul_of_nonneg_right (hC _) (inv_nonneg.mpr hR.le)
      _ = C / R := by rw [div_eq_mul_inv]


/-- The rank-one Bochner test for evaluating a ray dual functional on a
compact scalar test and a fixed Banach vector. -/
noncomputable def rayScalarTestToLp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (φ : ℝ → ℝ) (x : X)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
  have hcont : Continuous (fun t : ℝ => φ t • x) := hφ.continuous.smul continuous_const
  have hc' : HasCompactSupport (fun t : ℝ => φ t • x) := hc.smul_right
  exact (hcont.memLp_of_hasCompactSupport hc').toLp _


private theorem cutoff_ray_test_memLp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (φ : ℝ → ℝ) (x : X)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    MemLp (fun t => φ t • x) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
  have hcont : Continuous (fun t : ℝ => φ t • x) := hφ.continuous.smul continuous_const
  have hc' : HasCompactSupport (fun t : ℝ => φ t • x) := hc.smul_right
  exact hcont.memLp_of_hasCompactSupport hc'


private theorem cutoff_pairing_test
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ)
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (hrep : PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d = L)
    (φ : ℝ → ℝ) (x : X) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    L (rayScalarTestToLp p b φ x hφ hc) =
      ∫ t, (d t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have htest_ae :
      (rayScalarTestToLp p b φ x hφ hc : ℝ → X) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.rayVolume b] (fun t => φ t • x) := by
    dsimp [rayScalarTestToLp]
    exact (cutoff_ray_test_memLp p b φ x hφ hc).coeFn_toLp
  have h := congrArg (fun F : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) =>
    F (rayScalarTestToLp p b φ x hφ hc)) hrep
  have hpair :
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d
        (rayScalarTestToLp p b φ x hφ hc) =
      ∫ t, (d t) (rayScalarTestToLp p b φ x hφ hc t)
        ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
    rw [PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing, ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [htest_ae] with t ht
    simp [ht]
  calc
    _ = PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d
          (rayScalarTestToLp p b φ x hφ hc) := h.symm
    _ = ∫ t, (d t) (rayScalarTestToLp p b φ x hφ hc t)
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := hpair
    _ = ∫ t, (d t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
      apply integral_congr_ae
      filter_upwards [htest_ae] with t ht
      rw [ht]
      simp only [map_smul, smul_eq_mul, mul_comm]


/--
Multiplication by the cutoff preserves full-ray `Lp'` membership for a dual path. -/
private theorem continuation_cutoff_dual_value_memLp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b R : ℝ) (hR : 0 < R)
    (d : ℝ → StrongDual ℝ X)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    MemLp
      (fun t => rayCutoff b R t • d t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
  have hdata := rayCutoff_spec_with_derivative_bound b hR
  have hmeas : AEStronglyMeasurable
      (fun t => rayCutoff b R t • d t)
      (PParabolic.FunctionSpaces.Evolution.rayVolume b) := hdata.1.continuous.aestronglyMeasurable.smul hd.aestronglyMeasurable
  apply hd.of_le hmeas
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hdata.2.1 t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hdata.2.1 t).2


private theorem cutoff_eLpNorm_add_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (q : ℝ≥0∞) (f g : α → E)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hq : 1 ≤ q) :
    eLpNorm (fun t => f t + g t) q μ ≤ eLpNorm f q μ + eLpNorm g q μ := by
  exact eLpNorm_add_le (μ := μ) (p := q) hq


private theorem cutoff_combined_dual_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (j : X →L[ℝ] StrongDual ℝ X)
    (v : ℝ → X) (d : ℝ → StrongDual ℝ X) (b : ℝ)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    Tendsto
      (fun R => eLpNorm
        (fun t =>
          rayCutoff b R t • d t +
            deriv (rayCutoff b R) t • j (v t) - d t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
      atTop (𝓝 0) := by
  have hcut := tendsto_eLpNorm_rayCutoff_smul_sub_dual p b d hd
  have herr := tendsto_eLpNorm_deriv_rayCutoff_smul_on_ray
    p hp2 j v b hv
  have hsum : Tendsto
      (fun R =>
        eLpNorm
            (fun t => rayCutoff b R t • d t - d t)
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) +
          eLpNorm
            (fun t => deriv (rayCutoff b R) t • j (v t))
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
      atTop (𝓝 0) := by
    simpa using hcut.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum ?_ ?_
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hηd := continuation_cutoff_dual_value_memLp
      p b R hR d hd
    have hηdsub := hηd.sub hd
    have hη'j := continuation_cutoff_derivative_error_memLp
      p hp2 j v b R hR hv
    have hpoint (t : ℝ) :
        rayCutoff b R t • d t +
            deriv (rayCutoff b R) t • j (v t) - d t =
          (rayCutoff b R t • d t - d t) +
            deriv (rayCutoff b R) t • j (v t) := by
      abel
    have hpointwise :
        (fun t =>
          rayCutoff b R t • d t +
            deriv (rayCutoff b R) t • j (v t) - d t) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.rayVolume b]
        (fun t =>
          (rayCutoff b R t • d t - d t) +
            deriv (rayCutoff b R) t • j (v t)) := by
      filter_upwards with t
      exact hpoint t
    have hleft : AEStronglyMeasurable
        (fun t => rayCutoff b R t • d t - d t)
        (PParabolic.FunctionSpaces.Evolution.rayVolume b) := hηdsub.aestronglyMeasurable
    have hright : AEStronglyMeasurable
        (fun t => deriv (rayCutoff b R) t • j (v t))
        (PParabolic.FunctionSpaces.Evolution.rayVolume b) := hη'j.aestronglyMeasurable
    have hpone : (1 : ℝ≥0∞) ≤ p.dual.q := p.dual.q_one_lt.le
    calc
      eLpNorm
          (fun t =>
            rayCutoff b R t • d t +
              deriv (rayCutoff b R) t • j (v t) - d t)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        eLpNorm
          (fun t =>
            (rayCutoff b R t • d t - d t) +
              deriv (rayCutoff b R) t • j (v t))
          p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) := eLpNorm_congr_ae hpointwise
      _ ≤
        eLpNorm
            (fun t => rayCutoff b R t • d t - d t)
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) +
          eLpNorm
            (fun t => deriv (rayCutoff b R) t • j (v t))
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
        cutoff_eLpNorm_add_le (PParabolic.FunctionSpaces.Evolution.rayVolume b) p.dual.q
          (fun t => rayCutoff b R t • d t - d t)
          (fun t => deriv (rayCutoff b R) t • j (v t))
          hleft hright hpone


private noncomputable def rayCutoffValueToLp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) (R : ℝ) :
    Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
  if hR : 0 < R then
    (continuation_cutoff_value_memLp p b R hR v hv).toLp
      (fun t => rayCutoff b R t • v t)
  else hv.toLp v


private theorem cutoff_value_lp_coe
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) {R : ℝ} (hR : 0 < R) :
    (rayCutoffValueToLp p b v hv R : ℝ → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
      (fun t => rayCutoff b R t • v t) := by
  simp only [rayCutoffValueToLp, dif_pos hR]
  exact (continuation_cutoff_value_memLp p b R hR v hv).coeFn_toLp


private theorem cutoff_value_lp_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    Tendsto (rayCutoffValueToLp p b v hv) atTop (𝓝 (hv.toLp v)) := by
  have herr := tendsto_eLpNorm_rayCutoff_smul_sub p b v hv
  have herrorReal : Tendsto
      (fun R => (eLpNorm
        (fun t => rayCutoff b R t • v t - v t)
        p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal)
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp herr
  have hdist : Tendsto
      (fun R => dist (rayCutoffValueToLp p b v hv R) (hv.toLp v))
      atTop (𝓝 0) := by
    refine herrorReal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [cutoff_value_lp_coe p b v hv hR,
      hv.coeFn_toLp] with t hcut hvcoe
    change rayCutoff b R t • v t - v t =
      ((rayCutoffValueToLp p b v hv R : ℝ → X) t - (hv.toLp v : ℝ → X) t)
    rw [← hcut, ← hvcoe]
  rw [tendsto_iff_dist_tendsto_zero]
  exact hdist


private theorem cutoff_value_energy_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    Tendsto (fun R => ‖rayCutoffValueToLp p b v hv R‖ ^ p.val)
      atTop (𝓝 (‖hv.toLp v‖ ^ p.val)) := by
  have hLp := cutoff_value_lp_tendsto p b v hv
  have hnorm : Tendsto
      (fun R => ‖rayCutoffValueToLp p b v hv R‖) atTop (𝓝 ‖hv.toLp v‖) :=
    continuous_norm.continuousAt.tendsto.comp hLp
  exact (Real.continuousAt_rpow_const ‖hv.toLp v‖ p.val (Or.inr p.pos.le)).tendsto.comp hnorm


private noncomputable def rayCutoffDerivativeToLp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] StrongDual ℝ X) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) (R : ℝ) :
    Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
  if hR : 0 < R then
    let ηd := continuation_cutoff_dual_value_memLp
      p b R hR d (Lp.memLp d)
    let η'j := continuation_cutoff_derivative_error_memLp
      p hp2 j v b R hR hv
    ηd.toLp (fun t => rayCutoff b R t • d t) +
      η'j.toLp (fun t =>
        deriv (rayCutoff b R) t • j (v t))
  else d


private theorem cutoff_derivative_lp_coe
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] StrongDual ℝ X) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    {R : ℝ} (hR : 0 < R) :
    (rayCutoffDerivativeToLp p hp2 j b v hv d R : ℝ → StrongDual ℝ X) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.rayVolume b]
      (fun t => rayCutoff b R t • d t +
        deriv (rayCutoff b R) t • j (v t)) := by
  have hηd := continuation_cutoff_dual_value_memLp
    p b R hR d (Lp.memLp d)
  have hη'j := continuation_cutoff_derivative_error_memLp
    p hp2 j v b R hR hv
  simp only [rayCutoffDerivativeToLp, dif_pos hR]
  filter_upwards [Lp.coeFn_add
      (hηd.toLp (fun t => rayCutoff b R t • d t))
      (hη'j.toLp (fun t =>
        deriv (rayCutoff b R) t • j (v t))),
    hηd.coeFn_toLp, hη'j.coeFn_toLp] with t hadd hηd' hη'j'
  simpa only [Pi.add_apply, hηd', hη'j'] using hadd


private theorem cutoff_derivative_lp_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (j : X →L[ℝ] StrongDual ℝ X) (b : ℝ) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    Tendsto (rayCutoffDerivativeToLp p hp2 j b v hv d) atTop (𝓝 d) := by
  have herr := cutoff_combined_dual_tendsto p hp2 j v (d : ℝ → StrongDual ℝ X)
    b hv (Lp.memLp d)
  have herrorReal : Tendsto
      (fun R => (eLpNorm
        (fun t =>
          rayCutoff b R t • d t +
            deriv (rayCutoff b R) t • j (v t) - d t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal)
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp herr
  have hdist : Tendsto
      (fun R => dist (rayCutoffDerivativeToLp p hp2 j b v hv d R) d)
      atTop (𝓝 0) := by
    refine herrorReal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [cutoff_derivative_lp_coe p hp2 j b v hv d hR] with t hcut
    change (rayCutoff b R t • d t +
        deriv (rayCutoff b R) t • j (v t) - d t) =
      ((rayCutoffDerivativeToLp p hp2 j b v hv d R : ℝ → StrongDual ℝ X) t -
        (d : ℝ → StrongDual ℝ X) t)
    rw [hcut]
  rw [tendsto_iff_dist_tendsto_zero]
  exact hdist


/--
The same functional on the continuation ray has one canonical dual density, and
the actual scalar-test distributional identity obeys the cutoff product rule.
The source hypothesis is the genuine derivative identity against that functional;
the output does not replace it by a caller-supplied density. -/
theorem exists_distributional_time_derivative_rayCutoff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (b : ℝ)
    (j : X →L[ℝ] StrongDual ℝ X)
    (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (hweak : ∀ (x : X) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ Ioi b →
      (∫ t, (j (v t)) x * deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -L (rayScalarTestToLp p b φ x hφ hc)) :
    ∃ d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d = L ∧
      ‖d‖ = ‖L‖ ∧
      (∀ (R : ℝ), 0 < R →
        ∀ (x : X) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioi b →
          (∫ t, (j (rayCutoff b R t • v t)) x * deriv φ t
              ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
            -(∫ t, (rayCutoff b R t • d t +
                deriv (rayCutoff b R) t • j (v t)) x * φ t
              ∂PParabolic.FunctionSpaces.Evolution.rayVolume b)) ∧
      (∀ (R : ℝ), 0 < R →
        MemLp
          (fun t => rayCutoff b R t • v t)
          p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
        MemLp
          (fun t => rayCutoff b R t • d t)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
        MemLp
          (fun t => deriv (rayCutoff b R) t • j (v t))
          p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (R : ℝ), 0 < R →
          eLpNorm
            (fun t =>
              deriv (rayCutoff b R) t • j (v t))
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ≤
          ENNReal.ofReal (C * ‖j‖ * R ^ (-(2 / p.val))) *
            eLpNorm v p.q (volume.restrict (Ioo (b + R) (b + 2 * R)))) ∧
      Tendsto
        (fun R => eLpNorm
          (fun t => deriv (rayCutoff b R) t • j (v t))
          p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
        atTop (𝓝 0) ∧
      Tendsto
        (fun R => eLpNorm
          (fun t => rayCutoff b R t • v t - v t)
          p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
        atTop (𝓝 0) ∧
      Tendsto
        (fun R => eLpNorm
          (fun t =>
            rayCutoff b R t • d t +
              deriv (rayCutoff b R) t • j (v t) - d t)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
        atTop (𝓝 0) ∧
      ∃ vR : ℝ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
        (∀ (R : ℝ), 0 < R →
          (vR R : ℝ → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
            (fun t => rayCutoff b R t • v t)) ∧
        Tendsto vR atTop (𝓝 (hv.toLp v)) ∧
        Tendsto (fun R => ‖vR R‖ ^ p.val) atTop (𝓝 (‖hv.toLp v‖ ^ p.val)) ∧
      ∃ dR : ℝ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
        (∀ (R : ℝ), 0 < R →
          (dR R : ℝ → StrongDual ℝ X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
            (fun t =>
              rayCutoff b R t • d t +
                deriv (rayCutoff b R) t • j (v t))) ∧
        Tendsto dR atTop (𝓝 d) ∧
        (∀ (R : ℝ), 0 < R →
          ∀ (x : X) (φ : ℝ → ℝ)
            (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
            PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) (dR R)
              (rayScalarTestToLp p b φ x hφ hc) =
              ∫ t,
                (rayCutoff b R t • d t +
                  deriv (rayCutoff b R) t • j (v t)) x *
                  φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
  obtain ⟨d, hrep, hnorm⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_ray_dual_density_norm_le p b hX L
  refine ⟨d, hrep, hnorm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  intro R hR x φ hφ hc hs
  let η := rayCutoff b R
  have hη := (rayCutoff_spec_with_derivative_bound b hR).1
  have hηdiff (t : ℝ) : DifferentiableAt ℝ η t :=
    hη.differentiable (by simp) t
  have hφdiff (t : ℝ) : DifferentiableAt ℝ φ t :=
    hφ.differentiable (by simp) t
  have hηφ : ContDiff ℝ (⊤ : ℕ∞) (fun t => η t * φ t) := hη.mul hφ
  have hcηφ : HasCompactSupport (fun t => η t * φ t) := hc.mul_left
  have hsηφ : tsupport (fun t => η t * φ t) ⊆ Ioi b :=
    (tsupport_mul_subset_right (f := η) (g := φ)).trans hs
  have hsource := hweak x (fun t => η t * φ t) hηφ hcηφ hsηφ
  have hsource' :
      (∫ t, (j (v t)) x * deriv (fun t => η t * φ t) t
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -(∫ t, (d t) x * (η t * φ t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
    rw [hsource, cutoff_pairing_test p b d L hrep
      (fun t => η t * φ t) x hηφ hcηφ]
  have hderiv (t : ℝ) :
      deriv (fun s => η s * φ s) t = deriv η t * φ t + η t * deriv φ t :=
    deriv_mul (hηdiff t) (hφdiff t)
  let ev : StrongDual ℝ X →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
  let jx : X →L[ℝ] ℝ := ev.comp j
  have hvx : MemLp (fun t => jx (v t)) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
    jx.comp_memLp' hv
  have hdx : MemLp (fun t => ev (d t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
    ev.comp_memLp d
  let ηφ' := fun t => η t * deriv φ t
  let η'φ := fun t => deriv η t * φ t
  have hηφ'cont : Continuous ηφ' := hη.continuous.mul (hφ.continuous_deriv (by simp))
  have hηφ'c : HasCompactSupport ηφ' := (hc.deriv).mul_left
  have hη'φcont : Continuous η'φ := hη.continuous_deriv (by simp) |>.mul hφ.continuous
  have hη'φc : HasCompactSupport η'φ := hc.mul_left
  have hηφcont : Continuous (fun t => η t * φ t) := hη.continuous.mul hφ.continuous
  have hηφc' : HasCompactSupport (fun t => η t * φ t) := hc.mul_left
  have _ : ENNReal.HolderTriple p.q p.dual.q 1 := p.holder_conjugate
  have hA : Integrable (fun t => jx (v t) * ηφ' t) (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
    MeasureTheory.MemLp.integrable_mul (p := p.q) (q := p.dual.q) hvx
      (hηφ'cont.memLp_of_hasCompactSupport hηφ'c)
  have hB : Integrable (fun t => jx (v t) * η'φ t) (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
    MeasureTheory.MemLp.integrable_mul (p := p.q) (q := p.dual.q) hvx
      (hη'φcont.memLp_of_hasCompactSupport hη'φc)
  have hC : Integrable (fun t => ev (d t) * (η t * φ t)) (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
    MeasureTheory.MemLp.integrable_mul (p := p.dual.q) (q := p.q) hdx
      (hηφcont.memLp_of_hasCompactSupport hηφc')
  have hrewrite :
      (∫ t, jx (v t) * deriv (fun s => η s * φ s) t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        ∫ t, (jx (v t) * ηφ' t + jx (v t) * η'φ t)
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
    apply integral_congr_ae
    filter_upwards with t
    rw [hderiv]
    dsimp [ηφ', η'φ]
    ring
  have hsource'' :
      (∫ t, jx (v t) * deriv (fun s => η s * φ s) t
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -(∫ t, ev (d t) * (η t * φ t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
    calc
      _ = ∫ t, (j (v t)) x * deriv (fun s => η s * φ s) t
            ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
        apply integral_congr_ae
        filter_upwards with t
        rfl
      _ = _ := by simpa [ev] using hsource'
  rw [hrewrite, integral_add hA hB] at hsource''
  have hmain :
      (∫ t, jx (v t) * ηφ' t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -(∫ t, ev (d t) * (η t * φ t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) -
          (∫ t, jx (v t) * η'φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
    have hh := hsource''
    simp only [ev, jx, ηφ', η'φ] at hh ⊢
    linarith
  calc
    (∫ t, (j (η t • v t)) x * deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        ∫ t, jx (v t) * ηφ' t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
      apply integral_congr_ae
      filter_upwards with t
      rw [map_smul, smul_apply, smul_eq_mul]
      dsimp [jx, ηφ', ev]
      ring
    _ = -(∫ t, ev (d t) * (η t * φ t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) -
          (∫ t, jx (v t) * η'φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := hmain
    _ = -(∫ t, (η t * ev (d t) + deriv η t * jx (v t)) * φ t
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
      calc
        _ = -((∫ t, ev (d t) * (η t * φ t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) +
              (∫ t, jx (v t) * (deriv η t * φ t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b)) := by ring
        _ = -(∫ t, ev (d t) * (η t * φ t) + jx (v t) * (deriv η t * φ t)
              ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by rw [← integral_add hC hB]
        _ = -(∫ t, (η t * ev (d t) + deriv η t * jx (v t)) * φ t
              ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
          apply congrArg Neg.neg
          apply integral_congr_ae
          filter_upwards with t
          ring
    _ = -(∫ t, (η t • d t + deriv η t • j (v t)) x * φ t
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards with t
      dsimp [ev, jx]
      simp only [add_apply, smul_apply, smul_eq_mul]
  · intro R hR
    have hηv := continuation_cutoff_value_memLp p b R hR v hv
    have hηd := continuation_cutoff_dual_value_memLp
      p b R hR d (Lp.memLp d)
    have hη'j := continuation_cutoff_derivative_error_memLp
      p hp2 j v b R hR hv
    exact ⟨hηv, hηd, hη'j⟩
  · refine ⟨cutoffTransitionDerivBound,
      cutoffTransitionDerivBound_spec.1, ?_⟩
    intro R hR
    exact eLpNorm_deriv_rayCutoff_smul_le_on_ray
      p hp2 j v b R
      cutoffTransitionDerivBound hR
      cutoffTransitionDerivBound_spec.1
      (rayCutoff_spec_with_derivative_bound b hR).2.2.2.2 hv
  · exact tendsto_eLpNorm_deriv_rayCutoff_smul_on_ray
      p hp2 j v b hv
  · exact tendsto_eLpNorm_rayCutoff_smul_sub p b v hv
  · exact cutoff_combined_dual_tendsto p hp2 j v d b hv (Lp.memLp d)
  · refine ⟨rayCutoffValueToLp p b v hv, ?_, ?_, ?_⟩
    · intro R hR
      exact cutoff_value_lp_coe p b v hv hR
    · exact cutoff_value_lp_tendsto p b v hv
    · refine ⟨cutoff_value_energy_tendsto p b v hv, ?_⟩
      refine ⟨rayCutoffDerivativeToLp p hp2 j b v hv d, ?_, ?_, ?_⟩
      · intro R hR
        exact cutoff_derivative_lp_coe p hp2 j b v hv d hR
      · exact cutoff_derivative_lp_tendsto p hp2 j b v hv d
      · intro R hR x φ hφ hc
        have hpair := cutoff_pairing_test p b
          (rayCutoffDerivativeToLp p hp2 j b v hv d R)
          (PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b)
            (rayCutoffDerivativeToLp p hp2 j b v hv d R)) rfl φ x hφ hc
        calc
          _ = ∫ t, (rayCutoffDerivativeToLp p hp2 j b v hv d R t) x * φ t
                ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := hpair
          _ = _ := by
            apply integral_congr_ae
            filter_upwards [cutoff_derivative_lp_coe p hp2 j b v hv d hR] with t ht
            rw [ht]


end PParabolic.FunctionSpaces.Internal.Evolution

end
