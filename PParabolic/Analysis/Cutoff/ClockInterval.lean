/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PParabolic.Regularity.Moser.Cutoff.Transition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth time cutoffs with uniform costs on every positive clock interval. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section
namespace PParabolic.Analysis.Internal

/--
The smooth product cutoff on a positive clock interval.
-/
def clockIntervalCutoff (S t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t / S) - 1) * Real.smoothTransition (4 - t / S)

private theorem cutoff_zero_left {S t : ℝ} (hS : 0 < S) (ht : t ≤ S / 2) :
    clockIntervalCutoff S t = 0 := by
  have hdiv : t / S ≤ 1 / 2 := (div_le_iff₀ hS).2 (by linarith)
  have harg : 2 * (t / S) - 1 ≤ 0 := by linarith
  simp [clockIntervalCutoff, Real.smoothTransition.zero_of_nonpos harg]

private theorem cutoff_zero_right {S t : ℝ} (hS : 0 < S) (ht : 4 * S ≤ t) :
    clockIntervalCutoff S t = 0 := by
  have hdiv : 4 ≤ t / S := (le_div_iff₀ hS).2 (by nlinarith)
  have harg : 4 - t / S ≤ 0 := by linarith
  simp [clockIntervalCutoff, Real.smoothTransition.zero_of_nonpos harg]

private theorem cutoff_support {S : ℝ} (hS : 0 < S) :
    tsupport (clockIntervalCutoff S) ⊆ Icc (S / 2) (4 * S) := by
  apply (isClosed_Icc.closure_subset_iff).2
  intro t ht
  change clockIntervalCutoff S t ≠ 0 at ht
  constructor
  · by_contra hleft
    have hle : t ≤ S / 2 := le_of_lt (lt_of_not_ge hleft)
    exact ht (cutoff_zero_left hS hle)
  · by_contra hright
    have hge : 4 * S ≤ t := le_of_lt (lt_of_not_ge hright)
    exact ht (cutoff_zero_right hS hge)

private theorem cutoff_plateau {S t : ℝ} (hS : 0 < S)
    (ht : t ∈ Icc S (3 * S)) : clockIntervalCutoff S t = 1 := by
  have hleft : 1 ≤ t / S := (le_div_iff₀ hS).2 (by nlinarith [ht.1])
  have hright : t / S ≤ 3 := (div_le_iff₀ hS).2 (by nlinarith [ht.2])
  have hleft' : 1 ≤ 2 * (t / S) - 1 := by linarith
  have hright' : 1 ≤ 4 - t / S := by linarith
  simp [clockIntervalCutoff,
    Real.smoothTransition.one_of_one_le hleft',
    Real.smoothTransition.one_of_one_le hright']

private theorem cutoff_range (S t : ℝ) :
    clockIntervalCutoff S t ∈ Icc 0 1 := by
  have hleft : Real.smoothTransition (2 * (t / S) - 1) ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hright : Real.smoothTransition (4 - t / S) ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  change 0 ≤ _ ∧ _ ≤ 1
  constructor
  · exact mul_nonneg hleft.1 hright.1
  · calc
      Real.smoothTransition (2 * (t / S) - 1) *
          Real.smoothTransition (4 - t / S) ≤
        1 * Real.smoothTransition (4 - t / S) :=
          mul_le_mul_of_nonneg_right hleft.2 hright.1
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hright.2 (by norm_num)
      _ = 1 := by norm_num

private theorem cutoff_smooth (S : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (clockIntervalCutoff S) := by
  unfold clockIntervalCutoff
  fun_prop

private theorem cutoff_deriv_zero_left {S t : ℝ} (hS : 0 < S) (ht : t < S / 2) :
    deriv (clockIntervalCutoff S) t = 0 := by
  have harg : 2 * (t / S) - 1 < 0 := by
    have hdiv : t / S < 1 / 2 := (div_lt_iff₀ hS).2 (by linarith)
    linarith
  have harg_cont : ContinuousAt (fun u : ℝ => 2 * (u / S) - 1) t := by fun_prop
  have he : clockIntervalCutoff S =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
    filter_upwards [harg_cont.preimage_mem_nhds (Iio_mem_nhds harg)] with u hu
    change 2 * (u / S) - 1 < 0 at hu
    have hdiv : u / S < 1 / 2 := by linarith
    have hleft : u < S / 2 := by nlinarith [((div_lt_iff₀ hS).1 hdiv)]
    exact cutoff_zero_left hS hleft.le
  simpa only [deriv_const] using he.deriv_eq

private theorem cutoff_deriv_zero_right {S t : ℝ} (hS : 0 < S) (ht : 4 * S < t) :
    deriv (clockIntervalCutoff S) t = 0 := by
  have harg : 4 - t / S < 0 := by
    have hdiv : 4 < t / S := (lt_div_iff₀ hS).2 (by nlinarith)
    linarith
  have harg_cont : ContinuousAt (fun u : ℝ => 4 - u / S) t := by fun_prop
  have he : clockIntervalCutoff S =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
    filter_upwards [harg_cont.preimage_mem_nhds (Iio_mem_nhds harg)] with u hu
    change 4 - u / S < 0 at hu
    have hdiv : 4 < u / S := by linarith
    exact cutoff_zero_right hS (le_of_lt ((lt_div_iff₀ hS).1 hdiv))
  simpa only [deriv_const] using he.deriv_eq

private theorem cutoff_deriv_bound {S : ℝ} (hS : 0 < S)
    (M : ℝ) (hM : 0 ≤ M) (hMbound : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (t : ℝ) : |deriv (clockIntervalCutoff S) t| ≤ 3 * M / S := by
  let a : ℝ → ℝ := fun u => 2 * (u / S) - 1
  let b : ℝ → ℝ := fun u => 4 - u / S
  have ha : HasDerivAt a (2 / S) t := by
    dsimp [a]
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id t).div_const S).const_mul 2).sub_const 1
  have hb : HasDerivAt b (-S⁻¹) t := by
    dsimp [b]
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id t).div_const S).const_sub 4
  have hσcont : ContDiff ℝ 1 Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le (by norm_num)
  have hσ : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := by
    intro x
    exact (hσcont.differentiable (by norm_num) x).hasDerivAt
  have hleft := (hσ (a t)).comp t ha
  have hright := (hσ (b t)).comp t hb
  have hderiv : HasDerivAt (clockIntervalCutoff S)
      (deriv Real.smoothTransition (a t) * (2 / S) *
          Real.smoothTransition (b t) +
        Real.smoothTransition (a t) * (deriv Real.smoothTransition (b t) * (-S⁻¹))) t := by
    change HasDerivAt
      (fun u => Real.smoothTransition (a u) * Real.smoothTransition (b u)) _ t
    exact hleft.mul hright
  have hformula := hderiv.deriv
  have hleftRange := cutoff_range S t
  have hleft' : |Real.smoothTransition (a t)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hright' : |Real.smoothTransition (b t)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hderivL : |deriv Real.smoothTransition (a t)| ≤ M := hMbound _
  have hderivR : |deriv Real.smoothTransition (b t)| ≤ M := hMbound _
  have hcoeff : |2 / S| = 2 / S := abs_of_nonneg (by positivity)
  have hcoeff' : |-S⁻¹| = S⁻¹ := by rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr hS.le)]
  have hboundL : |deriv Real.smoothTransition (a t) * (2 / S) *
        Real.smoothTransition (b t)| ≤ M * (2 / S) := by
    rw [abs_mul, abs_mul, hcoeff]
    calc
      |deriv Real.smoothTransition (a t)| * (2 / S) *
          |Real.smoothTransition (b t)| ≤ M * (2 / S) * 1 := by
            gcongr
      _ = M * (2 / S) := by ring_nf
  have hboundR : |Real.smoothTransition (a t) *
        (deriv Real.smoothTransition (b t) * (-S⁻¹))| ≤ M * S⁻¹ := by
    rw [abs_mul, abs_mul, hcoeff']
    calc
      |Real.smoothTransition (a t)| * (|deriv Real.smoothTransition (b t)| * S⁻¹) ≤
          1 * (M * S⁻¹) := by gcongr
      _ = M * S⁻¹ := by ring_nf
  have hsum : M * (2 / S) + M * S⁻¹ = 3 * M / S := by field_simp; ring_nf
  calc
    |deriv (clockIntervalCutoff S) t| =
        |deriv Real.smoothTransition (a t) * (2 / S) *
          Real.smoothTransition (b t) +
          Real.smoothTransition (a t) *
            (deriv Real.smoothTransition (b t) * (-S⁻¹))| := by rw [hformula]
    _ ≤ |deriv Real.smoothTransition (a t) * (2 / S) *
          Real.smoothTransition (b t)| +
          |Real.smoothTransition (a t) *
            (deriv Real.smoothTransition (b t) * (-S⁻¹))| := abs_add_le _ _
    _ ≤ M * (2 / S) + M * S⁻¹ := add_le_add hboundL hboundR
    _ = 3 * M / S := hsum

/--
For each (p>2), one constant controls all scales (S>0), including the
positive-ray (L^{p'}) norm of the time derivative.
-/
theorem exists_clock_interval_cutoff_bounds (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S →
      ContDiff ℝ (⊤ : ℕ∞) (clockIntervalCutoff S) ∧
      (∀ t, clockIntervalCutoff S t ∈ Icc 0 1) ∧
      tsupport (clockIntervalCutoff S) ⊆ Icc (S / 2) (4 * S) ∧
      HasCompactSupport (clockIntervalCutoff S) ∧
      (∀ t ∈ Icc S (3 * S), clockIntervalCutoff S t = 1) ∧
      (∫ t in Ioi (0 : ℝ), |clockIntervalCutoff S t| ^ p ∂volume) ≤ C * S ∧
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal (p / (p - 1)))
          (volume.restrict (Ioi (0 : ℝ))) ≤
        ENNReal.ofReal (C * S ^ (1 / (p / (p - 1)) - 1)) := by
  obtain ⟨M, hM, hMbound⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let q : ℝ := p / (p - 1)
  have hq : 0 < q := by
    dsimp [q]
    apply div_pos
    · linarith
    · linarith
  have hqenn : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq
  let C : ℝ := max 4 (3 * M * (7 / 2) ^ (1 / q))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hS
  have hηsmooth := cutoff_smooth S
  have hηrange : ∀ t, clockIntervalCutoff S t ∈ Icc 0 1 :=
    fun t => cutoff_range S t
  have hηsupport := cutoff_support hS
  have hηfunctionSupport : Function.support (clockIntervalCutoff S) ⊆
      Icc (S / 2) (4 * S) := fun t ht => hηsupport (subset_tsupport _ ht)
  have hηcompact : HasCompactSupport (clockIntervalCutoff S) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hηfunctionSupport
  have hηplateau : ∀ t ∈ Icc S (3 * S), clockIntervalCutoff S t = 1 :=
    fun t ht => cutoff_plateau hS ht
  have hηzero (t : ℝ) (ht : t ∉ Icc (S / 2) (4 * S)) :
      clockIntervalCutoff S t = 0 := by
    rcases not_and_or.mp ht with hleft | hright
    · exact cutoff_zero_left hS (le_of_lt (lt_of_not_ge hleft))
    · exact cutoff_zero_right hS (le_of_lt (lt_of_not_ge hright))
  let f : ℝ → ℝ := fun t => |clockIntervalCutoff S t| ^ p
  have hfcont : Continuous f := by
    dsimp [f]
    exact (_root_.continuous_abs.comp hηsmooth.continuous).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ p))
  have hfsupport : Function.support f ⊆ Icc (S / 2) (4 * S) := by
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    exact ht (by simp [f, hηzero t hnot, Real.zero_rpow (by linarith : p ≠ 0)])
  have hfcompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfsupport
  have hfint : Integrable f volume := hfcont.integrable_of_hasCompactSupport hfcompact
  have hIccIoi : Icc (S / 2) (4 * S) ⊆ Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < S / 2) ht.1
  have hfzero (t : ℝ) (ht : t ∈ Ioi (0 : ℝ) \ Icc (S / 2) (4 * S)) : f t = 0 := by
    simp [f, hηzero t ht.2, Real.zero_rpow (by linarith : p ≠ 0)]
  have hIntEq : (∫ t in Ioi (0 : ℝ), f t ∂volume) =
      ∫ t in Icc (S / 2) (4 * S), f t ∂volume :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hIccIoi hfzero
  have hfbnd : ∀ t ∈ Icc (S / 2) (4 * S), f t ≤ 1 := by
    intro t ht
    change |clockIntervalCutoff S t| ^ p ≤ 1
    rw [abs_of_nonneg (hηrange t).1]
    exact Real.rpow_le_one (hηrange t).1 (hηrange t).2 (by linarith)
  have hfIccInt : IntegrableOn f (Icc (S / 2) (4 * S)) volume :=
    hfint.integrableOn
  have hconstInt : IntegrableOn (fun _ : ℝ => (1 : ℝ))
      (Icc (S / 2) (4 * S)) volume := integrableOn_const isCompact_Icc.measure_ne_top
  have hIntegralBound :
      (∫ t in Ioi (0 : ℝ), f t ∂volume) ≤ 4 * S := by
    rw [hIntEq]
    calc
      (∫ t in Icc (S / 2) (4 * S), f t ∂volume) ≤
          ∫ t in Icc (S / 2) (4 * S), (1 : ℝ) ∂volume :=
        setIntegral_mono_on hfIccInt hconstInt measurableSet_Icc hfbnd
      _ = (volume (Icc (S / 2) (4 * S))).toReal := by
        simp [Measure.real, Real.volume_Icc, show S / 2 ≤ 4 * S by nlinarith]
      _ = 4 * S - S / 2 := by
        simp [Real.volume_Icc, show S / 2 ≤ 4 * S by nlinarith]
      _ ≤ 4 * S := by linarith

  have hderivcont : Continuous (deriv (clockIntervalCutoff S)) :=
    hηsmooth.continuous_deriv (by simp)
  have hderivzero (t : ℝ) (ht : t ∉ Icc (S / 2) (4 * S)) :
      deriv (clockIntervalCutoff S) t = 0 := by
    rcases not_and_or.mp ht with hleft | hright
    · exact cutoff_deriv_zero_left hS (lt_of_not_ge hleft)
    · exact cutoff_deriv_zero_right hS (lt_of_not_ge hright)
  let T : Set ℝ := Icc (S / 2) (4 * S)
  let μ : Measure ℝ := volume.restrict T
  have hTpositive : T ⊆ Ioi (0 : ℝ) := hIccIoi
  have hderivBound (t : ℝ) :
      |deriv (clockIntervalCutoff S) t| ≤ 3 * M / S := by
    exact cutoff_deriv_bound hS M hM hMbound t
  have hderivEss : eLpNormEssSup (deriv (clockIntervalCutoff S)) μ ≤
      ENNReal.ofReal (3 * M / S) :=
    eLpNormEssSup_le_of_ae_bound (ae_of_all _ hderivBound)
  have hderivSM : AEStronglyMeasurable (deriv (clockIntervalCutoff S)) μ :=
    hderivcont.aestronglyMeasurable
  have hderivInterval :
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q) μ ≤
        eLpNormEssSup (deriv (clockIntervalCutoff S)) μ *
          μ Set.univ ^ (1 / q) := by
    simpa [μ, ENNReal.toReal_ofReal hq.le, eLpNorm_exponent_top hderivSM] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := ENNReal.ofReal q) (q := ⊤) le_top hderivSM)
  have hderivInterval' :
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal ((3 * M / S) * ((7 / 2) * S) ^ (1 / q)) := by
    calc
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q) μ ≤
          eLpNormEssSup (deriv (clockIntervalCutoff S)) μ *
            μ Set.univ ^ (1 / q) := hderivInterval
      _ ≤ ENNReal.ofReal (3 * M / S) *
            ENNReal.ofReal ((7 / 2) * S) ^ (1 / q) := by
        have hμ : μ Set.univ = ENNReal.ofReal ((7 / 2) * S) := by
          simp [μ, T, Real.volume_Icc]
          ring_nf
        rw [hμ]
        have hpow : 0 ≤ (7 / 2) * S := by positivity
        rw [ENNReal.ofReal_rpow_of_nonneg hpow (by positivity)]
        exact mul_le_mul_of_nonneg_right hderivEss (by positivity)
      _ = ENNReal.ofReal ((3 * M / S) * ((7 / 2) * S) ^ (1 / q)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
  have hscale : (3 * M / S) * ((7 / 2) * S) ^ (1 / q) =
      (3 * M * (7 / 2) ^ (1 / q)) * S ^ (1 / q - 1) := by
    have hmul := Real.mul_rpow (z := 1 / q)
      (by positivity : 0 ≤ (7 / 2 : ℝ)) hS.le
    rw [show ((7 / 2 : ℝ) * S) ^ (1 / q) =
      (7 / 2 : ℝ) ^ (1 / q) * S ^ (1 / q) by exact hmul]
    rw [Real.rpow_sub hS (1 / q) 1]
    field_simp
    rw [Real.rpow_one]
  have hderivRayEq :
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q)
        (volume.restrict (Ioi (0 : ℝ))) =
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q) μ := by
    let g : ℝ → ℝ := fun t => T.indicator (deriv (clockIntervalCutoff S)) t
    have hfg : (deriv (clockIntervalCutoff S)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases hT : t ∈ T
      · simp [g, hT]
      · rw [hderivzero t hT]
        simp [g, hT]
    calc
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q)
          (volume.restrict (Ioi (0 : ℝ))) =
        eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioi (0 : ℝ))) :=
          eLpNorm_congr_ae hfg
      _ = eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q)
          ((volume.restrict (Ioi (0 : ℝ))).restrict T) := by
            dsimp [g]
            exact eLpNorm_indicator_eq_eLpNorm_restrict (s := T) (by simp [T])
      _ = eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q) μ := by
        rw [Measure.restrict_restrict_of_subset hTpositive]
  have hscaleNonneg : 0 ≤ S ^ (1 / q - 1) := Real.rpow_nonneg hS.le _
  have hCscale : 3 * M * (7 / 2) ^ (1 / q) ≤ C := by
    dsimp [C]
    exact le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hηsmooth
  · exact hηrange
  · exact hηsupport
  · exact hηcompact
  · exact hηplateau
  · calc
      (∫ t in Ioi (0 : ℝ), |clockIntervalCutoff S t| ^ p ∂volume) ≤ 4 * S := by
        simpa [f] using hIntegralBound
      _ ≤ C * S := mul_le_mul_of_nonneg_right (by
        dsimp [C]
        exact le_max_left _ _) hS.le
  · rw [hderivRayEq]
    calc
      eLpNorm (deriv (clockIntervalCutoff S)) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal ((3 * M * (7 / 2) ^ (1 / q)) * S ^ (1 / q - 1)) := by
            rw [← hscale]
            exact hderivInterval'
      _ ≤ ENNReal.ofReal (C * S ^ (1 / q - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hCscale hscaleNonneg
      _ = ENNReal.ofReal (C * S ^ (1 / (p / (p - 1)) - 1)) := by
        congr 1

end PParabolic.Analysis.Internal

end
