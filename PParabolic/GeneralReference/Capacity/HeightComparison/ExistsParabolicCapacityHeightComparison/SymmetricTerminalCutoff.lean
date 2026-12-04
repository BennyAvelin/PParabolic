/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Analysis.TestFunctions.TimeCutoff
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PParabolic.FunctionSpaces.TimeDependent.SymmetricConvolution
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricAdmissibility
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricCancellation
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Proof-specific terminal cutoff estimates for the symmetric test admissibility argument. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Function Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- Smooth time cutoff that turns on after `b` and vanishes after the terminal slab. -/
def symmetricTerminalTheta (b : ℝ) (m : ℕ) : ℝ → ℝ :=
  fun t => Real.smoothTransition ((t - b) / (1 / ((m : ℝ) + 2)) - 1) *
    Real.smoothTransition (b + (m : ℝ) + 1 - t)

theorem symmetric_terminal_theta_mul (b : ℝ) (m : ℕ) :
    symmetricTerminalTheta b m = fun t =>
      Real.smoothTransition ((t - b) * ((m : ℝ) + 2) - 1) *
        Real.smoothTransition (b + (m : ℝ) + 1 - t) := by
  funext t
  dsimp [symmetricTerminalTheta]
  congr 1
  field_simp

/-- Spatial set crossed with the time interval used to localize the terminal cutoff. -/
def symmetricTerminalSlab {n : ℕ} (D : Set (Space n))
    (b : ℝ) (m : ℕ) : Set (Space n × ℝ) :=
  D ×ˢ Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2)

/-- Convolution of `E` in time with the kernel `k`. -/
def symmetricTerminalInner {n : ℕ} (E : Space n × ℝ → ℝ)
    (k : ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  ∫ u : ℝ, E (z.1, u) * k (z.2 - u)

/-- Second time convolution of `E` with the kernel `k`. -/
def symmetricTerminalDouble {n : ℕ} (E : Space n × ℝ → ℝ)
    (k : ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  ∫ v : ℝ, symmetricTerminalInner E k (z.1, v) * k (z.2 - v)

/-- Time convolution of the first convolution of `E` with the derivative of `k`. -/
def symmetricTerminalDerivativeDouble {n : ℕ} (E : Space n × ℝ → ℝ)
    (k : ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  ∫ v : ℝ, symmetricTerminalInner E k (z.1, v) * deriv k (z.2 - v)

theorem symmetric_terminal_half_gamma_lt_two_div (m : ℕ) :
    (1 / ((m : ℝ) + 2)) / 2 < 2 / ((m : ℝ) + 2) := by
  have hq : (m : ℝ) + 2 ≠ 0 := by positivity
  have hγ : 0 < 1 / ((m : ℝ) + 2) := by positivity
  have hid : 2 / ((m : ℝ) + 2) = 2 * (1 / ((m : ℝ) + 2)) := by
    field_simp
  have hid' : (1 / ((m : ℝ) + 2)) / 2 =
      (1 / 2) * (1 / ((m : ℝ) + 2)) := by ring
  rw [hid, hid']
  nlinarith

theorem symmetric_terminal_collar_l1_bound {n : ℕ}
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b ε : ℝ) (hε : 0 < ε) (p : Exponent) (hp : 2 < p.val)
    (E : Space n × ℝ → ℝ)
    (hEmem : MemLp E p.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (m : ℕ) :
    ∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1), |E z| ≤
      (((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
        (1 - 1 / p.val)) *
        (∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1),
          |E z| ^ p.val) ^ (1 / p.val) := by
  classical
  let B : Set (Space n × ℝ) :=
    D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)
  let X : Measure (Space n × ℝ) := (volume.restrict D).prod volume
  let μB : Measure (Space n × ℝ) := volume.restrict B
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (Icc (b + (m : ℝ) - 2 * ε)
      (b + (m : ℝ) + 1))) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hBprod : volume.restrict B =
      (volume.restrict D).prod
        (volume.restrict (Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1))) := by
    change volume.restrict
      (D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let _ : IsFiniteMeasure μB := by
    rw [show μB = volume.restrict B by rfl, hBprod]
    infer_instance
  have hBmeas : MeasurableSet B := by
    exact hD.measurableSet.prod measurableSet_Icc
  have hBrestrict : X.restrict B = volume.restrict B := by
    dsimp [X, B]
    rw [← Measure.prod_restrict]
    rw [Measure.restrict_restrict hD.measurableSet, Set.inter_self]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hEmB : MemLp E p.q μB := by
    have hle : μB ≤ X := by
      change volume.restrict B ≤ X
      rw [← hBrestrict]
      exact Measure.restrict_le_self
    exact hEmem.mono_measure hle
  have hconst : MemLp (fun _ : Space n × ℝ => (1 : ℝ)) p.dual.q μB :=
    memLp_const _
  have hholder := integral_mul_norm_le_Lp_mul_Lq p.real_holder_conjugate
    hEmB hconst
  have hleft : (∫ z, ‖E z‖ * ‖(1 : ℝ)‖ ∂μB) = ∫ z, |E z| ∂μB := by
    congr 1
    funext z
    simp
  rw [hleft] at hholder
  have hconstInt : (∫ z, ‖(1 : ℝ)‖ ^ p.conjugate ∂μB) = μB.real Set.univ := by
    simp [integral_const]
  have hnorm : (∫ z, ‖E z‖ ^ p.val ∂μB) = ∫ z, |E z| ^ p.val ∂μB := by
    simp only [Real.norm_eq_abs]
  rw [hconstInt, hnorm] at hholder
  have hexp : 1 / p.conjugate = 1 - 1 / p.val := by
    have hqpos : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
    have hp0 : p.val ≠ 0 := ne_of_gt (by linarith)
    have hq0 : p.conjugate ≠ 0 := ne_of_gt hqpos
    have hrel := p.real_holder_conjugate.sub_one_mul_conj
    field_simp
    nlinarith [hrel]
  have hmass : μB.real Set.univ =
      (volume.restrict D).real Set.univ * (1 + 2 * ε) := by
    change (volume.restrict B Set.univ).toReal = _
    rw [hBprod,
      show (Set.univ : Set (Space n × ℝ)) =
        (Set.univ : Set (Space n)) ×ˢ (Set.univ : Set ℝ) by ext z; simp,
      Measure.prod_prod]
    simp only [Measure.restrict_apply_univ]
    rw [ENNReal.toReal_mul, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith :
        0 ≤ (b + (m : ℝ) + 1) - (b + (m : ℝ) - 2 * ε))]
    simp only [Measure.real_def, Measure.restrict_apply_univ]
    congr 1
    ring
  have hholder' :
      (∫ z, |E z| ∂μB) ≤
        (μB.real Set.univ) ^ (1 / p.conjugate) *
          (∫ z, |E z| ^ p.val ∂μB) ^ (1 / p.val) := by
    simpa only [mul_comm] using hholder
  have hmeasure : (μB.real Set.univ) ^ (1 / p.conjugate) =
      ((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
        (1 - 1 / p.val) := by rw [hmass, hexp]
  have hpow : (∫ z, |E z| ^ p.val ∂μB) =
      ∫ z in B, |E z| ^ p.val := by
    rfl
  have hL1 : (∫ z, |E z| ∂μB) ≤
      ((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
        (1 - 1 / p.val) *
        (∫ z in B, |E z| ^ p.val) ^ (1 / p.val) := by
    rw [hmeasure, hpow] at hholder'
    exact hholder'
  simpa [B, μB] using hL1

theorem symmetric_terminal_theta_contDiff (b : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (symmetricTerminalTheta b m) := by
  apply (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem symmetric_terminal_theta_support (b : ℝ) (m : ℕ) :
    support (symmetricTerminalTheta b m) ⊆
      Icc (b + 1 / ((m : ℝ) + 2)) (b + (m : ℝ) + 1) := by
  let γ : ℝ := 1 / ((m : ℝ) + 2)
  let R : ℝ := b + (m : ℝ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  intro t ht
  constructor
  · by_contra hnot
    have harg : (t - b) / γ - 1 ≤ 0 := by
      have hnum : t - b ≤ γ := by dsimp [γ]; linarith
      have hdiv : (t - b) / γ ≤ 1 :=
        (div_le_iff₀ hγ).2 (by simpa only [one_mul] using hnum)
      linarith
    have hzero : Real.smoothTransition ((t - b) / γ - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos harg
    have : symmetricTerminalTheta b m t = 0 := by
      change Real.smoothTransition ((t - b) / (1 / ((m : ℝ) + 2)) - 1) *
        Real.smoothTransition (b + (m : ℝ) + 1 - t) = 0
      have hγ' : 1 / ((m : ℝ) + 2) = γ := rfl
      rw [hγ', hzero]
      ring
    exact ht this
  · by_contra hnot
    have harg : R + 1 - t ≤ 0 := by dsimp [R]; linarith
    have hzero : Real.smoothTransition (R + 1 - t) = 0 :=
      Real.smoothTransition.zero_of_nonpos harg
    have : symmetricTerminalTheta b m t = 0 := by
      change Real.smoothTransition ((t - b) / (1 / ((m : ℝ) + 2)) - 1) *
        Real.smoothTransition (R + 1 - t) = 0
      rw [hzero]
      ring
    exact ht this

theorem symmetric_terminal_theta_compact (b : ℝ) (m : ℕ) :
    HasCompactSupport (symmetricTerminalTheta b m) := by
  apply (isCompact_Icc (a := b + 1 / ((m : ℝ) + 2))
    (b := b + (m : ℝ) + 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal (symmetric_terminal_theta_support b m) isClosed_Icc

theorem symmetric_terminal_theta_tsupport (b : ℝ) (m : ℕ) :
    tsupport (symmetricTerminalTheta b m) ⊆
      Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2) := by
  let γ : ℝ := 1 / ((m : ℝ) + 2)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hs : tsupport (symmetricTerminalTheta b m) ⊆
      Icc (b + γ) (b + (m : ℝ) + 1) := by
    apply closure_minimal (symmetric_terminal_theta_support b m)
      isClosed_Icc
  intro t ht
  have ht' := hs ht
  rcases ht' with ⟨htlo, hthi⟩
  constructor <;> dsimp [γ] at hγ htlo ⊢ <;> linarith

theorem symmetric_terminal_theta_range (b : ℝ) (m : ℕ) (t : ℝ) :
    0 ≤ symmetricTerminalTheta b m t ∧
      symmetricTerminalTheta b m t ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)
  · calc
      symmetricTerminalTheta b m t ≤ 1 * 1 := by
        dsimp [symmetricTerminalTheta]
        calc
          _ ≤ 1 * Real.smoothTransition (b + (m : ℝ) + 1 - t) :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
              (Real.smoothTransition.nonneg _)
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left
            (Real.smoothTransition.le_one _) (by norm_num)
      _ = 1 := by norm_num

theorem symmetric_terminal_theta_one (b : ℝ) (m : ℕ) {t : ℝ}
    (hl : b + 2 / ((m : ℝ) + 2) ≤ t)
    (hu : t ≤ b + (m : ℝ)) : symmetricTerminalTheta b m t = 1 := by
  have hγ : 0 < 1 / ((m : ℝ) + 2) := by positivity
  have hleft : 1 ≤ (t - b) / (1 / ((m : ℝ) + 2)) - 1 := by
    have hratio : 2 ≤ (t - b) / (1 / ((m : ℝ) + 2)) := by
      apply (le_div_iff₀ hγ).2
      have hnum : 2 / ((m : ℝ) + 2) ≤ t - b := by linarith
      rw [show 2 * (1 / ((m : ℝ) + 2)) = 2 / ((m : ℝ) + 2) by ring]
      exact hnum
    linarith
  have hright : 1 ≤ b + (m : ℝ) + 1 - t := by linarith
  change Real.smoothTransition ((t - b) / (1 / ((m : ℝ) + 2)) - 1) *
    Real.smoothTransition (b + (m : ℝ) + 1 - t) = 1
  rw [Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.one_of_one_le hright]
  ring

theorem symmetric_terminal_theta_deriv_eq_zero (b : ℝ) (m : ℕ)
    {t : ℝ} (hl : b + 2 / ((m : ℝ) + 2) < t)
    (hu : t < b + (m : ℝ)) :
    deriv (symmetricTerminalTheta b m) t = 0 := by
  have he : symmetricTerminalTheta b m =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hl hu] with s hs
    exact symmetric_terminal_theta_one b m hs.1.le hs.2.le
  exact he.deriv_eq.trans (deriv_const t 1)

theorem symmetric_terminal_theta_deriv_top_bound
    (b : ℝ) (m : ℕ) {t : ℝ} (hl : b + 2 / ((m : ℝ) + 2) < t) :
    |deriv (symmetricTerminalTheta b m) t| ≤
      _root_.PParabolic.Analysis.smoothTransitionDerivativeBound := by
  let R : ℝ := b + (m : ℝ)
  have he : symmetricTerminalTheta b m =ᶠ[𝓝 t]
      fun s => Real.smoothTransition (R + 1 - s) := by
    filter_upwards [Ioi_mem_nhds hl] with s hs
    have hleft : 1 ≤ (s - b) / (1 / ((m : ℝ) + 2)) - 1 := by
      have hγ : 0 < 1 / ((m : ℝ) + 2) := by positivity
      have hs' : b + 2 / ((m : ℝ) + 2) < s := by
        simpa only [mem_Ioi] using hs
      have hratio : 2 ≤ (s - b) / (1 / ((m : ℝ) + 2)) := by
        apply (le_div_iff₀ hγ).2
        have hnum : 2 / ((m : ℝ) + 2) ≤ s - b := by linarith
        rw [show 2 * (1 / ((m : ℝ) + 2)) = 2 / ((m : ℝ) + 2) by ring]
        exact hnum
      linarith
    change Real.smoothTransition ((s - b) / (1 / ((m : ℝ) + 2)) - 1) *
      Real.smoothTransition (R + 1 - s) = Real.smoothTransition (R + 1 - s)
    rw [Real.smoothTransition.one_of_one_le hleft, one_mul]
  have hlin : HasDerivAt (fun s : ℝ => R + 1 - s) (-1) t := by
    exact (hasDerivAt_id t).const_sub (R + 1)
  have hcomp : HasDerivAt (fun s : ℝ => Real.smoothTransition (R + 1 - s))
      (deriv Real.smoothTransition (R + 1 - t) * (-1)) t := by
    have hσ : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (R + 1 - t)) (R + 1 - t) :=
      (((show ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition from
        Real.smoothTransition.contDiff).differentiable (by norm_num)
        (R + 1 - t)).hasDerivAt)
    exact hσ.comp t hlin
  rw [he.deriv_eq, hcomp.deriv]
  simpa only [abs_mul, abs_neg, abs_one, mul_one] using
    _root_.PParabolic.Analysis.abs_deriv_smoothTransition_le_bound (R + 1 - t)

theorem symmetric_terminal_convolution_bounds {n : ℕ}
    (D : Set (Space n)) (M : ℝ) (_hM : 0 ≤ M)
    (E : Space n × ℝ → ℝ)
    (hEbound : ∀ x ∈ D, ∀ t, |E (x,t)| ≤ M)
    (hEsections : ∀ x ∈ D,
      AEStronglyMeasurable (fun t : ℝ => E (x,t)) volume)
    (k : ℝ → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k) (hknonneg : ∀ t, 0 ≤ k t)
    (hkmass : ∫ t, k t = 1) :
    ∀ x ∈ D, ∀ t,
      |symmetricTerminalInner E k (x,t)| ≤ M ∧
      |symmetricTerminalDouble E k (x,t)| ≤ M ∧
      |symmetricTerminalDerivativeDouble E k (x,t)| ≤
        M * ∫ s, |deriv k s| := by
  intro x hx t
  let f : ℝ → ℝ := fun s => E (x,s)
  have hfbound (s : ℝ) : |f s| ≤ M := hEbound x hx s
  have hfTop : MemLp f ∞ volume :=
    memLp_top_of_bound (hEsections x hx) M (Eventually.of_forall fun s => by
      simpa only [Real.norm_eq_abs] using hfbound s)
  have hfLoc : LocallyIntegrable f volume := hfTop.locallyIntegrable Fact.out
  have hkabs : (∫ s : ℝ, |k s|) = 1 := by
    simp_rw [abs_of_nonneg (hknonneg _)]
    exact hkmass
  let C : ℝ → ℝ := fun v => ∫ s : ℝ, f s * k (v-s)
  have hCcont : Continuous C := by
    have hC' : ContDiff ℝ (⊤ : ℕ∞) C := by
      change ContDiff ℝ (⊤ : ℕ∞) (f ⋆[lsmul ℝ ℝ, volume] k)
      exact hkc.contDiff_convolution_right (lsmul ℝ ℝ) hfLoc hk
    exact hC'.continuous
  have hCbound (v : ℝ) : |C v| ≤ M := by
    have h := _root_.PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
      f k hfLoc hk.continuous hkc M hfbound v
    simpa only [C, hkabs, mul_one] using h
  have hVbound : |∫ v : ℝ, C v * k (t-v)| ≤ M := by
    have h := _root_.PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
      C k hCcont.locallyIntegrable hk.continuous hkc M hCbound t
    simpa only [hkabs, mul_one] using h
  have hJbound : |∫ v : ℝ, C v * deriv k (t-v)| ≤
      M * ∫ s : ℝ, |deriv k s| :=
    _root_.PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
      C (deriv k) hCcont.locallyIntegrable
      (hk.continuous_deriv (by norm_num)) hkc.deriv M hCbound t
  exact ⟨by simpa [f, C, symmetricTerminalInner] using hCbound t,
    by simpa [C, f, symmetricTerminalInner,
      symmetricTerminalDouble] using hVbound,
    by simpa [C, f, symmetricTerminalInner,
      symmetricTerminalDerivativeDouble] using hJbound⟩

theorem symmetric_terminal_time_integrable {n : ℕ}
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b M : ℝ) (hM : 0 ≤ M)
    (k : ℝ → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    (hknonneg : ∀ t, 0 ≤ k t) (hkmass : ∫ t, k t = 1)
    (E : Space n × ℝ → ℝ)
    (q : ℝ≥0∞) (hEmem : MemLp E q ((volume.restrict D).prod (volume : Measure ℝ)))
    (hEbound : ∀ x ∈ D, ∀ t, |E (x,t)| ≤ M)
    (hEsections : ∀ x ∈ D,
      AEStronglyMeasurable (fun t : ℝ => E (x,t)) volume)
    (m : ℕ) :
    Integrable
      (fun z => E z * (deriv (symmetricTerminalTheta b m) z.2 *
        symmetricTerminalDouble E k z +
        symmetricTerminalTheta b m z.2 *
          symmetricTerminalDerivativeDouble E k z))
      (volume.restrict (symmetricTerminalSlab D b m)) := by
  let μD : Measure (Space n) := volume.restrict D
  let X : Measure (Space n × ℝ) := μD.prod volume
  let θm := symmetricTerminalTheta b m
  let Qm := symmetricTerminalSlab D b m
  have hEmeas : AEStronglyMeasurable E X := by simpa [X, μD] using hEmem.aestronglyMeasurable
  have hCmeas := _root_.PParabolic.FunctionSpaces.Internal.Evolution.aestronglyMeasurable_time_convolution μD E hEmeas k hk.continuous
  have hVmeas := _root_.PParabolic.FunctionSpaces.Internal.Evolution.aestronglyMeasurable_time_convolution μD
    (fun z => ∫ u : ℝ, E (z.1,u) * k (z.2-u)) hCmeas k hk.continuous
  have hJmeas := _root_.PParabolic.FunctionSpaces.Internal.Evolution.aestronglyMeasurable_time_convolution μD
    (fun z => ∫ u : ℝ, E (z.1,u) * k (z.2-u)) hCmeas (deriv k)
    (hk.continuous_deriv (by norm_num))
  have hθcont : Continuous θm :=
    (symmetric_terminal_theta_contDiff b m).continuous
  have hθderivCont : Continuous (deriv θm) :=
    (symmetric_terminal_theta_contDiff b m).continuous_deriv (by norm_num)
  obtain ⟨Cθ, hCθ⟩ := hθderivCont.norm.bddAbove_range_of_hasCompactSupport
    (symmetric_terminal_theta_compact b m).deriv.norm
  let Cθ' : ℝ := max Cθ 0
  have hCθ' : 0 ≤ Cθ' := le_max_right _ _
  have hθderivBound (t : ℝ) : |deriv θm t| ≤ Cθ' := by
    have h := hCθ ⟨t, rfl⟩
    simpa only [Real.norm_eq_abs] using h.trans (le_max_left _ _)
  have hθmeas : AEStronglyMeasurable (fun z : Space n × ℝ => θm z.2) X :=
    (hθcont.comp continuous_snd).aestronglyMeasurable
  have hθderivMeas : AEStronglyMeasurable
      (fun z : Space n × ℝ => deriv θm z.2) X :=
    (hθderivCont.comp continuous_snd).aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable
      (fun z => E z * (deriv θm z.2 * symmetricTerminalDouble E k z +
        θm z.2 * symmetricTerminalDerivativeDouble E k z)) X := by
    exact hEmeas.mul ((hθderivMeas.mul hVmeas).add (hθmeas.mul hJmeas))
  have hQopen : IsOpen Qm := hD.prod isOpen_Ioo
  have hQbounded : Bornology.IsBounded Qm :=
    hDb.prod (Metric.isBounded_Ioo _ _)
  let : IsFiniteMeasure (volume.restrict Qm) :=
    isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hGbound : ∀ z ∈ Qm,
      |E z * (deriv θm z.2 * symmetricTerminalDouble E k z +
        θm z.2 * symmetricTerminalDerivativeDouble E k z)| ≤
          M * (Cθ' * M + M * ∫ s : ℝ, |deriv k s|) := by
    intro z hz
    have hzD : z.1 ∈ D := hz.1
    have hbounds := symmetric_terminal_convolution_bounds
      D M hM E hEbound hEsections k hk hkc hknonneg hkmass z.1 hzD z.2
    have hθ := symmetric_terminal_theta_range b m z.2
    have hθabs : |θm z.2| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
    have hθderiv := hθderivBound z.2
    have hEv := hEbound z.1 hzD z.2
    have hsum :
        |deriv θm z.2 * symmetricTerminalDouble E k z +
          θm z.2 * symmetricTerminalDerivativeDouble E k z| ≤
          Cθ' * M + M * ∫ s : ℝ, |deriv k s| := by
      calc
        _ ≤ |deriv θm z.2 * symmetricTerminalDouble E k z| +
            |θm z.2 * symmetricTerminalDerivativeDouble E k z| := abs_add_le _ _
        _ = |deriv θm z.2| *
              |symmetricTerminalDouble E k z| +
            |θm z.2| *
              |symmetricTerminalDerivativeDouble E k z| := by rw [abs_mul, abs_mul]
        _ ≤ Cθ' * M + M * ∫ s : ℝ, |deriv k s| := by
          apply add_le_add
          · calc
              |deriv θm z.2| * |symmetricTerminalDouble E k z| ≤
                  Cθ' * |symmetricTerminalDouble E k z| :=
                    mul_le_mul_of_nonneg_right hθderiv (abs_nonneg _)
              _ ≤ Cθ' * M := mul_le_mul_of_nonneg_left hbounds.2.1 hCθ'
          · calc
              |θm z.2| * |symmetricTerminalDerivativeDouble E k z| ≤
                  1 * |symmetricTerminalDerivativeDouble E k z| :=
                    mul_le_mul_of_nonneg_right hθabs (abs_nonneg _)
              _ ≤ 1 * (M * ∫ s : ℝ, |deriv k s|) :=
                    mul_le_mul_of_nonneg_left hbounds.2.2 (by norm_num)
              _ = M * ∫ s : ℝ, |deriv k s| := by ring
    calc
      _ = |E z| *
          |deriv θm z.2 * symmetricTerminalDouble E k z +
            θm z.2 * symmetricTerminalDerivativeDouble E k z| := abs_mul _ _
      _ ≤ |E z| * (Cθ' * M + M * ∫ s : ℝ, |deriv k s|) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ ≤ M * (Cθ' * M + M * ∫ s : ℝ, |deriv k s|) :=
        mul_le_mul_of_nonneg_right hEv (by positivity)
  have hQprod : volume.restrict Qm =
      (volume.restrict D).prod
        (volume.restrict (Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2))) := by
    change volume.restrict
      (D ×ˢ Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQle : volume.restrict Qm ≤ X := by
    rw [hQprod]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hGrestrict : AEStronglyMeasurable
      (fun z => E z * (deriv θm z.2 * symmetricTerminalDouble E k z +
        θm z.2 * symmetricTerminalDerivativeDouble E k z))
      (volume.restrict Qm) := by
    exact hGmeas.mono_measure hQle
  apply Integrable.of_bound hGrestrict
    (M * (Cθ' * M + M * ∫ s : ℝ, |deriv k s|))
  filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
  exact hGbound z hz

theorem symmetric_terminal_collar_tail {n : ℕ}
    (D : Set (Space n)) (hD : IsOpen D) (b ε : ℝ) (p : Exponent)
    (E : Space n × ℝ → ℝ)
    (hEmem : MemLp E p.q ((volume.restrict D).prod (volume : Measure ℝ))) :
    Tendsto
      (fun m : ℕ =>
        ∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1),
          |E z| ^ p.val)
      atTop (𝓝 0) := by
  classical
  let μD : Measure (Space n) := volume.restrict D
  let X : Measure (Space n × ℝ) := μD.prod volume
  let f : Space n × ℝ → ℝ := fun z => |E z| ^ p.val
  let B : ℕ → Set (Space n × ℝ) := fun m =>
    D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)
  let F : ℕ → Space n × ℝ → ℝ := fun m => (B m).indicator f
  have hEm : AEStronglyMeasurable E X := by simpa [X, μD] using hEmem.aestronglyMeasurable
  have hEp := hEmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hfmeas : AEStronglyMeasurable f X := by
    simpa [f, X, μD, Real.norm_eq_abs, p.q_toReal] using hEp.1
  have hfint : Integrable f X := by
    simpa [f, X, μD, Real.norm_eq_abs, p.q_toReal] using hEp
  have hBmeas (m : ℕ) : MeasurableSet (B m) := by
    exact hD.measurableSet.prod measurableSet_Icc
  have hFmeas (m : ℕ) : AEStronglyMeasurable (F m) X :=
    hfmeas.indicator (hBmeas m)
  have hbound (m : ℕ) : ∀ᵐ z ∂X, ‖F m z‖ ≤ f z := by
    filter_upwards with z
    have hfnonneg (z : Space n × ℝ) : 0 ≤ f z := by
      exact Real.rpow_nonneg (abs_nonneg _) _
    by_cases hz : z ∈ B m
    · simp [F, hz, Real.norm_of_nonneg (hfnonneg z)]
    · simp [F, hz, hfnonneg]
  have hpoint : ∀ᵐ z ∂X, Tendsto (fun m => F m z) atTop (𝓝 0) := by
    filter_upwards with z
    have hm := (tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop).eventually_gt_atTop
        (z.2 - b + 2 * ε)
    have heq : (fun m : ℕ => F m z) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [hm] with m hm
      have htime : z.2 < b + (m : ℝ) - 2 * ε := by linarith
      have hnot : z ∉ B m := by
        intro hz
        dsimp [B] at hz
        exact (not_le_of_gt htime) hz.2.1
      simp [F, hnot]
    exact tendsto_const_nhds.congr' heq.symm
  have hlim := tendsto_integral_of_dominated_convergence f hFmeas hfint hbound hpoint
  have hBrestrict (m : ℕ) : X.restrict (B m) = volume.restrict (B m) := by
    dsimp [X, μD, B]
    rw [← Measure.prod_restrict]
    rw [Measure.restrict_restrict hD.measurableSet, Set.inter_self]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hEq (m : ℕ) :
      (∫ z, F m z ∂X) =
        ∫ z in B m, f z := by
    calc
      (∫ z, F m z ∂X) = ∫ z in B m, f z ∂X := by
        change ∫ z, (B m).indicator f z ∂X = _
        rw [integral_indicator (hBmeas m)]
      _ = ∫ z in B m, f z := by
        rw [hBrestrict m]
  simpa using hlim.congr' (Filter.Eventually.of_forall hEq)

theorem symmetric_terminal_collar_pointwise {n : ℕ}
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b ε η M : ℝ) (hε : 0 < ε) (hη : 0 < η) (hM : 0 ≤ M)
    (k : ℝ → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k) (hksupp : tsupport k ⊆ Ioo (-ε) ε)
    (hknonneg : ∀ t, 0 ≤ k t) (hkmass : ∫ t, k t = 1)
    (hkeven : ∀ t, k (-t) = k t)
    (E : Space n × ℝ → ℝ) (p : Exponent)
    (hEmem : MemLp E p.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (hEbound : ∀ x ∈ D, ∀ t, |E (x,t)| ≤ M)
    (hEsections : ∀ x ∈ D,
      AEStronglyMeasurable (fun t : ℝ => E (x,t)) volume)
    (hEzero : ∀ x ∈ D, ∀ t < b + η, E (x,t) = 0)
    (m : ℕ) (hsmall : 2 / ((m : ℝ) + 2) < η)
    (hlarge : 2 * ε + 2 / ((m : ℝ) + 2) < (m : ℝ)) :
    let Q : Set (Space n × ℝ) := symmetricTerminalSlab D b m
    let B : Set (Space n × ℝ) :=
      D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)
    let θ : ℝ → ℝ := symmetricTerminalTheta b m
    let V : Space n × ℝ → ℝ := symmetricTerminalDouble E k
    let J : Space n × ℝ → ℝ := symmetricTerminalDerivativeDouble E k
    let E_R : Space n × ℝ → ℝ := fun z =>
      (Icc b (b + (m : ℝ))).indicator (fun t => E (z.1,t)) z.2
    let J_R : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, (∫ u : ℝ, E_R (z.1,u) * k (v-u)) * deriv k (z.2-v)
    let g : Space n × ℝ → ℝ := fun z =>
      E z * (deriv θ z.2 * V z + θ z.2 * J z)
    let H : Space n × ℝ → ℝ := fun z => E_R z * J_R z
    ∀ x ∈ D, ∀ t,
      ‖Q.indicator g (x,t) - H (x,t)‖ ≤
        (M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
          2 * ∫ s : ℝ, |deriv k s|)) *
          B.indicator (fun z => |E z|) (x,t) := by
  classical
  dsimp only
  let μD : Measure (Space n) := volume.restrict D
  let Q : Set (Space n × ℝ) := symmetricTerminalSlab D b m
  let B : Set (Space n × ℝ) :=
    D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)
  let θ : ℝ → ℝ := symmetricTerminalTheta b m
  let V : Space n × ℝ → ℝ := symmetricTerminalDouble E k
  let J : Space n × ℝ → ℝ := symmetricTerminalDerivativeDouble E k
  let E_R : Space n × ℝ → ℝ := fun z =>
    (Icc b (b + (m : ℝ))).indicator (fun t => E (z.1,t)) z.2
  let J_R : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E_R (z.1,u) * k (v-u)) * deriv k (z.2-v)
  let g : Space n × ℝ → ℝ := fun z =>
    E z * (deriv θ z.2 * V z + θ z.2 * J z)
  let H : Space n × ℝ → ℝ := fun z => E_R z * J_R z
  have hEbelow : ∀ x ∈ D, ∀ s < b, E (x,s) = 0 := by
    intro x hx s hs
    exact hEzero x hx s (by linarith)
  have hAR : b ≤ b + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hcan := _root_.PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_finite_time_cancellation
    D hD hDb E hEmem.aestronglyMeasurable M hM hEbound hEsections
    b (b + (m : ℝ)) ε hAR hε k hk hkc hksupp hknonneg hkmass hkeven
  rcases hcan with ⟨_hHint, _hHzero, _hJFbound, hJRbound,
    _hJRequal, hJbelow⟩
  have hLk : 0 ≤ ∫ s : ℝ, |deriv k s| :=
    integral_nonneg fun _ => abs_nonneg _
  have hσ : 0 ≤ _root_.PParabolic.Analysis.smoothTransitionDerivativeBound :=
    _root_.PParabolic.Analysis.smoothTransitionDerivativeBound_nonneg
  have hlowEq (x : Space n) (hx : x ∈ D) (t : ℝ)
      (ht : t ≤ b + (m : ℝ) - 2 * ε) :
      Q.indicator g (x,t) = H (x,t) := by
    by_cases hsmallT : t ≤ b + 2 / ((m : ℝ) + 2)
    · have hEz : E (x,t) = 0 := hEzero x hx t (by linarith [hsmall])
      have hERz : E_R (x,t) = 0 := by
        by_cases hmem : t ∈ Icc b (b + (m : ℝ))
        · simp [E_R, hmem, hEz]
        · simp [E_R, hmem]
      have hg : g (x,t) = 0 := by simp [g, hEz]
      have hH : H (x,t) = 0 := by simp [H, hERz]
      by_cases hQ : (x,t) ∈ Q
      · simp [hQ, hg, hH]
      · simp [hQ, hH]
    · have hθ : θ t = 1 := by
        apply symmetric_terminal_theta_one
        · linarith
        · linarith [ht]
      have hθ' : deriv θ t = 0 := by
        apply symmetric_terminal_theta_deriv_eq_zero b m
        · linarith
        · linarith [ht, hε]
      have hQ : (x,t) ∈ Q := by
        change x ∈ D ∧ b + (1 / ((m : ℝ) + 2)) / 2 < t ∧
          t < b + (m : ℝ) + 2
        refine ⟨hx, ?_, ?_⟩
        · have hγ : 0 < 1 / ((m : ℝ) + 2) := by positivity
          have hsmallT' : b + 2 / ((m : ℝ) + 2) < t :=
            lt_of_not_ge hsmallT
          have hlow' : b + (1 / ((m : ℝ) + 2)) / 2 <
              b + 2 / ((m : ℝ) + 2) := by
            linarith [symmetric_terminal_half_gamma_lt_two_div m]
          exact hlow'.trans hsmallT'
        · linarith [ht]
      have hERz : E_R (x,t) = E (x,t) := by
        have hpos2 : 0 < 2 / ((m : ℝ) + 2) := by positivity
        have htl : b ≤ t := by linarith
        have htu : t ≤ b + (m : ℝ) := by linarith [ht]
        simp [E_R, htl, htu]
      have hJRe : J_R (x,t) = J (x,t) := by
        apply hJbelow hEbelow x hx t
        exact ht
      rw [indicator_of_mem hQ]
      simp [g, H, hθ, hθ', hERz, hJRe]
  have hhighEq (x : Space n) (hx : x ∈ D) (t : ℝ)
      (ht : b + (m : ℝ) + 1 < t) :
      Q.indicator g (x,t) = H (x,t) := by
    have hθ : θ t = 0 := by
      change Real.smoothTransition ((t - b) / (1 / ((m : ℝ) + 2)) - 1) *
        Real.smoothTransition (b + (m : ℝ) + 1 - t) = 0
      have harg : b + (m : ℝ) + 1 - t ≤ 0 := by linarith
      rw [Real.smoothTransition.zero_of_nonpos harg]
      ring
    have hθ' : deriv θ t = 0 := by
      have he : θ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        change Real.smoothTransition ((s - b) / (1 / ((m : ℝ) + 2)) - 1) *
          Real.smoothTransition (b + (m : ℝ) + 1 - s) = 0
        have hs' : b + (m : ℝ) + 1 < s := by simpa only [mem_Ioi] using hs
        have harg : b + (m : ℝ) + 1 - s ≤ 0 := by linarith
        rw [Real.smoothTransition.zero_of_nonpos harg]
        ring
      exact he.deriv_eq.trans (deriv_const t 0)
    have hER : E_R (x,t) = 0 := by
      have hnot : t ∉ Icc b (b + (m : ℝ)) := by
        simp only [Set.mem_Icc, not_and_or, not_le]
        right
        linarith
      simp [E_R, hnot]
    have hg : g (x,t) = 0 := by simp [g, hθ, hθ']
    have hH : H (x,t) = 0 := by simp [H, hER]
    by_cases hQ : (x,t) ∈ Q
    · simp [hQ, hg, hH]
    · simp [hQ, hH]
  intro x hx t
  by_cases hB : t ∈ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)
  · have hQ : (x,t) ∈ Q := by
      change x ∈ D ∧ b + (1 / ((m : ℝ) + 2)) / 2 < t ∧
        t < b + (m : ℝ) + 2
      refine ⟨hx, ?_, ?_⟩
      · have hγ : 0 < 1 / ((m : ℝ) + 2) := by positivity
        have hhalf : (1 / ((m : ℝ) + 2)) / 2 <
            2 / ((m : ℝ) + 2) :=
          symmetric_terminal_half_gamma_lt_two_div m
        have hgap : b + (1 / ((m : ℝ) + 2)) / 2 <
            b + (m : ℝ) - 2 * ε := by linarith [hlarge, hhalf]
        exact hgap.trans_le hB.1
      · linarith [hB.2]
    have htop : b + 2 / ((m : ℝ) + 2) < t := by
      linarith [hB.1, hlarge]
    have hθ' := symmetric_terminal_theta_deriv_top_bound b m htop
    have hθ := symmetric_terminal_theta_range b m t
    have hθabs : |θ t| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hconv := symmetric_terminal_convolution_bounds
      D M hM E hEbound hEsections k hk hkc hknonneg hkmass x hx t
    have hV : |V (x,t)| ≤ M := by simpa only [V] using hconv.2.1
    have hJ : |J (x,t)| ≤ M * ∫ s : ℝ, |deriv k s| := by
      simpa [J, symmetricTerminalDerivativeDouble,
        symmetricTerminalInner] using _hJFbound x hx t
    have hJR : |J_R (x,t)| ≤ M * ∫ s : ℝ, |deriv k s| := by
      simpa only [J_R, E_R] using hJRbound x hx t
    have hER : |E_R (x,t)| ≤ |E (x,t)| := by
      by_cases hmem : t ∈ Icc b (b + (m : ℝ))
      · simp [E_R, hmem]
      · simp [E_R, hmem, abs_nonneg]
    have hterm : |deriv θ t * V (x,t) + θ t * J (x,t)| ≤
        _root_.PParabolic.Analysis.smoothTransitionDerivativeBound * M +
          M * ∫ s : ℝ, |deriv k s| := by
      calc
        _ ≤ |deriv θ t * V (x,t)| + |θ t * J (x,t)| := abs_add_le _ _
        _ = |deriv θ t| * |V (x,t)| + |θ t| * |J (x,t)| := by rw [abs_mul, abs_mul]
        _ ≤ _root_.PParabolic.Analysis.smoothTransitionDerivativeBound * M +
            M * ∫ s : ℝ, |deriv k s| := by
              apply add_le_add
              · exact mul_le_mul hθ' hV (abs_nonneg _) (by nlinarith [hM, hσ])
              · calc
                  |θ t| * |J (x,t)| ≤ 1 * |J (x,t)| :=
                    mul_le_mul_of_nonneg_right hθabs (abs_nonneg _)
                  _ ≤ 1 * (M * ∫ s : ℝ, |deriv k s|) :=
                    mul_le_mul_of_nonneg_left hJ (by norm_num)
                  _ = M * ∫ s : ℝ, |deriv k s| := by ring
    have hdiff : |g (x,t) - H (x,t)| ≤
        M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
          2 * ∫ s : ℝ, |deriv k s|) * |E (x,t)| := by
      change |E (x,t) * (deriv θ t * V (x,t) + θ t * J (x,t)) -
        E_R (x,t) * J_R (x,t)| ≤ _
      calc
        _ ≤ |E (x,t)| *
              |deriv θ t * V (x,t) + θ t * J (x,t)| +
              |E_R (x,t)| * |J_R (x,t)| := by
                calc
                  _ ≤ |E (x,t) * (deriv θ t * V (x,t) + θ t * J (x,t))| +
                        |E_R (x,t) * J_R (x,t)| := abs_sub _ _
                  _ = _ := by rw [abs_mul, abs_mul]
        _ ≤ |E (x,t)| *
              (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound * M +
                M * ∫ s : ℝ, |deriv k s|) +
              |E (x,t)| * (M * ∫ s : ℝ, |deriv k s|) := by
                apply add_le_add
                · exact mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
                · exact mul_le_mul hER hJR (abs_nonneg _) (abs_nonneg _)
        _ = M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
              2 * ∫ s : ℝ, |deriv k s|) * |E (x,t)| := by ring
    rw [show Q.indicator g (x,t) = g (x,t) by exact indicator_of_mem hQ g]
    rw [Real.norm_eq_abs]
    rw [show B.indicator (fun z => |E z|) (x,t) = |E (x,t)| by
      have hBin : (x,t) ∈ B := by
        change x ∈ D ∧ t ∈ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)
        exact ⟨hx,hB⟩
      exact indicator_of_mem hBin (fun z => |E z|)]
    exact hdiff
  · have hnot : t ∉ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1) := hB
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with htlow | hthigh
    · have hEq := hlowEq x hx t (le_of_lt htlow)
      rw [hEq]
      have hBnot : (x,t) ∉ B := by
        change ¬ (x ∈ D ∧ t ∈ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1))
        exact fun h => hB h.2
      rw [show B.indicator (fun z => |E z|) (x,t) = 0 by
        exact indicator_of_notMem hBnot (fun z => |E z|)]
      simp [H, E_R, J_R]
    · have hEq := hhighEq x hx t hthigh
      rw [hEq]
      have hBnot : (x,t) ∉ B := by
        change ¬ (x ∈ D ∧ t ∈ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1))
        exact fun h => hB h.2
      rw [show B.indicator (fun z => |E z|) (x,t) = 0 by
        exact indicator_of_notMem hBnot (fun z => |E z|)]
      simp [H, E_R, J_R]

theorem symmetric_terminal_collar_estimate {n : ℕ}
    (p : Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b ε η M : ℝ) (hε : 0 < ε) (hη : 0 < η) (hM : 0 ≤ M)
    (k : ℝ → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k) (hksupp : tsupport k ⊆ Ioo (-ε) ε)
    (hknonneg : ∀ t, 0 ≤ k t) (hkmass : ∫ t, k t = 1)
    (hkeven : ∀ t, k (-t) = k t)
    (E : Space n × ℝ → ℝ)
    (hEmem : MemLp E p.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (hEbound : ∀ x ∈ D, ∀ t, |E (x,t)| ≤ M)
    (hEsections : ∀ x ∈ D,
      AEStronglyMeasurable (fun t : ℝ => E (x,t)) volume)
    (hEzero : ∀ x ∈ D, ∀ t < b + η, E (x,t) = 0)
    (m : ℕ) (hsmall : 2 / ((m : ℝ) + 2) < η)
    (hlarge : 2 * ε + 2 / ((m : ℝ) + 2) < (m : ℝ)) :
    |∫ z in symmetricTerminalSlab D b m,
        E z * (deriv (symmetricTerminalTheta b m) z.2 *
          symmetricTerminalDouble E k z +
          symmetricTerminalTheta b m z.2 *
            symmetricTerminalDerivativeDouble E k z)| ≤
      M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
        2 * ∫ s : ℝ, |deriv k s|) *
        (((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
          (1 - 1 / p.val)) *
        (∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1),
          |E z| ^ p.val) ^ (1 / p.val) := by
  classical
  let μD : Measure (Space n) := volume.restrict D
  let X : Measure (Space n × ℝ) := μD.prod volume
  let Q : Set (Space n × ℝ) := symmetricTerminalSlab D b m
  let B : Set (Space n × ℝ) :=
    D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)
  let θ : ℝ → ℝ := symmetricTerminalTheta b m
  let V : Space n × ℝ → ℝ := symmetricTerminalDouble E k
  let J : Space n × ℝ → ℝ := symmetricTerminalDerivativeDouble E k
  let E_R : Space n × ℝ → ℝ := fun z =>
    (Icc b (b + (m : ℝ))).indicator (fun t => E (z.1,t)) z.2
  let J_R : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E_R (z.1,u) * k (v-u)) * deriv k (z.2-v)
  let g : Space n × ℝ → ℝ := fun z =>
    E z * (deriv θ z.2 * V z + θ z.2 * J z)
  let H : Space n × ℝ → ℝ := fun z => E_R z * J_R z
  let C : ℝ := M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
    2 * ∫ s : ℝ, |deriv k s|)
  have hQmeas : MeasurableSet Q := hD.measurableSet.prod measurableSet_Ioo
  have hBmeas : MeasurableSet B := hD.measurableSet.prod measurableSet_Icc
  have hQrestrict : X.restrict Q = volume.restrict Q := by
    dsimp [X, μD, Q, symmetricTerminalSlab]
    rw [← Measure.prod_restrict]
    rw [Measure.restrict_restrict hD.measurableSet, Set.inter_self]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hBrestrict : X.restrict B = volume.restrict B := by
    dsimp [X, μD, B]
    rw [← Measure.prod_restrict]
    rw [Measure.restrict_restrict hD.measurableSet, Set.inter_self]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hAR : b ≤ b + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hcan := _root_.PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_finite_time_cancellation
    D hD hDb E hEmem.aestronglyMeasurable M hM hEbound hEsections
    b (b + (m : ℝ)) ε hAR hε k hk hkc hksupp hknonneg hkmass hkeven
  rcases hcan with ⟨hHint, hHzero, _hJFbound, _hJRbound,
    _hJRequal, _hJbelow⟩
  have hHInt : Integrable H X := by simpa [H, E_R, J_R] using hHint
  have hHzero : (∫ z, H z ∂X) = 0 := by simpa [H, E_R, J_R] using hHzero
  have hGInt : Integrable g (volume.restrict Q) := by
    simpa [g, θ, V, J, Q, symmetricTerminalTheta,
      symmetricTerminalDouble, symmetricTerminalInner,
      symmetricTerminalDerivativeDouble] using
      symmetric_terminal_time_integrable
        D hD hDb b M hM k hk hkc hknonneg hkmass E p.q hEmem hEbound
        hEsections m
  have hGIndInt : Integrable (Q.indicator g) X := by
    apply (integrable_indicator_iff hQmeas).2
    change Integrable g (X.restrict Q)
    rw [hQrestrict]
    exact hGInt
  have hDiffInt : Integrable (fun z => Q.indicator g z - H z) X :=
    hGIndInt.sub hHInt
  have hDinX : ∀ᵐ z ∂X, z.1 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae
      (hD.measurableSet.preimage measurable_fst)).2
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    filter_upwards with t
    exact hx
  have hpointwise := symmetric_terminal_collar_pointwise
    D hD hDb b ε η M hε hη hM k hk hkc hksupp hknonneg hkmass hkeven
    E p hEmem hEbound hEsections hEzero m hsmall hlarge
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hM (add_nonneg
      _root_.PParabolic.Analysis.smoothTransitionDerivativeBound_nonneg
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)))
  have hpointAE : ∀ᵐ z ∂X,
      ‖Q.indicator g z - H z‖ ≤ C * B.indicator (fun w => |E w|) z := by
    filter_upwards [hDinX] with z hzD
    rcases z with ⟨x,t⟩
    simpa [C, Q, B, θ, V, J, E_R, J_R, g, H] using hpointwise x hzD t
  let μB : Measure (Space n × ℝ) := volume.restrict B
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (Icc (b + (m : ℝ) - 2 * ε)
      (b + (m : ℝ) + 1))) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hBprod : μB =
      (volume.restrict D).prod
        (volume.restrict (Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1))) := by
    change volume.restrict
      (D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfiniteB : IsFiniteMeasure μB :=
    hBprod ▸ (inferInstance : IsFiniteMeasure
      ((volume.restrict D).prod
        (volume.restrict (Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1)))))
  let _ : IsFiniteMeasure μB := hfiniteB
  have hEmB : MemLp E p.q μB := by
    have hle : μB ≤ X := by
      change volume.restrict B ≤ X
      rw [← hBrestrict]
      exact Measure.restrict_le_self
    exact hEmem.mono_measure hle
  have hconst : MemLp (fun _ : Space n × ℝ => (1 : ℝ)) p.dual.q μB :=
    memLp_const _
  have hEabsInt : Integrable (fun z => |E z|) μB := by
    let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hi := hEmB.norm.integrable_mul hconst.norm
    convert hi using 1
    ext z
    simp [Real.norm_eq_abs]
  have hBindInt : Integrable (B.indicator (fun z => |E z|)) X := by
    apply (integrable_indicator_iff hBmeas).2
    change Integrable (fun z => |E z|) (X.restrict B)
    rw [hBrestrict]
    exact hEabsInt
  have hCBindInt : Integrable (fun z => C * B.indicator (fun w => |E w|) z) X :=
    hBindInt.const_mul C
  have hsetInt : (∫ z in Q, g z) = ∫ z, Q.indicator g z ∂X := by
    calc
      (∫ z in Q, g z) = ∫ z in Q, g z ∂X := by rw [← hQrestrict]
      _ = ∫ z, Q.indicator g z ∂X := (integral_indicator hQmeas).symm
  have hpair : (∫ z in Q, g z) = ∫ z, (Q.indicator g z - H z) ∂X := by
    calc
      (∫ z in Q, g z) = ∫ z, Q.indicator g z ∂X := hsetInt
      _ = ∫ z, (Q.indicator g z - H z) ∂X := by
        rw [integral_sub hGIndInt hHInt, hHzero]
        simp
  have hBsetInt : (∫ z, B.indicator (fun w => |E w|) z ∂X) =
      ∫ z in B, |E z| := by
    calc
      _ = ∫ z in B, |E z| ∂X := integral_indicator hBmeas
      _ = ∫ z in B, |E z| := by rw [hBrestrict]
  have hpointIntegral : ‖∫ z in Q, g z‖ ≤ C * (∫ z in B, |E z|) := by
    rw [hpair]
    calc
      _ ≤ ∫ z, ‖Q.indicator g z - H z‖ ∂X := norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * B.indicator (fun w => |E w|) z ∂X :=
        integral_mono_ae hDiffInt.norm hCBindInt hpointAE
      _ = C * (∫ z in B, |E z|) := by rw [integral_const_mul, hBsetInt]
  have hL1 := symmetric_terminal_collar_l1_bound
    D hD hDb b ε hε p hp E hEmem m
  have hfinal :
      ‖∫ z in Q, g z‖ ≤
        C * (((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
          (1 - 1 / p.val)) *
          (∫ z in B, |E z| ^ p.val) ^ (1 / p.val) := by
    calc
      _ ≤ C * (∫ z in B, |E z|) := hpointIntegral
      _ ≤ C * ((((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
          (1 - 1 / p.val)) *
          (∫ z in B, |E z| ^ p.val) ^ (1 / p.val)) :=
        mul_le_mul_of_nonneg_left hL1 hCnonneg
      _ = _ := by ring
  simpa [C, Q, B, g, θ, V, J, symmetricTerminalTheta,
    symmetricTerminalDouble, symmetricTerminalInner,
    symmetricTerminalDerivativeDouble] using hfinal

theorem symmetric_terminal_window {n : ℕ}
    (D : Set (Space n)) (b : ℝ) (K : Set (Space n × ℝ))
    (hKcompact : IsCompact K) (hKsubset : K ⊆ D ×ˢ Ioi b) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      symmetricTerminalSlab D b m ⊆ D ×ˢ Ioi b ∧
      K ⊆ symmetricTerminalSlab D b m ∧
      HasCompactSupport (symmetricTerminalTheta b m) ∧
      ContDiff ℝ (⊤ : ℕ∞) (symmetricTerminalTheta b m) ∧
      tsupport (symmetricTerminalTheta b m) ⊆
        Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2) ∧
      (∀ t, 0 ≤ symmetricTerminalTheta b m t ∧
        symmetricTerminalTheta b m t ≤ 1) ∧
      (∀ t ∈ Prod.snd '' K, symmetricTerminalTheta b m t = 1) := by
  classical
  by_cases hKne : K.Nonempty
  · obtain ⟨zlo, hzlo, hmin⟩ := hKcompact.exists_isMinOn hKne continuous_snd.continuousOn
    obtain ⟨zhi, hzhi, hmax⟩ := hKcompact.exists_isMaxOn hKne continuous_snd.continuousOn
    let a : ℝ := zlo.2
    let c : ℝ := zhi.2
    have hba : b < a := (hKsubset hzlo).2
    have hmin' : ∀ z ∈ K, a ≤ z.2 := fun z hz => hmin hz
    have hmax' : ∀ z ∈ K, z.2 ≤ c := fun z hz => hmax hz
    obtain ⟨mL, hmL⟩ := exists_nat_gt (2 / (a - b))
    obtain ⟨mU, hmU⟩ := exists_nat_gt (c - b)
    refine ⟨max mL mU, ?_⟩
    intro m hm
    have hmLcast : (mL : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_left mL mU) hm)
    have hmUcast : (mU : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_right mL mU) hm)
    have hgap : 0 < a - b := by linarith
    have hprod : 2 < (a - b) * ((m : ℝ) + 2) := by
      have hmul : 2 < (a - b) * (mL : ℝ) := by
        simpa only [mul_comm] using (div_lt_iff₀ hgap).1 hmL
      have hmono : (a - b) * (mL : ℝ) ≤ (a - b) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hmLcast hgap.le
      nlinarith
    have hsmall : 2 / ((m : ℝ) + 2) < a - b :=
      (div_lt_iff₀ (by positivity)).2 hprod
    have htop : c < b + (m : ℝ) := by linarith [hmU, hmUcast]
    have hKsub : K ⊆ symmetricTerminalSlab D b m := by
      intro z hz
      have hzD : z.1 ∈ D := (hKsubset hz).1
      have hzlo : a ≤ z.2 := hmin' z hz
      have zhi : z.2 ≤ c := hmax' z hz
      have hlow : b + (1 / ((m : ℝ) + 2)) / 2 < z.2 := by
        have hγ : 0 < 1 / ((m : ℝ) + 2) := by positivity
        have hsmall' : (1 / ((m : ℝ) + 2)) / 2 < 2 / ((m : ℝ) + 2) := by
          calc
            (1 / ((m : ℝ) + 2)) / 2 < 2 * (1 / ((m : ℝ) + 2)) := by nlinarith
            _ = 2 / ((m : ℝ) + 2) := by ring
        have hlow' : b + (1 / ((m : ℝ) + 2)) / 2 < a := by linarith
        exact hlow'.trans_le hzlo
      have hupp : z.2 < b + (m : ℝ) + 2 := by linarith
      exact ⟨hzD, hlow, hupp⟩
    have hQsub : symmetricTerminalSlab D b m ⊆ D ×ˢ Ioi b := by
      intro z hz
      rcases hz with ⟨hzD, hlow, _⟩
      refine ⟨hzD, ?_⟩
      have hγ : 0 < (1 / ((m : ℝ) + 2)) / 2 := by positivity
      exact lt_trans (by linarith) hlow
    have hKplateau : ∀ t ∈ Prod.snd '' K,
        symmetricTerminalTheta b m t = 1 := by
      intro t ht
      rcases ht with ⟨z, hz, rfl⟩
      have hzlo : a ≤ z.2 := hmin' z hz
      have zhi : z.2 ≤ c := hmax' z hz
      apply symmetric_terminal_theta_one
      · have : 2 / ((m : ℝ) + 2) < z.2 - b := by linarith [hsmall]
        linarith
      · linarith
    exact ⟨hQsub, hKsub, symmetric_terminal_theta_compact b m,
      symmetric_terminal_theta_contDiff b m,
      symmetric_terminal_theta_tsupport b m,
      symmetric_terminal_theta_range b m, hKplateau⟩
  · refine ⟨0, ?_⟩
    intro m _
    have hQsub : symmetricTerminalSlab D b m ⊆ D ×ˢ Ioi b := by
      intro z hz
      rcases hz with ⟨hzD, ht, _⟩
      refine ⟨hzD, ?_⟩
      have hγ : 0 < (1 / ((m : ℝ) + 2)) / 2 := by positivity
      exact lt_trans (by linarith) ht
    have hKsub : K ⊆ symmetricTerminalSlab D b m := by
      intro z hz
      exact (hKne ⟨z, hz⟩).elim
    have hKplateau : ∀ t ∈ Prod.snd '' K,
        symmetricTerminalTheta b m t = 1 := by
      intro t ht
      rcases ht with ⟨z, hz, _⟩
      exact (hKne ⟨z, hz⟩).elim
    exact ⟨hQsub, hKsub, symmetric_terminal_theta_compact b m,
      symmetric_terminal_theta_contDiff b m,
      symmetric_terminal_theta_tsupport b m,
      symmetric_terminal_theta_range b m, hKplateau⟩

theorem symmetric_terminal_pointwise_eventually (b t : ℝ)
    (ht : b < t) : ∀ᶠ m : ℕ in atTop,
      symmetricTerminalTheta b m t = 1 := by
  obtain ⟨mL, hmL⟩ := exists_nat_gt (2 / (t - b))
  obtain ⟨mU, hmU⟩ := exists_nat_gt (t - b)
  have hgap : 0 < t - b := by linarith
  apply eventually_atTop.2
  refine ⟨max mL mU, ?_⟩
  intro m hm
  have hmLcast : (mL : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (le_trans (le_max_left mL mU) hm)
  have hmUcast : (mU : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (le_trans (le_max_right mL mU) hm)
  have hprod : 2 < (t - b) * ((m : ℝ) + 2) := by
    have hmul : 2 < (t - b) * (mL : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ hgap).1 hmL
    have hmono : (t - b) * (mL : ℝ) ≤ (t - b) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hmLcast hgap.le
    nlinarith
  have hsmall : 2 / ((m : ℝ) + 2) < t - b :=
    (div_lt_iff₀ (by positivity)).2 hprod
  have htop : t < b + (m : ℝ) := by linarith [hmU, hmUcast]
  apply symmetric_terminal_theta_one
  · linarith
  · linarith

theorem symmetric_terminal_integral_tendsto_of_bound
    {ι : Type*} {f u : ι → ℝ} {l : Filter ι} (A r : ℝ)
    (hr : 0 < r)
    (hzero : Tendsto u l (𝓝 0))
    (hbound : ∀ᶠ i in l, |f i| ≤ A * (u i) ^ r) :
    Tendsto f l (𝓝 0) := by
  have hpow : Tendsto (fun i => (u i) ^ r) l (𝓝 0) := by
    simpa only [Real.zero_rpow (ne_of_gt hr)] using
      hzero.rpow_const (Or.inr hr.le)
  have hupper : Tendsto (fun i => A * (u i) ^ r) l (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul A
  have hnorm : Tendsto (fun i => |f i|) l (𝓝 0) := by
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      hbound hupper
  exact (tendsto_zero_iff_norm_tendsto_zero).2 (by
    simpa only [Real.norm_eq_abs] using hnorm)

theorem symmetric_terminal_integral_tendsto_of_collar_estimate
    {n : ℕ} (D : Set (Space n)) (hD : IsOpen D) (b ε M : ℝ)
    (k : ℝ → ℝ) (E : Space n × ℝ → ℝ) (p : Exponent)
    (hEmem : MemLp E p.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (hEstimate : ∀ᶠ m : ℕ in atTop,
      |∫ z in symmetricTerminalSlab D b m,
          E z * (deriv (symmetricTerminalTheta b m) z.2 *
            symmetricTerminalDouble E k z +
            symmetricTerminalTheta b m z.2 *
              symmetricTerminalDerivativeDouble E k z)| ≤
        M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
          2 * ∫ s : ℝ, |deriv k s|) *
          (((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
            (1 - 1 / p.val)) *
          (∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1),
            |E z| ^ p.val) ^ (1 / p.val)) :
    Tendsto
      (fun m =>
        ∫ z in symmetricTerminalSlab D b m,
          E z * (deriv (symmetricTerminalTheta b m) z.2 *
            symmetricTerminalDouble E k z +
            symmetricTerminalTheta b m z.2 *
              symmetricTerminalDerivativeDouble E k z))
      atTop (𝓝 0) := by
  let tail : ℕ → ℝ := fun m =>
    ∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1),
      |E z| ^ p.val
  let f : ℕ → ℝ := fun m =>
    ∫ z in symmetricTerminalSlab D b m,
      E z * (deriv (symmetricTerminalTheta b m) z.2 *
        symmetricTerminalDouble E k z +
        symmetricTerminalTheta b m z.2 *
          symmetricTerminalDerivativeDouble E k z)
  let C : ℝ := M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
    2 * ∫ s : ℝ, |deriv k s|) *
    (((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
      (1 - 1 / p.val))
  have htail : Tendsto tail atTop (𝓝 0) := by
    simpa only [tail] using
      symmetric_terminal_collar_tail D hD b ε p E hEmem
  have hbound : ∀ᶠ m : ℕ in atTop, |f m| ≤ C * (tail m) ^ (1 / p.val) := by
    filter_upwards [hEstimate] with m hm
    simpa only [f, C, tail] using hm
  have hr : 0 < (1 / p.val : ℝ) := one_div_pos.mpr p.pos
  exact symmetric_terminal_integral_tendsto_of_bound C (1 / p.val)
    hr htail hbound

/-- The literal
large-window cutoffs have the required compact support and plateau geometry. -/
theorem symmetric_terminal_cutoff_geometry {n : ℕ}
    (D : Set (Space n)) (b : ℝ) (K : Set (Space n × ℝ))
    (hKcompact : IsCompact K) (hKsubset : K ⊆ D ×ˢ Ioi b) :
    let θ : ℕ → ℝ → ℝ := fun m t =>
      Real.smoothTransition ((t - b) / (1 / ((m : ℝ) + 2)) - 1) *
        Real.smoothTransition (b + (m : ℝ) + 1 - t)
    let Q : ℕ → Set (Space n × ℝ) := fun m =>
      D ×ˢ Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2)
    (∃ m₀ : ℕ, ∀ m ≥ m₀,
      Q m ⊆ D ×ˢ Ioi b ∧ K ⊆ Q m ∧ HasCompactSupport (θ m) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ m) ∧
      tsupport (θ m) ⊆ Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2) ∧
      (∀ t, 0 ≤ θ m t ∧ θ m t ≤ 1) ∧
      (∀ t ∈ Prod.snd '' K, θ m t = 1)) ∧
    (∀ t, b < t → ∀ᶠ m : ℕ in atTop, θ m t = 1) := by
  classical
  dsimp only
  refine ⟨symmetric_terminal_window D b K hKcompact hKsubset, ?_⟩
  intro t ht
  exact symmetric_terminal_pointwise_eventually b t ht

/-- The literal
large-window cutoffs have the stated collar estimate and vanishing time term. -/
theorem symmetric_terminal_cutoff {n : ℕ}
    (p : Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b ε η M : ℝ) (hε : 0 < ε) (hη : 0 < η) (hM : 0 ≤ M)
    (k : ℝ → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k)
    (hksupp : tsupport k ⊆ Ioo (-ε) ε)
    (hknonneg : ∀ t, 0 ≤ k t)
    (hkmass : ∫ t, k t = 1)
    (hkeven : ∀ t, k (-t) = k t)
    (E : Space n × ℝ → ℝ)
    (hEmem : MemLp E p.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (hEbound : ∀ x ∈ D, ∀ t, |E (x,t)| ≤ M)
    (hEsections : ∀ x ∈ D, AEStronglyMeasurable (fun t : ℝ => E (x,t)) volume)
    (hEzero : ∀ x ∈ D, ∀ t < b + η, E (x,t) = 0)
    (K : Set (Space n × ℝ)) (hKcompact : IsCompact K)
    (hKsubset : K ⊆ D ×ˢ Ioi b) :
    let θ : ℕ → ℝ → ℝ := fun m t =>
      Real.smoothTransition ((t - b) / (1 / ((m : ℝ) + 2)) - 1) *
        Real.smoothTransition (b + (m : ℝ) + 1 - t)
    let Q : ℕ → Set (Space n × ℝ) := fun m =>
      D ×ˢ Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2)
    let Ck : Space n × ℝ → ℝ := fun z =>
      ∫ u : ℝ, E (z.1, u) * k (z.2 - u)
    let V : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, Ck (z.1, v) * k (z.2 - v)
    let J : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, Ck (z.1, v) * deriv k (z.2 - v)
    (∃ m₀ : ℕ, ∀ m ≥ m₀,
      Q m ⊆ D ×ˢ Ioi b ∧
      K ⊆ Q m ∧
      HasCompactSupport (θ m) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ m) ∧
      tsupport (θ m) ⊆ Ioo (b + (1 / ((m : ℝ) + 2)) / 2) (b + (m : ℝ) + 2) ∧
      (∀ t, 0 ≤ θ m t ∧ θ m t ≤ 1) ∧
      (∀ t ∈ Prod.snd '' K, θ m t = 1) ∧
      Integrable
        (fun z => E z * (deriv (θ m) z.2 * V z + θ m z.2 * J z))
        (volume.restrict (Q m)) ∧
      |∫ z in Q m, E z * (deriv (θ m) z.2 * V z + θ m z.2 * J z)| ≤
        M * (sSup (range fun t : ℝ => |deriv Real.smoothTransition t|) +
          2 * ∫ s, |deriv k s|) *
          (((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
            (1 - 1 / p.val)) *
          (∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1),
            |E z| ^ p.val) ^ (1 / p.val)) ∧
    (∀ t, b < t → ∀ᶠ m : ℕ in atTop, θ m t = 1) ∧
    Tendsto
      (fun m => ∫ z in Q m,
        E z * (deriv (θ m) z.2 * V z + θ m z.2 * J z))
      atTop (𝓝 0) := by
  classical
  dsimp only
  let θ : ℕ → ℝ → ℝ := fun m => symmetricTerminalTheta b m
  let Q : ℕ → Set (Space n × ℝ) := fun m =>
    symmetricTerminalSlab D b m
  let Ck : Space n × ℝ → ℝ := fun z =>
    symmetricTerminalInner E k z
  let V : Space n × ℝ → ℝ := fun z =>
    symmetricTerminalDouble E k z
  let J : Space n × ℝ → ℝ := fun z =>
    symmetricTerminalDerivativeDouble E k z
  have hgeometry := symmetric_terminal_cutoff_geometry
    D b K hKcompact hKsubset
  rcases hgeometry with ⟨⟨mgeo, hgeo⟩, hpoint⟩
  obtain ⟨mη, hmη⟩ := exists_nat_gt (2 / η)
  obtain ⟨mL, hmL⟩ := exists_nat_gt (2 * ε + 2)
  let m₀ := max mgeo (max mη mL)
  have hsmall_of_large {m : ℕ} (hm : m₀ ≤ m) :
      2 / ((m : ℝ) + 2) < η := by
    have hmη' : (mη : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans
        (le_trans (le_max_left mη mL) (le_max_right mgeo (max mη mL))) hm)
    have hprod : 2 < η * ((m : ℝ) + 2) := by
      have hprod0 : 2 < η * (mη : ℝ) := by
        simpa only [mul_comm] using (div_lt_iff₀ hη).1 hmη
      have hmono : η * (mη : ℝ) ≤ η * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hmη' hη.le
      nlinarith
    exact (div_lt_iff₀ (by positivity)).2 hprod
  have hlarge_of_large {m : ℕ} (hm : m₀ ≤ m) :
      2 * ε + 2 / ((m : ℝ) + 2) < (m : ℝ) := by
    have hmL' : 2 * ε + 2 < (m : ℝ) := by
      have hcast : (mL : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_trans
          (le_trans (le_max_right mη mL) (le_max_right mgeo (max mη mL))) hm)
      exact lt_of_lt_of_le hmL hcast
    have hfrac : 2 / ((m : ℝ) + 2) < 1 := by
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith
    linarith
  have hEstimate : ∀ᶠ m : ℕ in atTop,
      |∫ z in Q m,
          E z * (deriv (θ m) z.2 * V z + θ m z.2 * J z)| ≤
        M * (_root_.PParabolic.Analysis.smoothTransitionDerivativeBound +
          2 * ∫ s : ℝ, |deriv k s|) *
          (((volume.restrict D).real Set.univ * (1 + 2 * ε)) ^
            (1 - 1 / p.val)) *
          (∫ z in D ×ˢ Icc (b + (m : ℝ) - 2 * ε) (b + (m : ℝ) + 1),
            |E z| ^ p.val) ^ (1 / p.val) := by
    apply Filter.eventually_atTop.2
    refine ⟨m₀, ?_⟩
    intro m hm
    have hs := hsmall_of_large hm
    have hl := hlarge_of_large hm
    have he := symmetric_terminal_collar_estimate p hp D hD hDb
      b ε η M hε hη hM k hk hkc hksupp hknonneg hkmass hkeven E hEmem
      hEbound hEsections hEzero m hs hl
    simpa [Q, θ, V, J, symmetricTerminalSlab,
      symmetricTerminalTheta, symmetricTerminalDouble,
      symmetricTerminalInner,
      symmetricTerminalDerivativeDouble,
      _root_.PParabolic.Analysis.smoothTransitionDerivativeBound] using he
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨m₀, ?_⟩
    intro m hm
    have hmgeo : mgeo ≤ m := le_trans (le_max_left mgeo (max mη mL)) hm
    have hgeom := hgeo m hmgeo
    have hs := hsmall_of_large hm
    have hl := hlarge_of_large hm
    rcases hgeom with ⟨hQsub, hKsub, hcompact, hcont, htsupp, hrange, hplateau⟩
    have hint := symmetric_terminal_time_integrable D hD hDb b M hM
      k hk hkc hknonneg hkmass E p.q hEmem hEbound hEsections m
    have hest := symmetric_terminal_collar_estimate p hp D hD hDb
      b ε η M hε hη hM k hk hkc hksupp hknonneg hkmass hkeven E hEmem
      hEbound hEsections hEzero m hs hl
    rw [symmetric_terminal_theta_mul] at hint hest
    refine ⟨hQsub, hKsub, hcompact, hcont, htsupp, hrange, hplateau, ?_, ?_⟩
    · simpa [Q, V, J, symmetricTerminalSlab,
        symmetricTerminalDouble,
        symmetricTerminalInner,
        symmetricTerminalDerivativeDouble] using hint
    · simpa [Q, V, J, symmetricTerminalSlab,
        symmetricTerminalDouble,
        symmetricTerminalInner,
        symmetricTerminalDerivativeDouble,
        _root_.PParabolic.Analysis.smoothTransitionDerivativeBound] using hest
  · exact hpoint
  · exact symmetric_terminal_integral_tendsto_of_collar_estimate
      D hD b ε M k E p hEmem hEstimate

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison
