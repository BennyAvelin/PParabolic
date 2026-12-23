/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain

import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PParabolic.Analysis.Geometry.EuclideanBall

/-! Smooth and measurable approximations of indicators of Euclidean closed balls. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

open Set MeasureTheory Filter
open Classical
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

noncomputable section

namespace PParabolic.FunctionSpaces

/-- Continuous radial inner cutoffs of a Euclidean closed ball. -/
def closedBallInnerCutoff {n : ℕ} (x₀ : Space n) (ρ : ℝ) (m : ℕ) :
    Space n → ℝ := fun x =>
  max 0 (min 1 (((m : ℝ) + 1) * (ρ - spatialLength (x - x₀))))

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
The zero extension of the fixed (L^2) jump datum's real-valued slice formula. -/
def heightReplacedSlice {n : ℕ} (D : GeneralReference.ReferenceDomain n)
    (v : Space n × ℝ → ℝ) (T a : ℝ) (F : Set (Space n)) : Space n → ℝ :=
  fun x => if _hx : x ∈ D.carrier then
    let vT := v (x, T)
    vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x
  else 0

/-- Membership in the image of a Hilbert closed ball under `toVec`. -/
theorem mem_closedBall_image_toVec_iff {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (x : Space n) :
    x ∈ HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ↔
      spatialLength (x - x₀) ≤ ρ := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hdist : dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) ≤ ρ := by
      rw [← hxy]
      simpa using hy
    rw [Analysis.dist_ofVec_eq_spatialLength] at hdist
    exact hdist
  · intro hx
    refine ⟨HilbertVec.ofVec x, ?_, by simp⟩
    simpa [Analysis.dist_ofVec_eq_spatialLength] using hx

/-- The closed-ball inner cutoff is continuous. -/
theorem continuous_closedBallInnerCutoff {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) : Continuous (closedBallInnerCutoff x₀ ρ m) := by
  have hlength : Continuous (fun x : Space n => spatialLength (x - x₀)) := by
    have hnorm : (fun x : Space n => spatialLength (x - x₀)) =
        fun x => ‖HilbertVec.ofVec (x - x₀)‖ := by
      funext x
      exact Analysis.spatialLength_eq_norm (x - x₀)
    rw [hnorm]
    exact (HilbertVec.ofVecL n).continuous.comp
      (continuous_id.sub continuous_const) |>.norm
  unfold closedBallInnerCutoff
  exact continuous_const.max (continuous_const.min
    (continuous_const.mul (continuous_const.sub hlength)))

/-- The closed-ball inner cutoff takes values in `[0, 1]`. -/
theorem closedBallInnerCutoff_bounds {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) (x : Space n) :
    0 ≤ closedBallInnerCutoff x₀ ρ m x ∧
      closedBallInnerCutoff x₀ ρ m x ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩

/-- The closed-ball inner cutoff is bounded by the ball indicator. -/
theorem closedBallInnerCutoff_le_indicator {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) (x : Space n) :
    closedBallInnerCutoff x₀ ρ m x ≤
      (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ).indicator
        (fun _ => (1 : ℝ)) x := by
  let F : Set (Space n) := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
  by_cases hx : x ∈ F
  · rw [Set.indicator_of_mem hx]
    exact (closedBallInnerCutoff_bounds x₀ ρ m x).2
  · have hdist : ρ - spatialLength (x - x₀) < 0 := by
      have hnot : ¬ spatialLength (x - x₀) ≤ ρ := by
        intro hle
        exact hx ((mem_closedBall_image_toVec_iff x₀ ρ x).2 hle)
      linarith
    have hmul : ((m : ℝ) + 1) * (ρ - spatialLength (x - x₀)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hdist
    have hzero : closedBallInnerCutoff x₀ ρ m x = 0 := by
      unfold closedBallInnerCutoff
      rw [max_eq_left (le_of_lt (lt_of_le_of_lt (min_le_right _ _) hmul))]
    rw [hzero]
    change 0 ≤ F.indicator (fun _ => (1 : ℝ)) x
    simp [F, hx]

/-- The closed-ball inner cutoffs increase with the index. -/
theorem monotone_closedBallInnerCutoff {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) (x : Space n) :
    closedBallInnerCutoff x₀ ρ m x ≤ closedBallInnerCutoff x₀ ρ (m + 1) x := by
  let d := ρ - spatialLength (x - x₀)
  by_cases hd : 0 ≤ d
  · have hmul : ((m : ℝ) + 1) * d ≤ (((m + 1 : ℕ) : ℝ) + 1) * d := by
      have hn : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
        norm_cast
        omega
      exact mul_le_mul_of_nonneg_right hn hd
    dsimp [closedBallInnerCutoff, d]
    exact max_le_max le_rfl (min_le_min le_rfl hmul)
  · have hd' : d < 0 := lt_of_not_ge hd
    have hmul₁ : ((m : ℝ) + 1) * d < 0 := mul_neg_of_pos_of_neg (by positivity) hd'
    have hmul₂ : (((m + 1 : ℕ) : ℝ) + 1) * d < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hd'
    have hzero₁ : max 0 (min 1 (((m : ℝ) + 1) * d)) = 0 :=
      max_eq_left (le_of_lt (lt_of_le_of_lt (min_le_right _ _) hmul₁))
    have hzero₂ : max 0 (min 1 ((((m + 1 : ℕ) : ℝ) + 1) * d)) = 0 :=
      max_eq_left (le_of_lt (lt_of_le_of_lt (min_le_right _ _) hmul₂))
    change max 0 (min 1 (((m : ℝ) + 1) * d)) ≤
      max 0 (min 1 ((((m + 1 : ℕ) : ℝ) + 1) * d))
    rw [hzero₁, hzero₂]

/-- The closed-ball inner cutoff converges away from the sphere. -/
theorem tendsto_closedBallInnerCutoff {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (x : Space n) (hneq : spatialLength (x - x₀) ≠ ρ) :
    Tendsto (fun m => closedBallInnerCutoff x₀ ρ m x) atTop
      (𝓝 ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ).indicator
        (fun _ => (1 : ℝ)) x)) := by
  by_cases hinside : spatialLength (x - x₀) < ρ
  · have hgap : 0 < ρ - spatialLength (x - x₀) := sub_pos.mpr hinside
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ρ - spatialLength (x - x₀)))
    have hNmul : 1 < (N : ℝ) * (ρ - spatialLength (x - x₀)) :=
      (div_lt_iff₀ hgap).mp hN
    have hF : x ∈ HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ :=
      (mem_closedBall_image_toVec_iff x₀ ρ x).2 hinside.le
    have hevent : ∀ᶠ m : ℕ in atTop, closedBallInnerCutoff x₀ ρ m x = 1 := by
      filter_upwards [eventually_ge_atTop N] with m hm
      have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hraw : 1 ≤ ((m : ℝ) + 1) * (ρ - spatialLength (x - x₀)) := by
        nlinarith [hgap, hNmul]
      simp [closedBallInnerCutoff, min_eq_left hraw]
    have hseq : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop]
        fun m => closedBallInnerCutoff x₀ ρ m x := by
      filter_upwards [hevent] with m hm
      exact hm.symm
    simpa [Set.indicator_of_mem hF] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr' hseq
  · have houtside : ρ < spatialLength (x - x₀) := by
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · exact (hinside hlt).elim
      · exact hgt
    have hF : x ∉ HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ := by
      intro hx
      exact (not_le_of_gt houtside) ((mem_closedBall_image_toVec_iff x₀ ρ x).1 hx)
    have hzero (m : ℕ) : closedBallInnerCutoff x₀ ρ m x = 0 := by
      have hgap : ρ - spatialLength (x - x₀) < 0 := sub_neg.mpr houtside
      have hmul : ((m : ℝ) + 1) * (ρ - spatialLength (x - x₀)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hgap
      unfold closedBallInnerCutoff
      rw [max_eq_left (le_of_lt (lt_of_le_of_lt (min_le_right _ _) hmul))]
    have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
        fun m => closedBallInnerCutoff x₀ ρ m x := by
      filter_upwards [] with m
      exact (hzero m).symm
    simpa [hF] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq

/-- The image of a closed ball has null frontier. -/
theorem volume_frontier_closedBall_image_zero {n : ℕ} (hn : 2 ≤ n)
    (x₀ : Space n) (ρ : ℝ) :
    volume (frontier (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ)) = 0 := by
  apply measure_mono_null
    (t := {x : Space n | spatialLength (x - x₀) = ρ})
  · intro x hx
    exact (Analysis.frontier_closedBall_image_toVec hn x₀ ρ x).1 hx
  · exact Analysis.volume_spatialLength_levelSet_eq_zero hn x₀ ρ

/-- The reciprocal sequence tends to zero. -/
private theorem tendsto_reciprocal :
    Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Scalar multiples of the reciprocal sequence tend to zero. -/
private theorem tendsto_scaled_reciprocal (c : ℝ) :
    Tendsto (fun j : ℕ => c / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul tendsto_reciprocal

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
Construct the smooth lower and upper data for the Hilbert ball slice, together
with their genuine restricted `L²` classes and the two convergences to the
fixed trace class. The radius-zero and negative-radius branches are included. -/
theorem exists_smooth_two_sided_closedBall_indicator_L2 {n : ℕ} (hn : 2 ≤ n)
    (D : GeneralReference.ReferenceDomain n) (a : ℝ) (ha : 0 < a)
    (x0 : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ ⊆ D.carrier)
    (g : FunctionSpaces.ValueLp D.carrier)
    (hg : (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ).indicator
        (fun _ => a)) :
    ∃ fminus fplus : ℕ → Space n → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fminus j) ∧ HasCompactSupport (fminus j) ∧
        tsupport (fminus j) ⊆ D.carrier) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fplus j) ∧ HasCompactSupport (fplus j) ∧
        tsupport (fplus j) ⊆ D.carrier) ∧
      (∀ j x, 0 ≤ fminus j x ∧ fminus j x ≤ a *
        (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ).indicator
          (fun _ => (1 : ℝ)) x) ∧
      (∀ j x, 0 ≤ fplus j x ∧
        fplus j x ≤ a + 1 / ((j : ℝ) + 1)) ∧
      (∀ j x, x ∈ HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ →
        fplus j x = a + 1 / ((j : ℝ) + 1)) ∧
      ∃ hminus : ∀ j, MemLp (fminus j) 2 (FunctionSpaces.spatialMeasure D.carrier),
      ∃ hplus : ∀ j, MemLp (fplus j) 2 (FunctionSpaces.spatialMeasure D.carrier),
        Tendsto (fun j => (hminus j).toLp (fminus j)) atTop (𝓝 g) ∧
        Tendsto (fun j => (hplus j).toLp (fplus j)) atTop (𝓝 g) := by
  classical
  let F : Set (Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  let center : HilbertVec n := HilbertVec.ofVec x0
  let O : Set (HilbertVec n) :=
    (HilbertVec.continuousLinearEquivVec n) ⁻¹' D.carrier
  have hFiff (x : Space n) :
      x ∈ F ↔ dist (HilbertVec.ofVec x) center ≤ ρ := by
    dsimp [F, center]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy]
      simpa using hy
    · intro hx
      exact ⟨HilbertVec.ofVec x, hx, by simp⟩
  have hFempty (hρneg : ρ < 0) : F = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false]
    constructor
    · intro hx
      have hle := (hFiff x).1 hx
      have hdist : 0 ≤ dist (HilbertVec.ofVec x) center := dist_nonneg
      linarith
    · intro hfalse
      exact hfalse.elim
  have hKsub : Metric.closedBall center ρ ⊆ O := by
    intro y hy
    apply hF
    exact ⟨y, hy, rfl⟩
  have hOopen : IsOpen O := D.geometry.1.preimage
    (HilbertVec.continuousLinearEquivVec n).continuous
  obtain ⟨eps, heps, hepsO⟩ :=
    (isCompact_closedBall center ρ).exists_cthickening_subset_open hOopen hKsub
  let δ : ℕ → ℝ := fun j => eps / ((j : ℝ) + 1)
  have hδpos (j : ℕ) : 0 < δ j := by
    dsimp [δ]
    positivity
  have hδle (j : ℕ) : δ j ≤ eps := by
    dsimp [δ]
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have hjN : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      exact_mod_cast hjN
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_of_lt heps]
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_scaled_reciprocal eps
  let η : ℕ → ℝ := fun j => min eps (ρ / 2) / ((j : ℝ) + 1)
  have hηpos (j : ℕ) (hρ : 0 < ρ) : 0 < η j := by
    dsimp [η]
    positivity
  have hηle (j : ℕ) (hρ : 0 < ρ) : η j ≤ ρ / 2 := by
    dsimp [η]
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have hjN : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      exact_mod_cast hjN
    rw [div_le_iff₀ (by positivity)]
    have hmin : min eps (ρ / 2) ≤ ρ / 2 := min_le_right _ _
    nlinarith
  have hηlim (hρ : 0 < ρ) : Tendsto η atTop (𝓝 0) := by
    simpa [η] using tendsto_scaled_reciprocal (min eps (ρ / 2))
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall center ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  let hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI := hμfinite
  let bminus (hρ : 0 < ρ) (j : ℕ) : ContDiffBump center :=
    ⟨ρ - η j, ρ, by have := hηle j hρ; linarith,
      by have := hηpos j hρ; linarith⟩
  let bplus (hρ : 0 ≤ ρ) (j : ℕ) : ContDiffBump center :=
    ⟨max ρ (δ j / 2), ρ + δ j,
      lt_of_lt_of_le (by positivity) (le_max_right _ _), by
        have hδ := hδpos j
        rcases le_total ρ (δ j / 2) with hle | hle
        · rw [max_eq_right hle]
          linarith [hρ]
        · rw [max_eq_left hle]
          linarith⟩
  let fm : ℕ → Space n → ℝ := fun j x =>
    if hρ : 0 < ρ then a * bminus hρ j (HilbertVec.ofVec x) else 0
  let fp : ℕ → Space n → ℝ := fun j x =>
    if hρ : 0 ≤ ρ then (a + 1 / ((j : ℝ) + 1)) * bplus hρ j (HilbertVec.ofVec x) else 0
  have hFouter (j : ℕ) (hρ : 0 ≤ ρ) :
      HilbertVec.toVec '' Metric.closedBall center (ρ + δ j) ⊆ D.carrier := by
    have hwide : Metric.closedBall center (ρ + δ j) ⊆
        Metric.cthickening eps (Metric.closedBall center ρ) := by
      rw [cthickening_closedBall (le_of_lt heps) hρ]
      apply Metric.closedBall_subset_closedBall
      nlinarith [hδle j]
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hepsO (hwide hy)
  have hcontm (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fm j) := by
    by_cases hρ : 0 < ρ
    · simp only [fm, dif_pos hρ]
      exact contDiff_const.mul
        ((bminus hρ j).contDiff.comp (HilbertVec.ofVecL n).contDiff)
    · simpa [fm, hρ] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space n => (0 : ℝ)))
  have hcontp (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fp j) := by
    by_cases hρ : 0 ≤ ρ
    · simp only [fp, dif_pos hρ]
      exact contDiff_const.mul
        ((bplus hρ j).contDiff.comp (HilbertVec.ofVecL n).contDiff)
    · simpa [fp, hρ] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space n => (0 : ℝ)))
  have hcompactm (j : ℕ) : HasCompactSupport (fm j) := by
    by_cases hρ : 0 < ρ
    · simp only [fm, dif_pos hρ]
      let K : Set (Space n) := HilbertVec.toVec '' Metric.closedBall center ρ
      have hK : IsCompact K := by
        dsimp [K]
        exact (isCompact_closedBall center ρ).image
          (HilbertVec.continuousLinearEquivVec n).continuous
      apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      have hx' : HilbertVec.ofVec x ∈ Function.support (bminus hρ j) := by
        have hxv : a * (bminus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
          simpa only [Function.mem_support] using hx
        have hbne : (bminus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
          intro hz
          apply hxv
          simp [hz]
        simpa only [Function.mem_support] using hbne
      rw [(bminus hρ j).support_eq] at hx'
      exact ⟨HilbertVec.ofVec x, Metric.ball_subset_closedBall hx', by simp⟩
    · have hzero : fm j = 0 := by
        funext x
        simp [fm, hρ]
      rw [hzero]
      exact HasCompactSupport.zero
  have hcompactp (j : ℕ) : HasCompactSupport (fp j) := by
    by_cases hρ : 0 ≤ ρ
    · simp only [fp, dif_pos hρ]
      let K : Set (Space n) := HilbertVec.toVec '' Metric.closedBall center (ρ + δ j)
      have hK : IsCompact K := by
        dsimp [K]
        exact (isCompact_closedBall center (ρ + δ j)).image
          (HilbertVec.continuousLinearEquivVec n).continuous
      apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      have hx' : HilbertVec.ofVec x ∈ Function.support (bplus hρ j) := by
        have hxv : (a + 1 / ((j : ℝ) + 1)) * (bplus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
          simpa only [Function.mem_support] using hx
        have hbne : (bplus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
          intro hz
          apply hxv
          simp [hz]
        simpa only [Function.mem_support] using hbne
      rw [(bplus hρ j).support_eq] at hx'
      exact ⟨HilbertVec.ofVec x, Metric.ball_subset_closedBall hx', by simp⟩
    · have hzero : fp j = 0 := by
        funext x
        simp [fp, hρ]
      rw [hzero]
      exact HasCompactSupport.zero
  have htsuppm (j : ℕ) : tsupport (fm j) ⊆ D.carrier := by
    by_cases hρ : 0 < ρ
    · have hK : IsClosed (HilbertVec.toVec '' Metric.closedBall center ρ) :=
        hFcompact.isClosed
      have hsupp : Function.support (fm j) ⊆
          HilbertVec.toVec '' Metric.closedBall center ρ := by
        simp only [fm, dif_pos hρ]
        intro x hx
        have hx' : HilbertVec.ofVec x ∈ Function.support (bminus hρ j) := by
          have hxv : a * (bminus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
            simpa only [Function.mem_support] using hx
          have hbne : (bminus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
            intro hz
            apply hxv
            simp [hz]
          simpa only [Function.mem_support] using hbne
        rw [(bminus hρ j).support_eq] at hx'
        exact ⟨HilbertVec.ofVec x, Metric.ball_subset_closedBall hx', by simp⟩
      rw [tsupport]
      exact closure_minimal hsupp hK |>.trans hF
    · simp [fm, hρ]
  have htsuppp (j : ℕ) : tsupport (fp j) ⊆ D.carrier := by
    by_cases hρ : 0 ≤ ρ
    · have hK : IsClosed (HilbertVec.toVec '' Metric.closedBall center (ρ + δ j)) :=
        (isCompact_closedBall center (ρ + δ j)).image
          (HilbertVec.continuousLinearEquivVec n).continuous |>.isClosed
      have hsupp : Function.support (fp j) ⊆
          HilbertVec.toVec '' Metric.closedBall center (ρ + δ j) := by
        simp only [fp, dif_pos hρ]
        intro x hx
        have hx' : HilbertVec.ofVec x ∈ Function.support (bplus hρ j) := by
          have hxv : (a + 1 / ((j : ℝ) + 1)) * (bplus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
            simpa only [Function.mem_support] using hx
          have hbne : (bplus hρ j) (HilbertVec.ofVec x) ≠ 0 := by
            intro hz
            apply hxv
            simp [hz]
          simpa only [Function.mem_support] using hbne
        rw [(bplus hρ j).support_eq] at hx'
        exact ⟨HilbertVec.ofVec x, Metric.ball_subset_closedBall hx', by simp⟩
      rw [tsupport]
      exact (closure_minimal hsupp hK).trans (hFouter j hρ)
    · simp [fp, hρ]
  have hvaluesm (j : ℕ) (x : Space n) :
      0 ≤ fm j x ∧ fm j x ≤ a * F.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hρ : 0 < ρ
    · by_cases hx : x ∈ F
      · have hb := (bminus hρ j).nonneg (x := HilbertVec.ofVec x)
        have hb' := (bminus hρ j).le_one (x := HilbertVec.ofVec x)
        simp only [fm, dif_pos hρ]
        rw [Set.indicator_of_mem hx]
        constructor <;> nlinarith [ha, hb, hb']
      · have hdist : ρ < dist (HilbertVec.ofVec x) center := by
          apply lt_of_not_ge
          intro hle
          exact hx ((hFiff x).2 hle)
        have hz := (bminus hρ j).zero_of_le_dist (le_of_lt hdist)
        simp [fm, hρ, hz, hx]
    · have ha0 : 0 ≤ a := ha.le
      by_cases hx : x ∈ F
      · simp [fm, hρ, hx]
        positivity
      · simp [fm, hρ, hx]
  have hvaluesp (j : ℕ) (x : Space n) :
      0 ≤ fp j x ∧ fp j x ≤ a + 1 / ((j : ℝ) + 1) := by
    by_cases hρ : 0 ≤ ρ
    · have hM : 0 < a + 1 / ((j : ℝ) + 1) := by positivity
      have hb := (bplus hρ j).nonneg (x := HilbertVec.ofVec x)
      have hb' := (bplus hρ j).le_one (x := HilbertVec.ofVec x)
      simp only [fp, dif_pos hρ]
      constructor <;> nlinarith [hM, hb, hb']
    · simp [fp, hρ]
      positivity
  have hplateau (j : ℕ) (x : Space n) (hx : x ∈ F) :
      fp j x = a + 1 / ((j : ℝ) + 1) := by
    have hdist := (hFiff x).1 hx
    have hρ : 0 ≤ ρ := le_trans dist_nonneg hdist
    have hrin : dist (HilbertVec.ofVec x) center ≤ max ρ (δ j / 2) :=
      le_trans hdist (le_max_left _ _)
    have hone := (bplus hρ j).one_of_mem_closedBall (by
      change dist (HilbertVec.ofVec x) center ≤ max ρ (δ j / 2)
      exact hrin)
    simp only [fp, dif_pos hρ]
    rw [hone]
    ring
  have hboundm (j : ℕ) (x : Space n) : ‖fm j x‖ ≤ a + 1 := by
    have h := hvaluesm j x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    have hind0 : 0 ≤ F.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ F <;> simp [hx]
    have hind1 : F.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ F <;> simp [hx]
    have haind : a * F.indicator (fun _ => (1 : ℝ)) x ≤ a := by
      calc
        a * F.indicator (fun _ => (1 : ℝ)) x ≤ a * 1 :=
          mul_le_mul_of_nonneg_left hind1 ha.le
        _ = a := by ring
    exact le_trans h.2 (le_trans haind (by linarith))
  have hMle (j : ℕ) : a + 1 / ((j : ℝ) + 1) ≤ a + 1 := by
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have hjN : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      exact_mod_cast hjN
    have hrec : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one₀ (by positivity)]
      linarith
    linarith
  have hboundp (j : ℕ) (x : Space n) : ‖fp j x‖ ≤ a + 1 := by
    have h := hvaluesp j x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact le_trans h.2 (hMle j)
  have hmemm (j : ℕ) : MemLp (fm j) 2 μ := by
    exact ((hcontm j).continuous.memLp_of_hasCompactSupport (hcompactm j)).restrict D.carrier
  have hmemp (j : ℕ) : MemLp (fp j) 2 μ := by
    exact ((hcontp j).continuous.memLp_of_hasCompactSupport (hcompactp j)).restrict D.carrier
  have hmem0 : MemLp (F.indicator (fun _ => a)) 2 μ :=
    (MeasureTheory.Lp.memLp g).ae_eq hg
  have hclass0 : (hmem0.toLp (F.indicator (fun _ => a))) = g := by
    apply MeasureTheory.Lp.ext
    filter_upwards [hmem0.coeFn_toLp, hg] with x hx₁ hx₂
    exact hx₁.trans hx₂.symm
  have hstrongm (j : ℕ) : AEStronglyMeasurable (fm j) μ :=
    ((hcontm j).continuous.aestronglyMeasurable).restrict
  have hstrongp (j : ℕ) : AEStronglyMeasurable (fp j) μ :=
    ((hcontp j).continuous.aestronglyMeasurable).restrict
  have hui_m : UnifIntegrable fm 2 μ := by
    apply MeasureTheory.unifIntegrable_of (by norm_num) (by norm_num) hstrongm
    intro ε hε
    let C : NNReal := ⟨a + 2, by linarith [ha]⟩
    refine ⟨C, ?_⟩
    intro j
    have hempty : {x : Space n | C ≤ ‖fm j x‖₊} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' : a + 2 ≤ ‖fm j x‖ := by
        have hxC : (C : ℝ) ≤ ‖fm j x‖ := by exact_mod_cast hx
        change a + 2 ≤ ‖fm j x‖ at hxC
        exact hxC
      linarith [hboundm j x]
    rw [hempty]
    simp
  have hui_p : UnifIntegrable fp 2 μ := by
    apply MeasureTheory.unifIntegrable_of (by norm_num) (by norm_num) hstrongp
    intro ε hε
    let C : NNReal := ⟨a + 2, by linarith [ha]⟩
    refine ⟨C, ?_⟩
    intro j
    have hempty : {x : Space n | C ≤ ‖fp j x‖₊} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' : a + 2 ≤ ‖fp j x‖ := by
        have hxC : (C : ℝ) ≤ ‖fp j x‖ := by exact_mod_cast hx
        change a + 2 ≤ ‖fp j x‖ at hxC
        exact hxC
      linarith [hboundp j x]
    rw [hempty]
    simp
  have hMlim : Tendsto (fun j : ℕ => a + 1 / ((j : ℝ) + 1)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds.add tendsto_reciprocal)
  have hlimplusPoint (x : Space n) :
      Tendsto (fun j => fp j x) atTop (𝓝 ((F.indicator (fun _ => a)) x)) := by
    by_cases hρ : 0 ≤ ρ
    · by_cases hx : x ∈ F
      · have hplateau' : (fun j : ℕ => a + 1 / ((j : ℝ) + 1)) =ᶠ[atTop]
            (fun j => fp j x) :=
          by
            filter_upwards [] with j
            exact (hplateau j x hx).symm
        simpa [Set.indicator_of_mem hx] using hMlim.congr' hplateau'
      · have hdist : ρ < dist (HilbertVec.ofVec x) center := by
          apply lt_of_not_ge
          intro hle
          exact hx ((hFiff x).2 hle)
        have hevent : ∀ᶠ j : ℕ in atTop, δ j < dist (HilbertVec.ofVec x) center - ρ :=
          hδlim.eventually (Iio_mem_nhds (sub_pos.mpr hdist))
        have hz : ∀ᶠ j : ℕ in atTop, fp j x = 0 := by
          filter_upwards [hevent] with j hj
          have hlarge : ρ + δ j < dist (HilbertVec.ofVec x) center := by linarith
          have hbzero := (bplus hρ j).zero_of_le_dist (le_of_lt hlarge)
          simp [fp, hρ, hbzero]
        have hzero : (F.indicator (fun _ => a)) x = 0 := by simp [hx]
        rw [hzero]
        have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j => fp j x) := by
          filter_upwards [hz] with j hj
          exact hj.symm
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq
    · have hρneg : ρ < 0 := lt_of_not_ge hρ
      have hFempty := hFempty hρneg
      have hzero : (F.indicator (fun _ => a)) x = 0 := by simp [hFempty]
      rw [hzero]
      have hz : ∀ᶠ j : ℕ in atTop, fp j x = 0 := by
        filter_upwards [] with j
        simp [fp, hρ]
      have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j => fp j x) := by
        filter_upwards [hz] with j hj
        exact hj.symm
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq
  have hlimplus : ∀ᵐ x ∂μ,
      Tendsto (fun j => fp j x) atTop (𝓝 ((F.indicator (fun _ => a)) x)) :=
    Filter.Eventually.of_forall hlimplusPoint
  have hlimminusPoint (x : Space n)
      (hboundary : spatialLength (x - x0) ≠ ρ) :
      Tendsto (fun j => fm j x) atTop (𝓝 ((F.indicator (fun _ => a)) x)) := by
    by_cases hρ : 0 < ρ
    · have hdistne : dist (HilbertVec.ofVec x) center ≠ ρ := by
        change dist (HilbertVec.ofVec x) (HilbertVec.ofVec x0) ≠ ρ
        rw [Analysis.dist_ofVec_eq_spatialLength]
        exact hboundary
      rcases lt_or_gt_of_ne hdistne with hinside | houtside
      · have hx : x ∈ F := (hFiff x).2 hinside.le
        have hevent : ∀ᶠ j : ℕ in atTop, η j < ρ - dist (HilbertVec.ofVec x) center :=
          (hηlim hρ).eventually (Iio_mem_nhds (sub_pos.mpr hinside))
        have hone : ∀ᶠ j : ℕ in atTop, fm j x = a := by
          filter_upwards [hevent] with j hj
          have hclosed : dist (HilbertVec.ofVec x) center ≤ ρ - η j := by linarith
          have hb := (bminus hρ j).one_of_mem_closedBall (by simpa using hclosed)
          simp [fm, hρ, hb]
        have hone' : (fun _ : ℕ => a) =ᶠ[atTop] (fun j => fm j x) := by
          filter_upwards [hone] with j hj
          exact hj.symm
        have htarget : (F.indicator (fun _ => a)) x = a := by simp [hx]
        rw [htarget]
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).congr' hone'
      · have hx : x ∉ F := by
          intro hx
          have hle := (hFiff x).1 hx
          linarith
        have hz : ∀ j : ℕ, fm j x = 0 := by
          intro j
          have hbzero := (bminus hρ j).zero_of_le_dist (le_of_lt houtside)
          simp [fm, hρ, hbzero]
        have hzero : (F.indicator (fun _ => a)) x = 0 := by simp [hx]
        rw [hzero]
        have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j => fm j x) := by
          filter_upwards [] with j
          exact (hz j).symm
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq
    · by_cases hρzero : ρ = 0
      · have hx : x ∉ F := by
          intro hx
          have hle := (hFiff x).1 hx
          have hdist0 : dist (HilbertVec.ofVec x) center = 0 := by
            apply le_antisymm
            · simpa [hρzero] using hle
            · exact dist_nonneg
          have hvec : HilbertVec.ofVec x = center := dist_eq_zero.mp hdist0
          have hx0 : x = x0 := by
            have hcoord := congrArg HilbertVec.toVec hvec
            simpa [center] using hcoord
          exact hboundary (by simp [hx0, hρzero, Analysis.spatialLength_eq_norm])
        have hzero : (F.indicator (fun _ => a)) x = 0 := by simp [hx]
        rw [hzero]
        have hz : ∀ j : ℕ, fm j x = 0 := by simp [fm, hρ]
        have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j => fm j x) := by
          filter_upwards [] with j
          exact (hz j).symm
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq
      · have hρneg : ρ < 0 := lt_of_le_of_ne (le_of_not_gt hρ) hρzero
        have hFempty := hFempty hρneg
        have hzero : (F.indicator (fun _ => a)) x = 0 := by simp [hFempty]
        rw [hzero]
        have hz : ∀ j : ℕ, fm j x = 0 := by simp [fm, hρ]
        have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j => fm j x) := by
          filter_upwards [] with j
          exact (hz j).symm
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
          hseq
  have hlimminus : ∀ᵐ x ∂μ,
      Tendsto (fun j => fm j x) atTop (𝓝 ((F.indicator (fun _ => a)) x)) := by
    by_cases hρ : 0 < ρ
    · have hnotVolume : ∀ᵐ x ∂volume, spatialLength (x - x0) ≠ ρ := by
        apply ae_iff.mpr
        simpa only [not_not] using Analysis.volume_spatialLength_levelSet_eq_zero hn x0 ρ
      have hnot : ∀ᵐ x ∂μ, spatialLength (x - x0) ≠ ρ :=
        ae_restrict_of_ae hnotVolume
      filter_upwards [hnot] with x hx
      exact hlimminusPoint x hx
    · by_cases hρzero : ρ = 0
      · have hnotVolume : ∀ᵐ x ∂volume, x ≠ x0 := by
          apply ae_iff.mpr
          have hbad : {x : Space n | ¬x ≠ x0} = ({x0} : Set (Space n)) := by
            ext x
            simp
          rw [hbad]
          exact Analysis.volume_singleton_space hn x0
        have hnot : ∀ᵐ x ∂μ, x ≠ x0 := ae_restrict_of_ae hnotVolume
        filter_upwards [hnot] with x hx
        have hboundary : spatialLength (x - x0) ≠ ρ := by
          intro heq
          have hdist0 : dist (HilbertVec.ofVec x) center = 0 := by
            rw [Analysis.dist_ofVec_eq_spatialLength]
            simpa [hρzero] using heq
          have hvec : HilbertVec.ofVec x = center := dist_eq_zero.mp hdist0
          have hx0 : x = x0 := by
            have hcoord := congrArg HilbertVec.toVec hvec
            simpa [center] using hcoord
          exact hx hx0
        exact hlimminusPoint x hboundary
      · have hρneg : ρ < 0 := lt_of_le_of_ne (le_of_not_gt hρ) hρzero
        have hFempty := hFempty hρneg
        have hzero : ∀ x, (F.indicator (fun _ => a)) x = 0 := by simp [hFempty]
        have hz : ∀ x j, fm j x = 0 := by
          intro x j
          simp [fm, hρ]
        filter_upwards [] with x
        rw [hzero x]
        have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j => fm j x) := by
          filter_upwards [] with j
          exact (hz x j).symm
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq
  have hnormm : Tendsto (fun j => eLpNorm (fm j - F.indicator (fun _ => a)) 2 μ)
      atTop (𝓝 0) :=
    MeasureTheory.tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      hstrongm hmem0 hui_m hlimminus
  have hnormp : Tendsto (fun j => eLpNorm (fp j - F.indicator (fun _ => a)) 2 μ)
      atTop (𝓝 0) :=
    MeasureTheory.tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      hstrongp hmem0 hui_p hlimplus
  let hfact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI := hfact
  have htendm : Tendsto (fun j => (hmemm j).toLp (fm j)) atTop
      (𝓝 (hmem0.toLp (F.indicator (fun _ => a)))) :=
    (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fm hmemm
      (F.indicator (fun _ => a)) hmem0).2 hnormm
  have htendp : Tendsto (fun j => (hmemp j).toLp (fp j)) atTop
      (𝓝 (hmem0.toLp (F.indicator (fun _ => a)))) :=
    (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fp hmemp
      (F.indicator (fun _ => a)) hmem0).2 hnormp
  refine ⟨fm, fp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hcontm j, hcompactm j, htsuppm j⟩
  · intro j
    exact ⟨hcontp j, hcompactp j, htsuppp j⟩
  · intro j x
    exact hvaluesm j x
  · intro j x
    exact hvaluesp j x
  · intro j x hx
    exact hplateau j x hx
  · exact ⟨hmemm, hmemp, ⟨by simpa [hclass0] using htendm,
      by simpa [hclass0] using htendp⟩⟩
end PParabolic.FunctionSpaces

end
