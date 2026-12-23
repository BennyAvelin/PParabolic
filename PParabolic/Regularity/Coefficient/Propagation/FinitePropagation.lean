/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PParabolic.Regularity.Coefficient.Propagation.ZeroBottomEnergy
public import PParabolic.Regularity.Analysis.QuantitativeSobolev.ParabolicSource
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Regularity.Moser.Cutoff.Spatial

/-! # Bounded finite propagation

The shrinking-radius iteration for `lem:persistence` in `subsec:coefficient-sufficiency`
(forthcoming revision of arXiv:2610.26466). -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Propagation

open Equation.LocalEnergy.Weak (cylinderMeasure)
open FunctionSpaces


open Regularity.Internal.LocalEnergy.Moser

/-- Monotonicity of the physical balls (`lem:persistence`). -/
theorem quantitativePhysicalBall_mono {n : ℕ} (x₀ : Space n) {r R : ℝ} (h : r ≤ R) :
    quantitativePhysicalBall x₀ r ⊆ quantitativePhysicalBall x₀ R :=
  fun _ hx => lt_of_lt_of_le hx h

/-- Smooth nested cutoffs with the inverse-gap derivative bound (`lem:persistence`). -/
theorem exists_nested_ball_cutoffs :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (x₀ : Space n) {r R : ℝ}, 0 < r → r < R →
      ∃ η : Space n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ quantitativePhysicalBall x₀ R ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ quantitativePhysicalBall x₀ r, η x = 1) ∧
        ∀ x, ‖smoothSpatialGradient η x‖ ≤ C / (R - r) := by
  obtain ⟨K, hK, hdK⟩ := exists_transition_derivative_bound
  refine ⟨8 * (K + 1), by positivity, ?_⟩
  intro n x₀ r R hr hR
  let ψ : Space n → ℝ := spatialCutoff r R
  let η : Space n → ℝ := fun x => ψ (x - x₀)
  have hψ := contDiff_spatialCutoff n r R
  have hη : ContDiff ℝ ∞ η := hψ.comp (contDiff_id.sub contDiff_const)
  have hs : tsupport η ⊆ (fun x : Space n => x - x₀) ⁻¹' tsupport ψ :=
    closure_minimal (fun x hx => subset_tsupport ψ hx)
      ((isClosed_tsupport ψ).preimage (continuous_id.sub continuous_const))
  have hsR : tsupport η ⊆ quantitativePhysicalBall x₀ R := fun x hx =>
    tsupport_spatialCutoff_subset hr.le hR (hs hx)
  refine ⟨η, hη, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport η)
      ((FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ R).subset hsR),
    hsR, fun x => spatialCutoff_bounds r R (x - x₀),
    fun x hx => spatialCutoff_one hr.le hR (le_of_lt hx), ?_⟩
  intro x
  have hd : fderiv ℝ η x = fderiv ℝ ψ (x - x₀) := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
    simpa [η, ψ, Function.comp_def] using (((hψ.differentiable (by norm_num) (x - x₀)).hasFDerivAt).comp x hsub).fderiv
  have hgrad : smoothSpatialGradient η x = smoothSpatialGradient ψ (x - x₀) := by
    simp only [smoothSpatialGradient, hd]
  rw [hgrad]
  exact (norm_smoothSpatialGradient_spatialCutoff_le hK hdK hr.le hR _).trans
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hR.le))

/-- Intrinsic finite-propagation time (`lem:persistence`). -/
def Internal.propagationTime (p : Exponent) (κ M R : ℝ) : ℝ := κ * M ^ (2 - p.val) * R ^ p.val

open PParabolic.Coefficient.Propagation.Internal (propagationTime ZeroBottomEnergyAt)

/-- Nonnegative moment of a state on a measurable region (`lem:persistence`). -/
def moment {n : ℕ} (e : ℝ) (Q : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Q, ‖u z‖ₑ ^ e

/-- Scalar extinction at the critical admissible coefficient (`lem:persistence`). -/
theorem tendsto_zero_of_power_recurrence {B γ D : ℝ} (hB : 1 < B) (hγ : 1 < γ)
    (Y : ℕ → ℝ) (hY : ∀ j, 0 ≤ Y j) (hY₀ : Y 0 ≤ 1)
    (hD : D ≤ B ^ (-(γ - 1)⁻¹))
    (hstep : ∀ j : ℕ, Y (j + 1) ≤ D * B ^ j * (Y j) ^ γ) :
    Tendsto Y atTop (𝓝 0) := by
  have hB₀ : 0 < B := zero_lt_one.trans hB
  let ρ := B ^ (-(γ - 1)⁻¹)
  have hρ₀ : 0 < ρ := Real.rpow_pos_of_pos hB₀ _
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB
    (neg_neg_of_pos (inv_pos.mpr (sub_pos.mpr hγ)))
  have hbound : ∀ j : ℕ, Y j ≤ ρ ^ j := by
    intro j
    induction j with
    | zero => simpa using hY₀
    | succ j ih =>
      have hexp : -(γ - 1)⁻¹ + (j : ℝ) + (-(γ - 1)⁻¹ * (j : ℝ)) * γ =
          -(γ - 1)⁻¹ * ((j : ℝ) + 1) := by
        field_simp [ne_of_gt (sub_pos.mpr hγ)]
        ring
      calc
        Y (j + 1) ≤ D * B ^ j * (Y j) ^ γ := hstep j
        _ ≤ ρ * B ^ j * (ρ ^ j) ^ γ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hD (pow_nonneg hB₀.le _))
            (Real.rpow_le_rpow (hY j) ih (zero_le_one.trans hγ.le))
            (Real.rpow_nonneg (hY j) _) (mul_nonneg hρ₀.le (pow_nonneg hB₀.le _))
        _ = ρ ^ (j + 1) := by
          simp only [ρ, ← Real.rpow_natCast, ← Real.rpow_mul hB₀.le, ← Real.rpow_add hB₀,
            Nat.cast_add, Nat.cast_one, hexp]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁) hY hbound

/-- A sufficiently short intrinsic time for radius extinction (`lem:persistence`). -/
theorem exists_small_clock {C B γ σ : ℝ} (hC : 0 < C) (hB : 1 < B) (hσ : 0 < σ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ d : ℝ, 0 ≤ d → d ≤ κ →
      C * d ^ σ ≤ B ^ (-(γ - 1)⁻¹) := by
  let ρ := B ^ (-(γ - 1)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (zero_lt_one.trans hB) _
  let κ := (ρ / C) ^ σ⁻¹
  have hκ : 0 < κ := Real.rpow_pos_of_pos (div_pos hρ hC) _
  refine ⟨κ, hκ, fun d hd hdk => ?_⟩
  calc
    C * d ^ σ ≤ C * κ ^ σ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hdk hσ.le) hC.le
    _ = ρ := by
      rw [show κ ^ σ = ρ / C by
        rw [← Real.rpow_mul (div_pos hρ hC).le, inv_mul_cancel₀ hσ.ne', Real.rpow_one]]
      field_simp

/-- Hölder bounds the lower moment by the higher moment and total measure (`lem:persistence`). -/
theorem power_moment_le_higher_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (e : ℝ) :
    (∫⁻ x, (f x) ^ e ∂μ) ≤
      (∫⁻ x, (f x) ^ (e / α) ∂μ) ^ α * μ univ ^ (1 - α) := by
  have hc : α⁻¹.HolderConjugate (1 - α)⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨one_lt_inv₀ hα |>.mpr hα₁, by simp⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (hf.pow_const e)
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, one_div, inv_inv,
    ← ENNReal.rpow_mul, div_eq_mul_inv] using h

/-- A vanishing positive-order moment implies almost-everywhere vanishing (`lem:persistence`). -/
theorem ae_zero_of_zero_power_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {e : ℝ} (he : 0 < e)
    (h : (∫⁻ x, ‖f x‖ₑ ^ e ∂μ) = 0) : f =ᵐ[μ] 0 := by
  filter_upwards [(lintegral_eq_zero_iff' (hf.enorm.pow_const e)).mp h] with x hx
  exact enorm_eq_zero.mp ((ENNReal.rpow_eq_zero_iff_of_pos he).mp hx)

/-- Normalization of the power of the radius moment (`lem:persistence`). -/
private theorem normalize_moment_power {p α γ M R V d Y : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hV : 0 < V) (hd : 0 < d) (hY : 0 ≤ Y) :
    V ^ (1 - α) * (((R / d) ^ (-p)) * ((M ^ p * V) * Y)) ^ γ / (M ^ p * V) =
      V ^ (γ - α) * R ^ (-p * γ) * d ^ (p * γ) * M ^ (p * (γ - 1)) * Y ^ γ := by
  have hM₀ : 0 < M ^ p := Real.rpow_pos_of_pos hM _
  have hR₀ : 0 < R / d := div_pos hR hd
  rw [Real.mul_rpow (Real.rpow_nonneg hR₀.le _) (by positivity : 0 ≤ (M ^ p * V) * Y),
    Real.mul_rpow (by positivity : 0 ≤ M ^ p * V) hY,
    Real.mul_rpow hM₀.le hV.le, ← Real.rpow_mul hR₀.le, ← Real.rpow_mul hM.le,
    Real.div_rpow hR.le hd.le, neg_mul, Real.rpow_neg hd.le, div_inv_eq_mul,
    ← neg_mul]
  have hVp : V ^ (1 - α) * V ^ γ / V = V ^ (γ - α) := by
    rw [← Real.rpow_add hV]
    have h : V ^ (1 - α + γ) / V ^ (1 : ℝ) = V ^ (γ - α) := by
      rw [← Real.rpow_sub hV]
      congr 1
      ring
    simpa only [Real.rpow_one] using h
  have hMp : M ^ (p * γ) / M ^ p = M ^ (p * (γ - 1)) := by
    rw [← Real.rpow_sub hM]
    congr 1
    ring
  rw [← hVp, ← hMp]
  ring

/-- Converts the normalized coefficient to the intrinsic time ratio (`lem:persistence`). -/
theorem normalize_radius_step {p n M R τ Y : ℝ}
    (hp : 0 < p) (hn : 0 ≤ n) (hM : 0 < M) (hR : 0 < R) (hτ : 0 < τ) (hY : 0 ≤ Y)
    (j : ℕ) :
    let α := n / (n + 2)
    let γ := (n + p) / (n + 2)
    let σ := p / (n + 2)
    let V := (2 * R) ^ n * τ
    V ^ (1 - α) * (((R / (8 * (2 : ℝ)^j)) ^ (-p)) * ((M ^ p * V) * Y)) ^ γ / (M ^ p * V) =
      ((8 : ℝ) ^ (p * γ) * (2 : ℝ) ^ (n * σ)) *
        (((2 : ℝ) ^ (p * γ)) ^ j) * (τ * M ^ (p - 2) / R ^ p) ^ σ * Y ^ γ := by
  dsimp only
  rw [normalize_moment_power hM hR (by positivity) (by positivity) hY]
  have h₁ : (n + p) / (n + 2) - n / (n + 2) = p / (n + 2) := by ring
  have h₂ : n * (p / (n + 2)) + -p * ((n + p) / (n + 2)) = -(p * (p / (n + 2))) := by ring
  have h₃ : p * ((n + p) / (n + 2) - 1) = (p - 2) * (p / (n + 2)) := by
    have hc : n + 2 ≠ 0 := by positivity
    field_simp
    ring
  let γ := (n + p) / (n + 2)
  let σ := p / (n + 2)
  rw [h₁, h₃]
  change ((2 * R) ^ n * τ) ^ σ * R ^ (-p * γ) *
      (8 * (2 : ℝ)^j) ^ (p * γ) * M ^ ((p - 2) * σ) * Y ^ γ = _
  rw [Real.mul_rpow (by positivity : 0 ≤ (2 * R) ^ n) hτ.le,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 * R),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity : 0 ≤ (2 : ℝ)^j),
    show ((2 : ℝ)^j) ^ (p * γ) = ((2 : ℝ) ^ (p * γ))^j by
      simp only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [mul_comm (j : ℝ)],
    Real.div_rpow (by positivity : 0 ≤ τ * M ^ (p - 2)) (by positivity : 0 ≤ R ^ p),
    Real.mul_rpow hτ.le (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le, ← Real.rpow_mul hR.le]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hR.le]
  have hRpow : R ^ (n * σ) * R ^ (-p * γ) = R ^ (-(p * σ)) := by
    rw [← Real.rpow_add hR]
    exact congrArg (fun e : ℝ => R ^ e) h₂
  have hRpow' := hRpow
  simp only [σ, γ, div_eq_mul_inv] at hRpow'
  rw [← hRpow']
  simp only [σ, γ, div_eq_mul_inv]
  ring

/-- Existence of a structural clock for the normalized radius iteration (`lem:persistence`). -/
theorem exists_radius_extinction_clock (p : Exponent) (n : ℕ) (hp : 2 < p.val)
    {C : ℝ} (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (R M τ : ℝ), 0 < R → 0 < M → 0 < τ → τ ≤ κ * M ^ (2 - p.val) * R ^ p.val →
      ∀ F : ℝ → ℝ, (∀ r, 0 ≤ F r) → Monotone F →
      (∀ r, 0 < r → r < R → F r ≤ M ^ p.val * ((2 * R)^n * τ)) →
      (∀ r r', 0 < r' → r' < r → r < R →
        F r' ≤ C * ((2 * R)^n * τ) ^ (1 - (n : ℝ) / ((n : ℝ) + 2)) *
          (((r - r') ^ (-p.val)) * F r) ^ (((n : ℝ) + p.val) / ((n : ℝ) + 2))) →
      F (R/2) = 0 := by
  let α : ℝ := (n : ℝ) / ((n : ℝ) + 2)
  let γ : ℝ := ((n : ℝ) + p.val) / ((n : ℝ) + 2)
  let σ : ℝ := p.val / ((n : ℝ) + 2)
  let B : ℝ := (2 : ℝ) ^ (p.val * γ)
  let K : ℝ := (8 : ℝ) ^ (p.val * γ) * (2 : ℝ) ^ ((n : ℝ) * σ)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn₂ : 0 < (n : ℝ) + 2 := by positivity
  have hγ : 1 < γ := (lt_div_iff₀ hn₂).2 (by linarith)
  have hσ : 0 < σ := div_pos p.pos hn₂
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (mul_pos p.pos (zero_lt_one.trans hγ))
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨κ, hκ, hκbound⟩ :=
    exists_small_clock (γ := γ) (mul_pos hC hK) hB hσ
  refine ⟨κ, hκ, ?_⟩
  intro R M τ hR hM hτ hclock F hF hmono hFbound hGain
  let V := (2 * R)^n * τ
  let N := M ^ p.val * V
  let r : ℕ → ℝ := fun j => R/2 + R / (4 * (2 : ℝ)^j)
  let Y : ℕ → ℝ := fun j => F (r j) / N
  let d := τ * M ^ (p.val - 2) / R ^ p.val
  have hN : 0 < N := by dsimp [N, V]; positivity
  have hcenter (j : ℕ) : R/2 < r j := by
    exact lt_add_of_pos_right _ (by positivity)
  have houter (j : ℕ) : r j < R := by
    have hpow : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    have hfrac : R / (4 * (2 : ℝ)^j) ≤ R/4 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
    dsimp [r]
    linarith only [hR, hfrac]
  have hgap (j : ℕ) : r j - r (j + 1) = R / (8 * (2 : ℝ)^j) := by
    simp only [r, pow_succ]
    have hnz : (2 : ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    ring
  have hshrink (j : ℕ) : r (j+1) < r j :=
    sub_pos.mp (by rw [hgap]; positivity)
  have hY (j : ℕ) : 0 ≤ Y j := div_nonneg (hF _) hN.le
  have hY₀ : Y 0 ≤ 1 :=
    (div_le_iff₀ hN).2 (by
      rw [one_mul]
      exact hFbound _ ((half_pos hR).trans (hcenter 0)) (houter 0))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdin : d ≤ κ := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).2
    have hh := mul_le_mul_of_nonneg_right hclock (Real.rpow_nonneg hM.le (p.val - 2))
    have hcross : M ^ (2 - p.val) * M ^ (p.val - 2) = 1 := by
      rw [← Real.rpow_add hM, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    calc
      _ ≤ (κ * M ^ (2 - p.val) * R ^ p.val) * M ^ (p.val - 2) := hh
      _ = κ * R ^ p.val := by
        calc
          _ = κ * R ^ p.val * (M ^ (2 - p.val) * M ^ (p.val - 2)) := by ring
          _ = _ := by rw [hcross, mul_one]
  have hrec (j : ℕ) : Y (j + 1) ≤ (C * K * d ^ σ) * B ^ j * (Y j) ^ γ := by
    have hg := div_le_div_of_nonneg_right
      (hGain (r j) (r (j+1)) ((half_pos hR).trans (hcenter _)) (hshrink j) (houter j)) hN.le
    have heq : F (r j) = N * Y j := by
      dsimp [Y]
      field_simp
    have hnorm := normalize_radius_step p.pos hn hM hR hτ (hY j) j
    simp only [Real.rpow_natCast] at hnorm
    rw [hgap, heq, mul_assoc C] at hg
    change Y (j+1) ≤ C * (V ^ (1 - α) *
      (((R / (8 * (2 : ℝ)^j)) ^ (-p.val)) * (N * Y j)) ^ γ) / N at hg
    rw [mul_div_assoc, show (V ^ (1 - α) *
      (((R / (8 * (2 : ℝ)^j)) ^ (-p.val)) * (N * Y j)) ^ γ) / N =
        K * B ^ j * d ^ σ * (Y j) ^ γ from hnorm] at hg
    exact hg.trans_eq (by ring)
  have hy := tendsto_zero_of_power_recurrence hB hγ Y hY hY₀ (hκbound d hd hdin) hrec
  have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => N) atTop (𝓝 N)).mul hy
  have hbound : F (R/2) ≤ 0 := by
    apply ge_of_tendsto (show Tendsto (fun j => N * Y j) atTop (𝓝 0) by simpa using hl)
    exact Eventually.of_forall fun j => by
      have h := hmono (hcenter j).le
      simpa only [Y, mul_div_cancel₀ _ hN.ne'] using h
  exact le_antisymm hbound (hF _)

/-- Assembly from the ENNReal gain and the real radius theorem. This lemma
only consumes the gain on one propagationTime window, chosen before applying it (`lem:persistence`). -/
private theorem ae_zero_on_half_ball_of_gain {n : ℕ} (p : Exponent) {C κ : ℝ} (hC : 0 < C)
    (hRadius :
      ∀ (R M τ : ℝ), 0 < R → 0 < M → 0 < τ → τ ≤ κ * M ^ (2 - p.val) * R ^ p.val →
      ∀ F : ℝ → ℝ, (∀ r, 0 ≤ F r) → Monotone F →
      (∀ r, 0 < r → r < R → F r ≤ M ^ p.val * ((2 * R)^n * τ)) →
      (∀ r r', 0 < r' → r' < r → r < R →
        F r' ≤ C * ((2 * R)^n * τ) ^ (1 - (n : ℝ) / ((n : ℝ) + 2)) *
          (((r - r') ^ (-p.val)) * F r) ^ (((n : ℝ) + p.val) / ((n : ℝ) + 2))) →
      F (R/2) = 0)
    (x₀ : Space n) {R M s τ : ℝ} (hR : 0 < R) (hM : 0 < M) (hτ : 0 < τ)
    (hclock : τ ≤ κ * M ^ (2 - p.val) * R ^ p.val)
    (u : Space n × ℝ → ℝ)
    (hMeas : AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s (s+τ))))
    (hBound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s (s+τ)), 0 ≤ u z ∧ u z ≤ M)
    (hGain :
      let F := fun r => ∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall x₀ r) s (s+τ), ‖u z‖ₑ ^ p.val
      ∀ r r', 0 < r' → r' < r → r < R →
        F r' ≤ ENNReal.ofReal C *
          (ENNReal.ofReal ((2 * R)^n * τ)) ^ (1 - (n : ℝ) / ((n : ℝ) + 2)) *
          ((ENNReal.ofReal ((r - r') ^ (-p.val))) * F r) ^ (((n : ℝ) + p.val) / ((n : ℝ) + 2))) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R/2)) s (s+τ)), u z = 0 := by
  let V := (2 * R)^n * τ
  let Q : ℝ → Set (Space n × ℝ) := fun r => spaceTimeCylinder (quantitativePhysicalBall x₀ r) s (s+τ)
  let F : ℝ → ℝ≥0∞ := fun r => ∫⁻ z in Q (min r R), ‖u z‖ₑ ^ p.val
  have hQ : Monotone Q := by
    intro r r' hrr'
    exact Set.prod_mono (fun _ hx => lt_of_lt_of_le hx hrr') subset_rfl
  have hV : 0 < V := by dsimp [V]; positivity
  have hVbound : volume (Q R) ≤ ENNReal.ofReal V := by
    change (volume.prod volume) (quantitativePhysicalBall x₀ R ×ˢ Ioo s (s+τ)) ≤ ENNReal.ofReal V
    rw [Measure.prod_prod, Real.volume_Ioo, add_sub_cancel_left,
      show V = (2 * R)^n * τ from rfl, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (FunctionSpaces.Internal.volume_quantitativePhysicalBall_le x₀ hR) le_rfl
  have hFbound (r : ℝ) : F r ≤ ENNReal.ofReal (M ^ p.val * V) := by
    have hm : volume.restrict (Q (min r R)) ≤ volume.restrict (Q R) :=
      Measure.restrict_mono (hQ (min_le_right _ _)) le_rfl
    calc
      F r ≤ ∫⁻ _ in Q (min r R), (ENNReal.ofReal M) ^ p.val := by
        apply lintegral_mono_ae
        filter_upwards [ae_mono hm hBound] with z hz
        rw [Real.enorm_eq_ofReal hz.1]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hz.2) p.pos.le
      _ ≤ (ENNReal.ofReal M) ^ p.val * ENNReal.ofReal V := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul' le_rfl ((measure_mono (hQ (min_le_right _ _))).trans hVbound)
      _ = _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _),
          ENNReal.ofReal_rpow_of_nonneg hM.le p.pos.le]
  have hFfinite (r : ℝ) : F r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFbound r)
  have hstep (r r' : ℝ) (hr' : 0 < r') (hr'r : r' < r) (hrR : r < R) :
      (F r').toReal ≤ C * V ^ (1 - (n : ℝ) / ((n : ℝ) + 2)) *
        (((r - r') ^ (-p.val)) * (F r).toReal) ^ (((n : ℝ) + p.val) / ((n : ℝ) + 2)) := by
    let α : ℝ := (n : ℝ) / ((n : ℝ) + 2)
    let γ : ℝ := ((n : ℝ) + p.val) / ((n : ℝ) + 2)
    have hα : 0 ≤ 1 - α := by
      have hh : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by linarith))
    have hγ : 0 ≤ γ := div_nonneg (add_nonneg (Nat.cast_nonneg n) p.pos.le) (by positivity)
    have h : F r' ≤ ENNReal.ofReal C * ENNReal.ofReal V ^ (1 - α) *
        (ENNReal.ofReal ((r - r') ^ (-p.val)) * F r) ^ γ := by
      simpa only [F, Q, min_eq_left hrR.le, min_eq_left (hr'r.trans hrR).le] using hGain r r' hr' hr'r hrR
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hγ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFfinite r)))) h
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC.le,
      ENNReal.toReal_ofReal hV.le, ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hr'r.le) _)] using ht
  have hzero := hRadius R M τ hR hM hτ hclock (fun r => (F r).toReal)
    (fun _ => ENNReal.toReal_nonneg)
    (fun _ r' hrr' => ENNReal.toReal_mono (hFfinite r')
      (lintegral_mono_set (hQ (min_le_min_right R hrr'))))
    (fun r _ _ => by
      simpa only [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hM.le _) hV.le)]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFbound r)) hstep
  have hzero' : F (R/2) = 0 := by
    apply (ENNReal.toReal_eq_zero_iff _).1 hzero |>.resolve_right (hFfinite _)
  have hsmall : R/2 ≤ R := by linarith
  have hm : AEStronglyMeasurable u (volume.restrict (Q (R/2))) :=
    hMeas.mono_measure (Measure.restrict_mono (hQ hsmall) le_rfl)
  have hmoment : (∫⁻ z in Q (R/2), ‖u z‖ₑ ^ p.val) = 0 := by
    simpa only [F, min_eq_left hsmall] using hzero'
  filter_upwards [(lintegral_eq_zero_iff' (hm.enorm.pow_const _)).mp hmoment] with z hz
  exact enorm_eq_zero.mp ((ENNReal.rpow_eq_zero_iff_of_pos p.pos).mp hz)

/-- The parabolic gain as an inequality of finite nonnegative moments (`lem:persistence`). -/
private def ParabolicGainAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (C : ℝ) : Prop :=
  ∀ (x₀ : Space n) (R r r' M s T τ : ℝ) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n),
    0 < r' → r' < r → r < R → 0 < τ → s + τ ≤ T →
    IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z ∧ u z ≤ M) →
    (∀ ρ, 0 < ρ → ρ < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ ρ) s T u) →
    let α : ℝ := (n : ℝ) / ((n : ℝ) + 2)
    let γ : ℝ := ((n : ℝ) + p.val) / ((n : ℝ) + 2)
    let V : ℝ≥0∞ := ENNReal.ofReal ((2 * R)^n * τ)
    let F := fun R' => moment p.val (spaceTimeCylinder (quantitativePhysicalBall x₀ R') s (s + τ)) u
    F r' ≤ ENNReal.ofReal C * V ^ (1 - α) *
      (ENNReal.ofReal ((r - r') ^ (-p.val)) * F r) ^ γ

/-- Extinction at the limiting half radius (`lem:persistence`). -/
private def RadiusExtinctionAt (p : Exponent) (n : ℕ) (C κ : ℝ) : Prop :=
  ∀ (R M τ : ℝ), 0 < R → 0 < M → 0 < τ → τ ≤ propagationTime p κ M R →
    ∀ F : ℝ → ℝ, (∀ r, 0 ≤ F r) → Monotone F →
    (∀ r, 0 < r → r < R → F r ≤ M ^ p.val * ((2 * R)^n * τ)) →
    (∀ r r', 0 < r' → r' < r → r < R →
      F r' ≤ C * ((2 * R)^n * τ) ^ (1 - (n : ℝ) / ((n : ℝ) + 2)) *
        (((r - r') ^ (-p.val)) * F r) ^ (((n : ℝ) + p.val) / ((n : ℝ) + 2))) →
    F (R/2) = 0

/-- Bounded finite propagation up to the open intrinsic cutoff (`lem:persistence`). -/
def Internal.FinitePropagationAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (κ : ℝ) : Prop :=
  ∀ (x₀ : Space n) (R M s T : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    0 < R → 0 < M → s < T →
    IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z ∧ u z ≤ M) →
    (∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T u) →
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R/2)) s (min T (s + propagationTime p κ M R))),
      u z = 0

open Equation.LocalEnergy.Weak (HasEnergyOn)
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffPair cutoffPair_mem_zeroTrace cutoffPair_value_ae cutoffPair_gradient_ae)

/-- Every interior spatial slice of the compactly localized Sobolev profile
has the value and gradient needed by the gain in `lem:persistence`. -/
private theorem ae_exists_cutoff_w10p {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {x₀ : Space n} {r R s T c : ℝ} (hrR : r < R) (hcT : c ≤ T)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G)
    {q : Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ quantitativePhysicalBall x₀ r) :
    ∀ᵐ t ∂volume.restrict (Ioo s c), ∃ w : W10pFunction (quantitativePhysicalBall x₀ r) p.q,
      (fun x => q x * u (x,t)) =ᵐ[spatialMeasure (quantitativePhysicalBall x₀ r)] w.toFun ∧
      (fun x => q x • G (x,t) + u (x,t) • smoothSpatialGradient q x)
        =ᵐ[spatialMeasure (quantitativePhysicalBall x₀ r)] fun x => HilbertVec.ofVec (w.grad x) := by
  let D := quantitativePhysicalBall x₀ r
  let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
  have ho : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ r
  have hb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ r
  have hD : closure D ⊆ quantitativePhysicalBall x₀ R := closure_quantitativePhysicalBall_subset hrR
  let W := {ab : ℚ × ℚ // s < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < T}
  let J (w : W) := Ioo (w.val.1 : ℝ) (w.val.2 : ℝ)
  let P (t : ℝ) := ∃ w : W10pFunction D p.q,
      (fun x => q x * u (x,t)) =ᵐ[spatialMeasure D] w.toFun ∧
      (fun x => q x • G (x,t) + u (x,t) • smoothSpatialGradient q x)
        =ᵐ[spatialMeasure D] fun x => HilbertVec.ofVec (w.grad x)
  have hlocal (i : W) : ∀ᵐ t ∂volume.restrict (J i), P t := by
    have hs : closure D ×ˢ Icc (i.val.1 : ℝ) (i.val.2 : ℝ) ⊆ Q := by
      intro z hz
      exact ⟨hD hz.1, i.property.1.trans_le hz.2.1, hz.2.2.trans_lt i.property.2.2⟩
    have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure _ _ i.property.2.1 hs
    obtain ⟨z, _, hzs⟩ := HasEnergyOn.Internal.exists_profile (h := hE) ho hb
    filter_upwards [hzs] with t ht
    obtain ⟨w, hw, hwg⟩ := cutoffPair_mem_zeroTrace (z t) q hq hcq hsq
    refine ⟨w, ?_, ?_⟩
    · apply EventuallyEq.trans _ hw
      filter_upwards [ht.1, cutoffPair_value_ae (z t) q hq hcq] with x hx hx'
      rw [hx', hx]
    · filter_upwards [ht.1, ht.2, cutoffPair_gradient_ae (z t) q hq hcq, hwg] with x hx hxg hgrad hwx
      rw [← hx, ← hxg, ← hgrad]
      exact hwx
  have hP : ∀ᵐ t ∂volume, ∀ i : W, t ∈ J i → P t :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' measurableSet_Ioo).mp (hlocal i)
  filter_upwards [ae_restrict_of_ae hP,
    ae_restrict_mem (μ := volume) (s := Ioo s c) measurableSet_Ioo] with t ht htJ
  obtain ⟨a, hsa, hat⟩ := exists_rat_btwn htJ.1
  obtain ⟨b, htb, hbT⟩ := exists_rat_btwn (htJ.2.trans_le hcT)
  exact ht ⟨(a,b), hsa, hat.trans htb, hbT⟩ ⟨hat,htb⟩

/-- The product gradient of `lem:persistence` is bounded by the energy weight
and cutoff error when the cutoff is raised to `p/2`. -/
private theorem enorm_cutoffGradient_rpow_le {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {e u : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (G Dη : HilbertVec n) :
    ‖e ^ (p.val / 2) • G + (u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ ^ p.val ≤
      ((2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((p.val / 2) ^ p.val))) *
        (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + ‖u‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
  let P := (2 : ℝ≥0∞) ^ (p.val - 1)
  let C := ENNReal.ofReal ((p.val / 2) ^ p.val)
  have e₁ : ‖e‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal he]
    simpa using ENNReal.ofReal_le_ofReal he₁
  have pow_eq (a : ℝ) (ha : 0 ≤ a) : ‖e ^ a‖ₑ = ‖e‖ₑ ^ a := by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg he _), Real.enorm_eq_ofReal he,
      ENNReal.ofReal_rpow_of_nonneg he ha]
  have hmain : ‖e ^ (p.val / 2) • G‖ₑ ^ p.val ≤ ‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val := by
    rw [enorm_smul, pow_eq _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ← ENNReal.rpow_mul]
    exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge e₁
      (le_mul_of_one_le_left p.pos.le (by linarith))) le_rfl
  have herr : ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ ^ p.val ≤
      C * (‖u‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
    have hcoeff : ‖p.val / 2‖ₑ ^ p.val = C := by
      rw [Real.enorm_eq_ofReal (by positivity : 0 ≤ p.val / 2)]
      exact ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ p.val / 2) p.pos.le
    rw [enorm_smul, enorm_mul, enorm_mul, pow_eq _ (by linarith),
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, hcoeff, ← ENNReal.rpow_mul]
    have hpow : ‖e‖ₑ ^ ((p.val / 2 - 1) * p.val) ≤ 1 := by
      rw [← ENNReal.one_rpow ((p.val / 2 - 1) * p.val)]
      exact ENNReal.rpow_le_rpow e₁ (mul_nonneg (by linarith) p.pos.le)
    calc
      _ ≤ ‖u‖ₑ ^ p.val * (C * 1) * ‖Dη‖ₑ ^ p.val :=
        mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow)) le_rfl
      _ = _ := by rw [mul_one]; ac_rfl
  calc
    _ ≤ (‖e ^ (p.val / 2) • G‖ₑ + ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ) ^ p.val :=
      ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le
    _ ≤ P * (‖e ^ (p.val / 2) • G‖ₑ ^ p.val +
        ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ ^ p.val) := by
      simpa only [P, mul_add] using ENNReal.rpow_add_le_mul_rpow_add_rpow
        ‖e ^ (p.val / 2) • G‖ₑ ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ p.one_lt.le
    _ ≤ P * (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + C * (‖u‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val)) :=
      mul_le_mul' le_rfl (add_le_add hmain herr)
    _ ≤ _ := by
      change P * (_ + _) ≤ (P * (1 + C)) * (_ + _)
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [mul_add]
      exact add_le_add (by exact le_mul_of_one_le_left' (le_self_add (a := 1)))
        (mul_le_mul' le_add_self le_rfl)

/-- The weighted zero-bottom estimate gives the exact shrinking-radius
gain of `lem:persistence` by compact localization and parabolic Sobolev. -/
private theorem exists_parabolicGainAt_of_zeroBottomEnergyAt {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {CE : ℝ} (hCE : 0 < CE) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : StructureOperator n}, ZeroBottomEnergyAt p A CE →
      ParabolicGainAt p A C := by
  obtain ⟨Cη, hCη, hcut⟩ := exists_nested_ball_cutoffs
  obtain ⟨CS, hCS, hSobolev⟩ := Regularity.Internal.exists_parabolic_sobolev_all_exponents n hn p
  let α : ℝ := (n : ℝ) / ((n : ℝ) + 2)
  let γ : ℝ := ((n : ℝ) + p.val) / ((n : ℝ) + 2)
  let d : ℝ := p.val / (n : ℝ)
  let B : ℝ := (2 : ℝ) ^ (p.val - 1) * (1 + (p.val / 2) ^ p.val)
  let L : ℝ := (CE + B * (CE + 1)) * Cη ^ p.val
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have heα : 0 < α := div_pos hnR (by positivity)
  have heα' : α < 1 := (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr (by linarith)
  have hd : 0 ≤ d := by positivity
  have heγ : 0 < γ := by positivity
  have hB : 0 < B := by positivity
  have hL : 0 < L := by positivity
  have he : (1 + d) * α = γ := by
    dsimp [d, α, γ]
    field_simp
  refine ⟨CS ^ α * L ^ γ, by positivity, ?_⟩
  intro A hE x₀ R r r' M s T τ u G hr' hr'r hrR hτ hcT hu hBounds htrace
  dsimp only
  let c := s + τ
  let D := quantitativePhysicalBall x₀ r
  let D' := quantitativePhysicalBall x₀ r'
  let Q := fun ρ => spaceTimeCylinder (quantitativePhysicalBall x₀ ρ) s c
  let I := Ioo s c
  let μ := volume.restrict (Q r)
  let μ' := volume.restrict (Q r')
  let F := fun ρ => moment p.val (Q ρ) u
  let X := ENNReal.ofReal ((r - r') ^ (-p.val)) * F r
  let W := ENNReal.ofReal L * X
  have hsub : μ' ≤ μ :=
    Measure.restrict_mono (Set.prod_mono (quantitativePhysicalBall_mono x₀ hr'r.le) subset_rfl) le_rfl
  have hμ : μ = (spatialMeasure D).prod (volume.restrict I) :=
    (Measure.prod_restrict D I).symm
  have hμsub : μ ≤ volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) :=
    Measure.restrict_mono (Set.prod_mono (quantitativePhysicalBall_mono x₀ hrR.le)
      (Ioo_subset_Ioo_right hcT)) le_rfl
  have huM := hu.1.rawEnergy.1.mono_measure hμsub
  have hGM := hu.1.rawEnergy.2.1.mono_measure hμsub
  have hD : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ r
  have hb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ r
  obtain ⟨η, hη, hcη, hsη, hη01, hη₁, hdη⟩ := hcut x₀ hr' hr'r
  have hsmall := hE x₀ R r M s T c u G η (hr'.trans hr'r) hrR (by dsimp [c]; linarith)
    hcT hu hBounds (htrace r (hr'.trans hr'r) hrR) hη hcη hsη hη01
  let q := fun x => η x ^ (p.val / 2)
  obtain ⟨hq, hcq, hsq, hdq⟩ := cutoff_rpow (by linarith : 1 ≤ p.val / 2) hη hcη
  let v : Space n × ℝ → ℝ := fun z => q z.1 * u z
  let K : Space n × ℝ → HilbertVec n := fun z => q z.1 • G z + u z • smoothSpatialGradient q z.1
  let H := essSup (fun t => ∫⁻ x in D, ‖v (x,t)‖ₑ ^ (2 : ℝ)) (volume.restrict I)
  let P := ∫⁻ z, ‖K z‖ₑ ^ p.val ∂μ
  let E := cutoffError p D s c ⟨η, hη⟩ u
  let J := weightedGradientMoment p D s c η G
  have hV : AEStronglyMeasurable v μ := (hq.continuous.comp continuous_fst).aestronglyMeasurable.mul huM
  have hdqc := FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hq
  have hK : AEStronglyMeasurable K μ :=
    ((hq.continuous.comp continuous_fst).aestronglyMeasurable.smul hGM).add
      (huM.smul (hdqc.comp continuous_fst).aestronglyMeasurable)
  have hH : H = essSup (weightedSliceMoment p D η u) (volume.restrict I) := by
    apply congrArg (fun f : ℝ → ℝ≥0∞ => essSup f (volume.restrict I))
    funext t
    apply lintegral_congr
    intro x
    change ‖η x ^ (p.val / 2) * u (x,t)‖ₑ ^ (2 : ℝ) = ‖u (x,t)‖ₑ ^ (2 : ℝ) * ‖η x‖ₑ ^ p.val
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      Real.enorm_eq_ofReal (Real.rpow_nonneg (hη01 x).1 _),
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 (by positivity),
      ← ENNReal.rpow_mul, div_mul_cancel₀ _ (by norm_num),
      ← Real.enorm_eq_ofReal (hη01 x).1, mul_comm]
  have hrealB : ENNReal.ofReal B =
      (2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((p.val / 2) ^ p.val)) := by
    dsimp only [B]
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num)
      (sub_nonneg.mpr p.one_lt.le), ENNReal.ofReal_ofNat, ENNReal.ofReal_add zero_le_one
      (by positivity), ENNReal.ofReal_one]
  have hP : P ≤ ENNReal.ofReal B * (J + E) := by
    let j : Space n × ℝ → ℝ≥0∞ := fun z => ‖η z.1‖ₑ ^ p.val * ‖G z‖ₑ ^ p.val
    let e : Space n × ℝ → ℝ≥0∞ := fun z =>
      ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
    have hj : AEMeasurable j μ := (((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm
      (μ := μ)).pow_const _).mul (hGM.enorm.pow_const _)
    have he' : AEMeasurable e μ := (huM.enorm.pow_const _).mul
      (((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    have h := lintegral_mono (μ := μ) (g := fun z => ENNReal.ofReal B * (j z + e z)) (f := fun z => ‖K z‖ₑ ^ p.val)
      (fun z => by
        dsimp only [K, q, j, e]
        rw [hdq, smul_smul, hrealB]
        exact enorm_cutoffGradient_rpow_le p hp (hη01 z.1).1 (hη01 z.1).2 (G z) _)
    change P ≤ ∫⁻ z, ENNReal.ofReal B * (j + e) z ∂μ at h
    rw [lintegral_const_mul'' _ (hj.add he')] at h
    change P ≤ ENNReal.ofReal B * (∫⁻ z, j z + e z ∂μ) at h
    rw [lintegral_add_left' hj e] at h
    exact h
  have hHi : H ≤ ENNReal.ofReal CE * E := by rw [hH]; exact le_self_add.trans hsmall
  have hJi : J ≤ ENNReal.ofReal CE * E := le_add_self.trans hsmall
  have hErr : E ≤ ENNReal.ofReal (Cη ^ p.val) * X := by
    have hc : ENNReal.ofReal (Cη / (r - r')) ^ p.val =
        ENNReal.ofReal (Cη ^ p.val) * ENNReal.ofReal ((r - r') ^ (-p.val)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) p.pos.le,
        Real.div_rpow hCη.le (sub_nonneg.mpr hr'r.le), Real.rpow_neg (sub_nonneg.mpr hr'r.le),
        div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    change (∫⁻ z, ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ∂μ) ≤ _
    calc
      _ ≤ ∫⁻ z, (ENNReal.ofReal (Cη / (r - r'))) ^ p.val * ‖u z‖ₑ ^ p.val ∂μ := by
        apply lintegral_mono
        intro z
        have hnorm : ‖smoothSpatialGradient η z.1‖ₑ ≤ ENNReal.ofReal (Cη / (r - r')) :=
          (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hdη z.1))
        exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hnorm p.pos.le)).trans_eq (mul_comm _ _)
      _ = _ := by
        rw [lintegral_const_mul'' _ (huM.enorm.pow_const _), hc, mul_assoc]
        rfl
  have hfactor (k : ℝ) (hk : 0 ≤ k) (hle : k ≤ CE + B * (CE + 1)) :
      ENNReal.ofReal k * E ≤ W := by
    calc
      _ ≤ ENNReal.ofReal k * (ENNReal.ofReal (Cη ^ p.val) * X) :=
        mul_le_mul' le_rfl hErr
      _ = ENNReal.ofReal (k * Cη ^ p.val) * X := by
        rw [ENNReal.ofReal_mul hk, mul_assoc]
      _ ≤ W := mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle
        (Real.rpow_nonneg hCη.le _))) le_rfl
  have hH' : H ≤ W := hHi.trans (hfactor CE hCE.le (le_add_of_nonneg_right (by positivity)))
  have hP' : P ≤ W := by
    have hsum : J + E ≤ ENNReal.ofReal (CE + 1) * E := by
      rw [ENNReal.ofReal_add hCE.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      exact add_le_add hJi le_rfl
    apply hP.trans (mul_le_mul' le_rfl hsum) |>.trans
    rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le]
    exact hfactor _ (by positivity) (le_add_of_nonneg_left hCE.le)
  have hFfinite : F r ≠ ⊤ := by
    unfold F moment
    have hbd : ∀ᵐ z ∂μ, ‖u z‖ₑ ^ p.val ≤ (ENNReal.ofReal M) ^ p.val := by
      filter_upwards [ae_mono hμsub hBounds] with z hz
      rw [Real.enorm_eq_ofReal hz.1]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hz.2) p.pos.le
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae hbd)
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top)
      ((hb.prod (Metric.isBounded_Ioo s c)).measure_lt_top.ne)
  have hW : W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFfinite)
  have hslices := ae_exists_cutoff_w10p hrR hcT hu hq hcq (hsq.trans hsη)
  have hs := hSobolev D hD hb (volume.restrict I) (fun t x => v (x,t)) (fun t x => K (x,t))
    hslices (ne_top_of_le_ne_top hW hH')
  have hdK : (∫⁻ t, (∫⁻ x in D, ‖K (x,t)‖ₑ ^ p.val) ∂volume.restrict I) = P := by
    have hm : AEMeasurable (fun z => ‖K z‖ₑ ^ p.val) ((spatialMeasure D).prod (volume.restrict I)) :=
      hμ ▸ hK.enorm.pow_const _
    rw [show P = ∫⁻ z, ‖K z‖ₑ ^ p.val ∂(spatialMeasure D).prod (volume.restrict I) from by
      dsimp only [P]; rw [hμ]]
    exact (lintegral_prod_symm _ hm).symm
  rw [hdK] at hs
  have hvhi : (∫⁻ z, ‖v z‖ₑ ^ (p.val / α) ∂μ) ≤ ENNReal.ofReal CS * W ^ (1 + d) := by
    have heq : p.val / α = p.val * (n + 2) / (n : ℝ) := by dsimp [α]; field_simp
    rw [heq, hμ, lintegral_prod_symm _ (hμ ▸ hV.enorm.pow_const _)]
    refine hs.trans ?_
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hd, ENNReal.rpow_one, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hP') (ENNReal.rpow_le_rpow hH' hd)
  have hvu : ∀ z ∈ Q r', v z = u z := by
    intro z hz
    simp [v, q, hη₁ _ hz.1]
  have hin : moment p.val (Q r') u = ∫⁻ z, ‖v z‖ₑ ^ p.val ∂μ' := by
    apply lintegral_congr_ae
    have ho' := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ r'
    filter_upwards [ae_restrict_mem (ho'.measurableSet.prod measurableSet_Ioo)] with z hz
    rw [hvu z hz]
  have hR : 0 < R := hr'.trans (hr'r.trans hrR)
  have hvol : μ' univ ≤ ENNReal.ofReal ((2 * R)^n * τ) := by
    rw [Measure.restrict_apply_univ]
    change (volume.prod volume) (D' ×ˢ I) ≤ _
    rw [Measure.prod_prod, Real.volume_Ioo, show c - s = τ by dsimp [c]; ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * R)^n)]
    apply mul_le_mul' _ le_rfl
    exact (measure_mono (quantitativePhysicalBall_mono x₀ (hr'r.trans hrR).le)).trans
      (FunctionSpaces.Internal.volume_quantitativePhysicalBall_le x₀ (hr'.trans (hr'r.trans hrR)))
  change moment p.val (Q r') u ≤ ENNReal.ofReal (CS ^ α * L ^ γ) *
    ENNReal.ofReal ((2 * R)^n * τ) ^ (1 - α) * X ^ γ
  rw [hin]
  apply (power_moment_le_higher_moment μ' heα heα' (hV.mono_measure hsub).enorm p.val).trans
  refine (mul_le_mul' (ENNReal.rpow_le_rpow
    ((lintegral_mono' hsub le_rfl).trans hvhi) heα.le)
    (ENNReal.rpow_le_rpow hvol (sub_nonneg.mpr heα'.le))).trans_eq ?_
  have hpow (z : ℝ≥0∞) : (z ^ (1 + d)) ^ α = z ^ γ := by
    rw [← ENNReal.rpow_mul, he]
  have hpowW : W ^ γ = ENNReal.ofReal (L ^ γ) * X ^ γ := by
    change (ENNReal.ofReal L * X) ^ γ = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ heγ.le, ENNReal.ofReal_rpow_of_nonneg hL.le heγ.le]
  have hpowS : (ENNReal.ofReal CS * W ^ (1 + d)) ^ α =
      ENNReal.ofReal (CS ^ α) * W ^ γ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ heα.le, ENNReal.ofReal_rpow_of_nonneg hCS.le heα.le, hpow]
  rw [hpowS, hpowW, ENNReal.ofReal_mul (Real.rpow_nonneg hCS.le _)]
  ac_rfl

/-- The final clock and moment conversion in the bounded form of
`lem:persistence`, given the space-time Sobolev gain. -/
private theorem finitePropagationAt_of_parabolicGainAt {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hRadius : RadiusExtinctionAt p n C κ)
    (hGain : ParabolicGainAt p A C) : Internal.FinitePropagationAt p A κ := by
  intro x₀ R M s T u G hR hM hsT hu hBounds htrace
  let τ := min (T - s) (propagationTime p κ M R)
  have hκM : 0 < propagationTime p κ M R := by
    unfold propagationTime
    positivity
  have hτ : 0 < τ := lt_min (sub_pos.mpr hsT) hκM
  have ht : s + τ = min T (s + propagationTime p κ M R) := by
    rw [add_min, add_sub_cancel]
  have hτT : s + τ ≤ T := ht ▸ min_le_left _ _
  rw [← ht]
  have hm : volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s (s + τ)) ≤
      volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hτT)) le_rfl
  apply ae_zero_on_half_ball_of_gain p hC hRadius x₀ hR hM hτ (min_le_right _ _) u
    (hu.1.rawEnergy.1.mono_measure hm) (ae_mono hm hBounds)
  dsimp only
  intro r r' hr' hr'r hrR
  exact hGain x₀ R r r' M s T τ u G hr' hr'r hrR hτ hτT hu hBounds htrace

/-- Structural parabolic gain for the zero-bottom subsolutions in `lem:persistence`. -/
theorem exists_parabolicGainAt (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R r r' M s T τ : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n),
        0 < r' → r' < r → r < R → 0 < τ → s + τ ≤ T →
        IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z ∧ u z ≤ M) →
        (∀ ρ, 0 < ρ → ρ < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ ρ) s T u) →
        let α : ℝ := (n : ℝ) / ((n : ℝ) + 2)
        let γ : ℝ := ((n : ℝ) + p.val) / ((n : ℝ) + 2)
        let V : ℝ≥0∞ := ENNReal.ofReal ((2 * R)^n * τ)
        let F := fun R' => moment p.val (spaceTimeCylinder (quantitativePhysicalBall x₀ R') s (s + τ)) u
        F r' ≤ ENNReal.ofReal C * V ^ (1 - α) *
          (ENNReal.ofReal ((r - r') ^ (-p.val)) * F r) ^ γ := by
  obtain ⟨CE, hCE, hEnergy⟩ := exists_zeroBottomEnergyAt n hn p hp hν hΛ
  obtain ⟨C, hC, hGain⟩ := exists_parabolicGainAt_of_zeroBottomEnergyAt hn p hp hCE
  exact ⟨C, hC, fun A _ => hGain (hEnergy A)⟩

/-- Uniform bounded finite propagation, the estimate used in
`lem:persistence` and `subsec:coefficient-sufficiency` (forthcoming revision of arXiv:2610.26466). -/
theorem exists_finitePropagationAt (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R M s T : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < M → s < T →
        IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z ∧ u z ≤ M) →
        (∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T u) →
        ∀ᵐ z ∂volume.restrict
            (spaceTimeCylinder (quantitativePhysicalBall x₀ (R/2)) s (min T (s + κ * M ^ (2 - p.val) * R ^ p.val))),
          u z = 0 := by
  obtain ⟨C, hC, hGain⟩ := exists_parabolicGainAt n hn p hp hν hΛ
  obtain ⟨κ, hκ, hRadius⟩ := exists_radius_extinction_clock p n hp hC
  exact ⟨κ, hκ, fun A _ => finitePropagationAt_of_parabolicGainAt hC hκ hRadius (hGain A)⟩

end PParabolic.Coefficient.Propagation
