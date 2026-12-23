/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Singular.Definitions
import PParabolic.Boundary.Necessity.SequenceRegularizationSource

/-! The comparison scales and geometric convolution for the singular iteration. -/

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped BigOperators Topology
open PParabolic.Capacity.Necessity
  (dyadicTime intrinsicRadius_pos regularizationAlpha regularizationGamma regularizedSequence)
open PParabolic.Capacity.Internal.Necessity
  (dyadicTime_pos dyadicTime_predecessor lambda_pos
    regularizedWiderRadius regularizedIntrinsicQ regularized_wider_scale regularized_dominates_d)
open PParabolic.Boundary.Necessity (iterationTime)
open PParabolic.Boundary.Internal.Necessity (iterationInterval iteration_time_identities)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- The comparison radius, clock, and interval (`s:iteration-scales`). -/
theorem iteration_scales (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (b : ℤ → ℝ)
    (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j) :
    ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      let r := fun j : ℤ => Capacity.Necessity.intrinsicRadius p.val (b j) j
      r j ^ p.val = b j ^ (p.val - 2) * dyadicTime j ∧
        iterationTime j = -2 * dyadicTime j ∧
        iterationInterval j = Ioo (iterationTime (j - 1)) (iterationTime j) := by
  intro j hj
  exact ⟨Capacity.Internal.Necessity.intrinsicRadius_power p.val (b j) j p.pos (hb j hj),
    (iteration_time_identities j).2.1, rfl⟩

set_option linter.unusedVariables false in
/-- The geometric convolution in paper indices (`s:regularized-b`). -/
theorem regularized_tail_formula (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (K : ℝ) (hK : 0 < K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i) :
    ∀ j : ℤ, (N : ℤ) - 1 ≤ j → regularizedTail p N K d j =
      K * ∑' i : ℕ, regularizationAlpha p.val ^ (j - ((N : ℤ) + (i : ℤ))).natAbs * d i := by
  intro j hj
  unfold regularizedTail Capacity.Necessity.regularizedSequence
    Capacity.Internal.Necessity.regularizationKernel
  apply congrArg (K * ·)
  apply tsum_congr
  intro i
  have hshift : j - ((N : ℤ) - 1) - ((i : ℤ) + 1) = j - ((N : ℤ) + (i : ℤ)) := by
    omega
  rw [hshift]

set_option linter.unusedVariables false in
/-- The two-sided geometric bounds and decay of the comparison radii (`s:R-ratio`). -/
theorem iteration_radius_ratio (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (b : ℤ → ℝ)
    (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hbr : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      regularizationAlpha p.val * b j ≤ b (j + 1) ∧
        b (j + 1) ≤ (regularizationAlpha p.val)⁻¹ * b j) :
    let r := fun j : ℤ => Capacity.Necessity.intrinsicRadius p.val (b j) j
    (∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      (2 : ℝ) ^ (-3 / (2 * p.val)) ≤ r (j + 1) / r j ∧
        r (j + 1) / r j ≤ (2 : ℝ) ^ (-1 / (2 * p.val))) ∧
      (2 : ℝ) ^ (-1 / (2 * p.val)) < 1 ∧
      Tendsto (fun k : ℕ => r ((N : ℤ) - 1 + (k : ℤ))) atTop (𝓝 0) := by
  let a : ℤ := (N : ℤ) - 1
  have hnext (k : ℕ) : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by omega
  obtain ⟨_, hbounds, hlt, hlim, _⟩ :=
    Boundary.Internal.Necessity.intrinsic_iteration_geometry_shift a p.val p.pos hp₂
      (fun k : ℕ => b (a + (k : ℤ))) (fun k => hb _ (by dsimp [a]; omega))
      (fun k => by
        simpa only [hnext, regularizationAlpha] using hbr (a + (k : ℤ)) (by dsimp [a]; omega))
  intro r
  refine ⟨?_, hlt, hlim⟩
  intro j hj
  let k := (j - a).toNat
  have hk : a + (k : ℤ) = j := by dsimp [k, a]; omega
  simpa only [hnext, ← add_assoc, hk, r] using hbounds k

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, positive regularized levels give
cancellation of the preceding intrinsic mass and time scales (`s:mass-scale-cancel`). -/
theorem mass_scale_cancel (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (b : ℤ → ℝ)
    (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j) :
    ∀ j : ℤ, (N : ℤ) ≤ j →
      let r := fun j : ℤ => Capacity.Necessity.intrinsicRadius p.val (b j) j
      let lambda := (n : ℝ) * (p.val - 2) + p.val
      (b (j - 1) * r (j - 1) ^ n) ^ (p.val / lambda) *
        (2 * dyadicTime j) ^ (-(n : ℝ) / lambda) = b (j - 1) := by
  intro j hj r lambda
  have hprev : (N : ℤ) - 1 ≤ j - 1 := by omega
  let m := b (j - 1)
  let R := r (j - 1)
  let s := dyadicTime (j - 1)
  have hm : 0 < m := hb _ hprev
  have hs : 0 < s := dyadicTime_pos _
  have hR : 0 < R := intrinsicRadius_pos p.val m _ hm
  have hlambda : 0 < lambda := by
    simpa only [lambda, add_comm] using
      lambda_pos n p.val hn (hp.singular_threshold_and_energy hn p).1
  have hscale : R ^ p.val = m ^ (p.val - 2) * s :=
    (iteration_scales hn p hp hp₂ N b hb (j - 1) hprev).1
  have hlog := congrArg Real.log hscale
  rw [Real.log_rpow hR, Real.log_mul (by positivity) hs.ne', Real.log_rpow hm] at hlog
  have hscaled : p.val * Real.log R - Real.log s = (p.val - 2) * Real.log m :=
    sub_eq_of_eq_add hlog
  rw [dyadicTime_predecessor]
  change (m * R ^ n) ^ (p.val / lambda) * s ^ (-(n : ℝ) / lambda) = m
  have hprod : 0 < (m * R ^ n) ^ (p.val / lambda) * s ^ (-(n : ℝ) / lambda) := by
    positivity
  apply Real.log_injOn_pos hprod hm
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (mul_pos hm (pow_pos hR n)), Real.log_mul hm.ne' (pow_pos hR n).ne',
    Real.log_pow, Real.log_rpow hs]
  calc
    _ = (p.val * Real.log m + (n : ℝ) * (p.val * Real.log R - Real.log s)) / lambda := by
      ring
    _ = Real.log m := by
      rw [hscaled, div_eq_iff hlambda.ne']
      dsimp only [lambda]
      ring

private theorem exists_pos_of_pos_tsum (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdpos : 0 < ∑' i, d i) : ∃ i, 0 < d i := by
  by_contra! h
  have hz : d = 0 := funext fun i => le_antisymm (h i) (hd i)
  simp [hz] at hdpos

private theorem regularized_tail_offset (p : Exponent) (N : ℕ) (K : ℝ) (d : ℕ → ℝ)
    (k : ℕ) :
    regularizedTail p N K d ((N : ℤ) - 1 + (k : ℤ)) =
      regularizedSequence (regularizationAlpha p.val) K d k := by
  unfold regularizedTail
  rw [add_sub_cancel_left]

set_option linter.unusedVariables false in
/-- Positivity and adjacent ratio bounds for the regularized increments
(forthcoming revision of arXiv:2610.26466, `s:regularize-sequence`). -/
theorem regularized_tail_ratios (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (K : ℝ) (hK : 0 < K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i) :
    let b := regularizedTail p N K d
    ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      0 < b j ∧ regularizationAlpha p.val * b j ≤ b (j + 1) ∧
        b (j + 1) ≤ (regularizationAlpha p.val)⁻¹ * b j := by
  obtain ⟨_, hpos, hratio⟩ :=
    Boundary.Internal.Necessity.source_regularization_ratio p.val K hp₂ hK d hd hds
      (exists_pos_of_pos_tsum d hd hdpos)
  intro b j hj
  let k := (j - ((N : ℤ) - 1)).toNat
  have hk : (k : ℤ) = j - ((N : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
  have hnext : j - ((N : ℤ) - 1) + 1 = j + 1 - ((N : ℤ) - 1) := by omega
  simpa only [hk, hnext, b, regularizedTail] using And.intro (hpos k) (hratio k)

set_option linter.unusedVariables false in
/-- The geometric summation bound for the regularized increments (`s:b-sum`). -/
theorem regularized_tail_sum (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (K : ℝ) (hK : 0 < K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i) :
    let b := regularizedTail p N K d
    Summable (fun k : ℕ => b ((N : ℤ) - 1 + (k : ℤ))) ∧
      (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) ≤
        K * ((1 + regularizationAlpha p.val) / (1 - regularizationAlpha p.val)) *
          ∑' i, d i := by
  obtain ⟨_, hsum, _, hbound⟩ :=
    Boundary.Internal.Necessity.source_regularization_sum p.val K hp₂ hK d hd hds
  intro b
  simpa only [b, regularized_tail_offset] using And.intro hsum hbound

set_option linter.unusedVariables false in
/-- The wider radius and its dominating intrinsic increment (`s:wide-radius`). -/
theorem regularized_tail_wide_radius (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (K : ℝ) (hK : 0 < K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i) :
    let b := regularizedTail p N K d
    let w := regularizedWiderRadius ((N : ℤ) - 1) p.val K d
    let q := regularizedIntrinsicQ ((N : ℤ) - 1) p.val K d
    (∀ i : ℕ,
      w i = 2 * Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + (i : ℤ)))
        ((N : ℤ) - 1 + (i : ℤ)) ∧
        q i = (dyadicTime ((N : ℤ) + (i : ℤ)) / (w i) ^ p.val) ^ (1 / (2 - p.val)) ∧
        q i = regularizationGamma p.val * b ((N : ℤ) - 1 + (i : ℤ))) ∧
      (2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K →
        ∀ i : ℕ, 2 * d i ≤ q i) := by
  intro b w q
  have hne := exists_pos_of_pos_tsum d hd hdpos
  have hscale (i : ℕ) : q i = regularizationGamma p.val * b ((N : ℤ) - 1 + (i : ℤ)) := by
    simpa only [b, regularized_tail_offset] using
      (regularized_wider_scale ((N : ℤ) - 1) p.val K p.pos hp₂ hK d hd hds hne i).2
  refine ⟨fun i => ⟨?_, ?_, hscale i⟩, ?_⟩
  · simp only [w, b, regularizedWiderRadius, regularized_tail_offset]
  · have hclock : (N : ℤ) - 1 + ((i : ℤ) + 1) = (N : ℤ) + (i : ℤ) := by omega
    simp only [q, w, regularizedIntrinsicQ, hclock]
  · intro hlarge i
    by_cases hi : 0 < d i
    · exact (regularized_dominates_d _ p.val K p.pos hp₂ hK hlarge d hd hds i hi).2.2.2
    · have hzero : d i = 0 := le_antisymm (le_of_not_gt hi) (hd i)
      rw [hzero, mul_zero, hscale i]
      have hbpos := (regularized_tail_ratios hn p hp hp₂ N K hK d hd hds hdpos
        ((N : ℤ) - 1 + (i : ℤ)) (by omega)).1
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hbpos.le

/-- Positivity, summability, and the wider trial data. -/
theorem regularize_sequence (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (N : ℕ) (K : ℝ) (hK : 0 < K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i) :
    let b := regularizedTail p N K d
    let w := regularizedWiderRadius ((N : ℤ) - 1) p.val K d
    let q := regularizedIntrinsicQ ((N : ℤ) - 1) p.val K d
    (∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      0 < b j ∧ regularizationAlpha p.val * b j ≤ b (j + 1) ∧
        b (j + 1) ≤ (regularizationAlpha p.val)⁻¹ * b j) ∧
      (Summable (fun k : ℕ => b ((N : ℤ) - 1 + (k : ℤ))) ∧
        (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) ≤
          K * ((1 + regularizationAlpha p.val) / (1 - regularizationAlpha p.val)) *
            ∑' i, d i) ∧
      ((∀ i : ℕ,
        w i = 2 * Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + (i : ℤ)))
          ((N : ℤ) - 1 + (i : ℤ)) ∧
          q i = (dyadicTime ((N : ℤ) + (i : ℤ)) / (w i) ^ p.val) ^ (1 / (2 - p.val)) ∧
          q i = regularizationGamma p.val * b ((N : ℤ) - 1 + (i : ℤ))) ∧
        (2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K →
          ∀ i : ℕ, 2 * d i ≤ q i)) := by
  exact ⟨regularized_tail_ratios hn p hp hp₂ N K hK d hd hds hdpos,
    regularized_tail_sum hn p hp hp₂ N K hK d hd hds hdpos,
    regularized_tail_wide_radius hn p hp hp₂ N K hK d hd hds hdpos⟩

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, choose a positive budget threshold ε
with `regularizationGamma p.val * K * ε < 1`. -/
theorem exists_small_budget (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K) :
    ∃ ε > (0 : ℝ), regularizationGamma p.val * K * ε < 1 := by
  have hγ : 0 < regularizationGamma p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hγK := mul_pos hγ hK
  refine ⟨(1 / 2) / (regularizationGamma p.val * K), div_pos (by norm_num) hγK, ?_⟩
  rw [mul_comm (regularizationGamma p.val * K), div_mul_cancel₀ _ hγK.ne']
  norm_num

end PParabolic.Coefficient.Internal
