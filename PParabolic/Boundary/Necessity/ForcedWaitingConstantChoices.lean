/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ForcedWaitingScalarInduction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


public section
noncomputable section
namespace Wiener.Necessity

/-- Choose the number of grouped dyadic strips before choosing the endpoint constant. -/
private theorem grouped_waiting_choose_group (p C₀ : ℝ) (hp : 2 < p) (hC₀ : 0 < C₀) :
    ∃ m : ℕ, 0 < m ∧
      C₀ * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p ≤ 1 / 4 := by
  let δ : ℝ := PParabolic.Capacity.Internal.Necessity.growthDelta p
  let q : ℝ := (2 : ℝ) ^ (-δ)
  have hδ : 0 < δ := by dsimp [δ, PParabolic.Capacity.Internal.Necessity.growthDelta]; positivity
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (4 * C₀) by positivity) hq1
  let m := k + 1
  have hqm : q ^ m ≤ q ^ k := by
    dsimp [m]
    rw [pow_succ]
    nlinarith [pow_nonneg hq0.le k]
  have hpow : ((2 : ℝ) ^ (-(m : ℝ))) ^ δ = q ^ m := by
    dsimp [q]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  rw [hpow]
  have hh : q ^ m < 1 / (4 * C₀) := lt_of_le_of_lt hqm hk
  have ht : C₀ * (q ^ m) < C₀ * (1 / (4 * C₀)) := mul_lt_mul_of_pos_left hh hC₀
  have he : C₀ * (1 / (4 * C₀)) = 1 / 4 := by field_simp
  linarith

/-- A uniform positive source threshold for the grouped short-time condition. -/
private theorem grouped_waiting_choose_smallness (p D c₀ : ℝ)
    (hp : 2 < p) (hD : 0 < D) (hc₀ : 0 < c₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      D * ε ^ (p-2) ≤ c₀ := by
  let α := p-2
  have hα : 0 < α := sub_pos.mpr hp
  let ε₀ := (c₀ / D) ^ (1 / α)
  have hε₀ : 0 < ε₀ := Real.rpow_pos_of_pos (div_pos hc₀ hD) _
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεle
  have hpow := Real.rpow_le_rpow hε hεle hα.le
  have heq : ε₀ ^ α = c₀ / D := by
    dsimp [ε₀]
    rw [← Real.rpow_mul (div_pos hc₀ hD).le]
    have h : (1 / α) * α = 1 := by field_simp
    rw [h, Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_left hpow hD.le
  rw [heq] at hh
  have hc : D * (c₀ / D) = c₀ := by field_simp
  change D * ε ^ α ≤ c₀
  linarith

/-- Source-ordered choices of group length, endpoint constant and source threshold. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.grouped_waiting_source_constants (p C C₀ c₀ : ℝ)
    (hp : 2 < p) (hC : 0 < C) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ (m : ℕ) (K ε₀ : ℝ), 0 < m ∧ 0 < K ∧ 0 < ε₀ ∧
      let θ := (2 : ℝ) ^ (-(m : ℝ))
      C₀ * θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p ≤ 1 / 4 ∧ 2 * C₀ * C ≤ K ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        θ⁻¹ * (K * θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p + C) ^ (p-2) * ε ^ (p-2) ≤ c₀ := by
  obtain ⟨m, hm, hshrink⟩ := Wiener.Necessity.grouped_waiting_choose_group p C₀ hp hC₀
  let θ : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  let K : ℝ := 2 * C₀ * C
  let D : ℝ := θ⁻¹ * (K * θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p + C) ^ (p-2)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨ε₀, hε₀, hsmall⟩ := Wiener.Necessity.grouped_waiting_choose_smallness p D c₀ hp hD hc₀
  refine ⟨m,K,ε₀,hm,hK,hε₀,hshrink,le_rfl,?_⟩
  intro ε hε hεle
  exact hsmall ε hε hεle

/-- The critical exponent cancels the group endpoint scale in the duration estimate. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.grouped_waiting_duration_bound (p A ε S θ T B : ℝ)
    (hp : 2 < p) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hS : 0 < S)
    (hθ : 0 < θ) (hB : 0 ≤ B)
    (hTbound : T ≤ θ⁻¹ * S)
    (hBbound : B ≤ (A * ε) * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) :
    T * B ^ (p-2) ≤ θ⁻¹ * A ^ (p-2) * ε ^ (p-2) := by
  have hα : 0 < p-2 := sub_pos.mpr hp
  have hpow := Real.rpow_le_rpow hB hBbound hα.le
  have hθS : 0 ≤ θ⁻¹ * S := by positivity
  have hbpow : 0 ≤ B ^ (p-2) := Real.rpow_nonneg hB _
  have hscale : (S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) ^ (p-2) = S⁻¹ := by
    rw [← Real.rpow_mul hS.le]
    have he : -PParabolic.Capacity.Internal.Necessity.growthDelta p * (p-2) = -1 := by
      dsimp [PParabolic.Capacity.Internal.Necessity.growthDelta]
      field_simp
    rw [he, Real.rpow_neg_one]
  have hprod : ((A * ε) * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) ^ (p-2) =
      (A ^ (p-2) * ε ^ (p-2)) * S⁻¹ := by
    rw [Real.mul_rpow (mul_nonneg hA hε) (Real.rpow_nonneg hS.le _),
      Real.mul_rpow hA hε, hscale]
  calc
    T * B ^ (p-2) ≤ (θ⁻¹ * S) * B ^ (p-2) :=
      mul_le_mul_of_nonneg_right hTbound hbpow
    _ ≤ (θ⁻¹ * S) * (((A * ε) * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) ^ (p-2)) :=
      mul_le_mul_of_nonneg_left hpow hθS
    _ = θ⁻¹ * A ^ (p-2) * ε ^ (p-2) := by
      rw [hprod]
      have hs : S * S⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
      calc
        θ⁻¹ * S * (A ^ (p-2) * ε ^ (p-2) * S⁻¹) =
            (θ⁻¹ * (A ^ (p-2) * ε ^ (p-2))) * (S * S⁻¹) := by ring
        _ = θ⁻¹ * A ^ (p-2) * ε ^ (p-2) := by rw [hs]; ring

end Wiener.Necessity
