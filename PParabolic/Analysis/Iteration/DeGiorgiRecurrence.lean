/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A scalar De Giorgi recurrence forces geometric decay of the sequence; used in the proof of `lem:difference-smoothing`. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PParabolic.Analysis.Internal

/-- A nonnegative sequence with `Y 0 ≤ M` and the De Giorgi recurrence
`Y (j+1) ≤ C 2^(j(1 + n/λ)) / (k_∞ τ^(n/λ)) · Y j ^ (1 + p/λ)`, where `k_∞ = C₀ M^(p/λ) τ^(-n/λ)` and
`2^(n+1) C ≤ C₀`, satisfies `Y j ≤ M 2^(-(n+1) j)`. This is the induction of the De Giorgi iteration in
the proof of `lem:difference-smoothing`. -/
theorem deGiorgi_sequence_le_geometric {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {C C0 M tau : ℝ} (hC : 0 < C) (hC0 : (2:ℝ)^(n+1)*C ≤ C0) (hM : 0 < M) (htau : 0 < tau)
    (Y : ℕ → ℝ) (hY : ∀ j, 0 ≤ Y j) (hY0 : Y 0 ≤ M)
    (hrec : ∀ j : ℕ, Y (j+1) ≤
      C*(2:ℝ)^((j:ℝ)*(1+(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) /
        ((C0*M^(p.val/((n:ℝ)*(p.val-2)+p.val))*tau^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))*tau^((n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) *
        (Y j)^(1+p.val/((n:ℝ)*(p.val-2)+p.val))) :
    ∀ j : ℕ, Y j ≤ M*(2:ℝ)^(-(((n:ℝ)+1)*(j:ℝ))) := by
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let α : ℝ := p.val / lam
  let β : ℝ := (n : ℝ) / lam
  let γ : ℝ := (n : ℝ) + 1
  change ∀ j : ℕ, Y j ≤ M * (2 : ℝ) ^ (-(γ * (j : ℝ)))
  simp only [neg_div] at hrec
  change (∀ j : ℕ, Y (j + 1) ≤
    C * (2 : ℝ) ^ ((j : ℝ) * (1 + β)) / ((C0 * M ^ α * tau ^ (-β)) * tau ^ β) *
      (Y j) ^ (1 + α)) at hrec
  have hp_pos : 0 < p.val := lt_trans (by norm_num) hp
  have hlam : 0 < lam :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp.le)) hp_pos
  have hα : 0 < α := div_pos hp_pos hlam
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg n) hlam.le
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (by positivity) hC0
  have hdenom : (C0 * M ^ α * tau ^ (-β)) * tau ^ β = C0 * M ^ α := by
    rw [mul_assoc, ← Real.rpow_add htau, neg_add_cancel, Real.rpow_zero, mul_one]
  have hscale : C / C0 ≤ (2 : ℝ) ^ (-γ) := by
    have hγ_cast : ((n + 1 : ℕ) : ℝ) = γ := Nat.cast_succ n
    rw [← hγ_cast, Real.rpow_neg htwo.le, Real.rpow_natCast,
      inv_eq_one_div, div_le_div_iff₀ hC0_pos (by positivity)]
    simpa only [mul_one, mul_comm] using hC0
  have hmass : M ^ (1 + α) = M * M ^ α := by
    rw [Real.rpow_add hM, Real.rpow_one]
  have hexponent : 1 + β - γ * α = -β := by
    dsimp [α, β, γ]
    field_simp [hlam.ne']
    dsimp [lam]
    ring
  intro j
  induction j with
  | zero => simpa only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one] using hY0
  | succ j ih =>
    have hpowers :
        (2 : ℝ) ^ ((j : ℝ) * (1 + β)) * (2 : ℝ) ^ (-(γ * (j : ℝ)) * (1 + α)) =
          (2 : ℝ) ^ (-(γ * (j : ℝ))) * (2 : ℝ) ^ (-((j : ℝ) * β)) := by
      rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
      congr 1
      calc
        (j : ℝ) * (1 + β) + -(γ * (j : ℝ)) * (1 + α) =
            -(γ * (j : ℝ)) + (j : ℝ) * (1 + β - γ * α) := by ring
        _ = _ := by rw [hexponent, mul_neg]
    calc
      Y (j + 1) ≤
          C * (2 : ℝ) ^ ((j : ℝ) * (1 + β)) / (C0 * M ^ α) *
            (M * (2 : ℝ) ^ (-(γ * (j : ℝ)))) ^ (1 + α) := by
        rw [← hdenom]
        exact (hrec j).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hY j) ih (by positivity)) (by positivity))
      _ = C / C0 * M * (2 : ℝ) ^ (-(γ * (j : ℝ))) * (2 : ℝ) ^ (-((j : ℝ) * β)) := by
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg htwo.le _), hmass, ← Real.rpow_mul htwo.le]
        calc
          _ = C / C0 * M *
                ((2 : ℝ) ^ ((j : ℝ) * (1 + β)) * (2 : ℝ) ^ (-(γ * (j : ℝ)) * (1 + α))) := by
            field_simp [hC0_pos.ne', (Real.rpow_pos_of_pos hM _).ne']
          _ = _ := by simp only [hpowers, mul_assoc]
      _ ≤ C / C0 * M * (2 : ℝ) ^ (-(γ * (j : ℝ))) :=
        mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg j) hβ)))
      _ ≤ (2 : ℝ) ^ (-γ) * (M * (2 : ℝ) ^ (-(γ * (j : ℝ)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = M * (2 : ℝ) ^ (-(γ * ((j + 1 : ℕ) : ℝ))) := by
        rw [mul_left_comm, ← Real.rpow_add htwo, Nat.cast_succ]
        congr 2
        ring

end PParabolic.Analysis.Internal
