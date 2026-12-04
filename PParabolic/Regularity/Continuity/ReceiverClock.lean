/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
namespace Wiener.Resolutivity

/-- A fixed receiver height and terminal clock can be expressed in DGV form. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.exists_receiver_clock (p T₀ μ₀ : ℝ) (hp : 2 < p) (hT : 0 < T₀)
    (hμ : 0 < μ₀) :
    ∃ η δ b : ℝ, 0 < η ∧ η < 1 ∧ η < μ₀ ∧ η ≤ μ₀ ∧ 0 < δ ∧ δ < 1 ∧ 1 < b ∧
      b = 2 ∧ δ = T₀ * (η / 2) ^ (p - 2) ∧
      T₀ = b ^ (p - 2) * η ^ (2 - p) * δ ∧
      (∀ M : ℝ, 0 < M → η * M ≤ μ₀ * M) ∧
      ∀ M ρ : ℝ, 0 < M → 0 < ρ →
        T₀ * M ^ (2 - p) * ρ ^ p = b ^ (p - 2) * (η * M) ^ (2 - p) * δ * ρ ^ p := by
  have ha : 0 < p - 2 := by linarith
  let q : ℝ := (1 / (2 * T₀)) ^ (1 / (p - 2))
  have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  let η : ℝ := min (min 1 μ₀) q / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := by
    have h := min_le_left (min 1 μ₀) q
    have h' := min_le_left (1 : ℝ) μ₀
    dsimp [η]
    linarith
  have hημ : η < μ₀ := by
    have h := min_le_left (min 1 μ₀) q
    have h' := min_le_right (1 : ℝ) μ₀
    dsimp [η]
    linarith
  have hηq : η / 2 ≤ q := by
    have h := min_le_right (min (1 : ℝ) μ₀) q
    dsimp [η]
    linarith
  have hqpow : q ^ (p - 2) = 1 / (2 * T₀) := by
    dsimp [q]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * T₀))]
    have he : (1 / (p - 2)) * (p - 2) = 1 := by field_simp
    rw [he, Real.rpow_one]
  have hsmall : T₀ * (η / 2) ^ (p - 2) < 1 := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ η / 2) hηq ha.le
    rw [hqpow] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hT.le
    have he : T₀ * (1 / (2 * T₀)) = 1 / 2 := by field_simp
    rw [he] at hh'
    linarith
  have hid : (2 : ℝ) ^ (p - 2) * η ^ (2 - p) *
      (T₀ * (η / 2) ^ (p - 2)) = T₀ := by
    rw [show 2 - p = -(p - 2) by ring, Real.rpow_neg hη.le,
      Real.div_rpow hη.le (by norm_num : (0:ℝ) ≤ 2)]
    have hηpow : η ^ (p - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hη _)
    have h2pow : (2 : ℝ) ^ (p - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    field_simp
  refine ⟨η, T₀ * (η / 2) ^ (p - 2), 2, hη, hη1, hημ, hημ.le, ?_, hsmall, by norm_num, rfl, rfl, hid.symm, ?_, ?_⟩
  · exact mul_pos hT (Real.rpow_pos_of_pos (by positivity) _)
  · intro M hM
    exact mul_le_mul_of_nonneg_right hημ.le hM.le
  · intro M ρ hM _hρ
    rw [Real.mul_rpow hη.le hM.le]
    calc
      T₀ * M ^ (2 - p) * ρ ^ p =
          (2 ^ (p - 2) * η ^ (2 - p) * (T₀ * (η / 2) ^ (p - 2))) *
            M ^ (2 - p) * ρ ^ p := by rw [hid]
      _ = _ := by ring
end Wiener.Resolutivity
