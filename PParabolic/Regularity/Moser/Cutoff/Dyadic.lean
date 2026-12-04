/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Cutoff.Cylinders
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! The source decreasing dyadic radii and geometric cutoff bounds. -/

@[expose] public section
noncomputable section
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius (σ ρ : ℝ) (j : ℕ) : ℝ := σ + (ρ - σ) / (2 : ℝ) ^ j

private theorem dyadicRadius_zero (σ ρ : ℝ) : PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ 0 = ρ := by
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius]
  ring

private theorem dyadicRadius_gap (σ ρ : ℝ) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j - PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ (j + 1) = (ρ - σ) / (2 : ℝ) ^ (j + 1) := by
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius]
  rw [pow_succ]
  field_simp
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_dyadicRadius {σ ρ : ℝ} (hσρ : σ < ρ) (j : ℕ) : σ < PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j :=
  lt_add_of_pos_right σ (div_pos (sub_pos.mpr hσρ) (by positivity))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_le {σ ρ : ℝ} (hσρ : σ ≤ ρ) (j : ℕ) : PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j ≤ ρ := by
  have hg := div_le_self (sub_nonneg.mpr hσρ) (one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 2))
  change σ + (ρ - σ) / (2 : ℝ) ^ j ≤ ρ
  linarith only [hg]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_succ_lt {σ ρ : ℝ} (hσρ : σ < ρ) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ (j + 1) < PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j := by
  have h := div_pos (sub_pos.mpr hσρ) (show 0 < (2 : ℝ) ^ (j + 1) by positivity)
  rw [← Wiener.LocalEnergy.Moser.dyadicRadius_gap] at h
  exact sub_pos.mp h

private theorem dyadic_gap_power {σ ρ : ℝ} (hσρ : σ < ρ) (p C : ℝ) (j : ℕ) :
    C / (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j - PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ (j + 1)) ^ p =
      (C * (2 : ℝ) ^ p) * ((2 : ℝ) ^ p) ^ j / (ρ - σ) ^ p := by
  rw [dyadicRadius_gap, Real.div_rpow (sub_nonneg.mpr hσρ.le) (by positivity),
    div_div_eq_mul_div]
  have heq : ((2 : ℝ) ^ (j + 1)) ^ p = ((2 : ℝ) ^ p) ^ (j + 1) := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
      Real.rpow_mul_natCast (by norm_num)]
  rw [heq, pow_succ]
  ring

private theorem exists_degenerateCutoff_dyadic_bound (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (σ ρ : ℝ), 0 ≤ σ → σ < ρ → ρ ≤ 1 →
      ∀ (j : ℕ) (y : PParabolic.Space n × ℝ),
      1 + ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ (j + 1)) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j)) y‖ ^ p.val +
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ (j + 1)) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j)) y| ≤
        C * ((2 : ℝ) ^ p.val) ^ j / (ρ - σ) ^ p.val := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_degenerateCutoff_bound p
  refine ⟨C * (2 : ℝ) ^ p.val, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro n σ ρ hσ hσρ hρ j y
  have h := hbound n (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ (j + 1)) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius σ ρ j)
    (hσ.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_dyadicRadius hσρ _).le) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_succ_lt hσρ _)
    ((PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_le hσρ.le _).trans hρ) y
  rwa [dyadic_gap_power hσρ] at h

private theorem exists_singularCutoff_dyadic_bound (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ρ σ : ℝ), 0 ≤ ρ → ρ < σ → σ ≤ 1 →
      ∀ (j : ℕ) (y : PParabolic.Space n × ℝ),
      1 + ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius ρ σ (j + 1)) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius ρ σ j)) y‖ ^ p.val +
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius ρ σ (j + 1)) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius ρ σ j)) y| ≤
        C * ((2 : ℝ) ^ p.val) ^ j / (σ - ρ) ^ p.val := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_singularCutoff_bound p
  refine ⟨C * (2 : ℝ) ^ p.val, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro n ρ σ hρ hρσ hσ j y
  have h := hbound n (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius ρ σ (j + 1)) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius ρ σ j)
    (hρ.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_dyadicRadius hρσ _).le) (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_succ_lt hρσ _)
    ((PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_le hρσ.le _).trans hσ) y
  rwa [dyadic_gap_power hρσ] at h

end Wiener.LocalEnergy.Moser
