/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Cutoff.Interior
public import PParabolic.Regularity.Moser.Cutoff.Bounds
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Actual cutoffs for the literal degenerate and singular Moser cylinders. -/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff {n : ℕ} (σ ρ : ℝ) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff (1 + σ) (1 + ρ) ((1 - ρ) / 2) ((1 - σ) / 2)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff {n : ℕ} (ρ σ : ℝ) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff ρ σ (1 - σ) (1 - ρ)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_degenerateCutoff (n : ℕ) (σ ρ : ℝ) :
    ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff (n := n) σ ρ) := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spaceTimeCutoff ..

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_singularCutoff (n : ℕ) (ρ σ : ℝ) :
    ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff (n := n) ρ σ) := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spaceTimeCutoff ..

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_bounds {n : ℕ} (σ ρ : ℝ) (y : PParabolic.Space n × ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff σ ρ y ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff σ ρ y ≤ 1 :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bounds ..

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff_bounds {n : ℕ} (ρ σ : ℝ) (y : PParabolic.Space n × ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff ρ σ y ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff ρ σ y ≤ 1 :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bounds ..

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_one {n : ℕ} {σ ρ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder σ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff σ ρ y = 1 := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_one (by linarith only [hσ]) (by linarith only [hσρ])
    (by linarith only [hσρ]) (le_of_lt hy.1) hy.2.1.le

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff_one {n : ℕ} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder ρ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff ρ σ y = 1 :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_one hρ hρσ (by linarith only [hρσ]) (le_of_lt hy.1) hy.2.1.le

/-- Includes top time one: these cutoffs have no terminal vanishing. -/
private theorem degenerateCutoff_one_at_top {n : ℕ} {σ ρ : ℝ} (hσ : 0 ≤ σ)
    (hσρ : σ < ρ) {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall (1 + σ)) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff σ ρ (x, 1) = 1 := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_one (by linarith only [hσ]) (by linarith only [hσρ])
    (by linarith only [hσρ]) (le_of_lt hx) (by linarith only [hσ])

private theorem singularCutoff_one_at_top {n : ℕ} {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ) {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall ρ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff ρ σ (x, 1) = 1 :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_one hρ hρσ (by linarith only [hρσ]) (le_of_lt hx)
    (by linarith only [hρ])

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_degenerateCutoff_bound (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (σ ρ : ℝ), 0 ≤ σ → σ < ρ → ρ ≤ 1 →
      ∀ y : PParabolic.Space n × ℝ,
      1 + ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff σ ρ) y‖ ^ p.val +
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff σ ρ) y| ≤ C / (ρ - σ) ^ p.val := by
  obtain ⟨K, hK0, hK⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  refine ⟨1 + (8 * K) ^ p.val + 4 * K, ?_, ?_⟩
  · positivity
  · intro n σ ρ hσ hσρ hρ y
    apply PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoff_power_gap_bound p.one_lt.le hK0 (sub_pos.mpr hσρ)
      (by linarith only [hσ, hρ]) (norm_nonneg _)
    · change ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff (1 + σ) (1 + ρ) ((1 - ρ) / 2) ((1 - σ) / 2)) y‖ ≤ _
      have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_testSpatialGradient_spaceTimeCutoff_le hK0 hK
        (show 0 ≤ 1 + σ by linarith only [hσ])
        (show 1 + σ < 1 + ρ by linarith only [hσρ])
        (a := (1 - ρ) / 2) (b := (1 - σ) / 2) y
      simpa only [show 1 + ρ - (1 + σ) = ρ - σ by ring] using h
    · have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_testTimeDerivative_spaceTimeCutoff_le hK
        (show (1 - ρ) / 2 < (1 - σ) / 2 by linarith only [hσρ])
        (r := 1 + σ) (R := 1 + ρ) y
      have heq : 2 * K / ((1 - σ) / 2 - (1 - ρ) / 2) = 4 * K / (ρ - σ) := by
        rw [show (1 - σ) / 2 - (1 - ρ) / 2 = (ρ - σ) / 2 by ring]
        field_simp
        ring
      exact h.trans heq.le

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_singularCutoff_bound (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ρ σ : ℝ), 0 ≤ ρ → ρ < σ → σ ≤ 1 →
      ∀ y : PParabolic.Space n × ℝ,
      1 + ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff ρ σ) y‖ ^ p.val +
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff ρ σ) y| ≤ C / (σ - ρ) ^ p.val := by
  obtain ⟨K, hK0, hK⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  refine ⟨1 + (8 * K) ^ p.val + 4 * K, ?_, ?_⟩
  · positivity
  · intro n ρ σ hρ hρσ hσ y
    apply PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoff_power_gap_bound p.one_lt.le hK0 (sub_pos.mpr hρσ)
      (by linarith only [hρ, hσ]) (norm_nonneg _)
    · exact PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_testSpatialGradient_spaceTimeCutoff_le hK0 hK hρ hρσ y
    · have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_testTimeDerivative_spaceTimeCutoff_le hK
        (show 1 - σ < 1 - ρ by linarith only [hρσ]) (r := ρ) (R := σ) y
      rw [show 1 - ρ - (1 - σ) = σ - ρ by ring] at h
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [hK0])
        (sub_nonneg.mpr hρσ.le))

end Wiener.LocalEnergy.Moser
