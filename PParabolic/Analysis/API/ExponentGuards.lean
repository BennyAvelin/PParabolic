/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent

/-! Named exponent guards for the energy embedding and the Wiener criteria.

This module depends only on `PParabolic.Analysis.Exponent`, so any library module may use the
guards without import cycles. -/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PParabolic

/-- The exponent range for the parabolic energy embedding in dimension `n`. -/
def IsEnergyExponent (n : ℕ) (p : Exponent) : Prop :=
  2 * (n : ℝ) / ((n : ℝ) + 2) < p.val

/-- The singular or degenerate exponent range of the Wiener criteria. -/
def IsWienerExponent (n : ℕ) (p : Exponent) : Prop :=
  (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val

/-- The energy guard is the raw inequality used by the internal declarations. -/
theorem isEnergyExponent_iff (n : ℕ) (p : Exponent) :
    IsEnergyExponent n p ↔ 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := Iff.rfl

/-- The Wiener guard is the raw disjunction used by the internal declarations. -/
theorem isWienerExponent_iff (n : ℕ) (p : Exponent) :
    IsWienerExponent n p ↔
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Iff.rfl

/-- An ENNReal exponent with real value greater than two lies in the energy range. -/
theorem energy_exponent_of_two_lt {n : ℕ} {q : ℝ≥0∞} (hq : 2 < q.toReal) :
    2 * (n : ℝ) / ((n : ℝ) + 2) < q.toReal := by
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply lt_trans _ hq
  apply (div_lt_iff₀ (by linarith : 0 < (n : ℝ) + 2)).2
  linarith

/-- The old dimension and degenerate-exponent hypotheses imply the energy inequality. -/
theorem old_energy_exponent_bridge {n : ℕ} (_hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
  simpa only [Exponent.q_toReal] using
    (energy_exponent_of_two_lt (n := n) (q := p.q)
      (by simpa only [Exponent.q_toReal] using hp))

/-- The Wiener exponent range provides the threshold and energy bounds used by
finite-horizon source estimates. -/
theorem IsWienerExponent.singular_threshold_and_energy {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) :
    2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ IsEnergyExponent n p := by
  rcases hp with ⟨hpc, hp2⟩ | hp2
  · refine ⟨hpc, ?_⟩
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) := by
      have hden : 0 < (n : ℝ) + 1 := by positivity
      exact div_lt_div_of_pos_left (by positivity) hden (by linarith)
    exact hfrac.trans hpc
  · have hn0 : 0 < (n : ℝ) := by
      exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hfracE : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact ⟨hfrac.trans hp2, hfracE.trans hp2⟩

/-- The Wiener exponent range implies the energy exponent range for the
homogeneous evolution estimates. -/
theorem IsWienerExponent.isEnergyExponent {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) : IsEnergyExponent n p := by
  rcases (isWienerExponent_iff n p).1 hp with ⟨hlo, _hhi⟩ | hhi
  · have hden1 : 0 < (n : ℝ) + 1 := by positivity
    have hden2 : 0 < (n : ℝ) + 2 := by positivity
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ hden2 hden1]
      nlinarith
    exact (isEnergyExponent_iff n p).2 (lt_trans hfrac hlo)
  · exact (isEnergyExponent_iff n p).2
      (old_energy_exponent_bridge hn hhi)

end PParabolic
