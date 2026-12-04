/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Regularity.Moser.Iteration.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Literal exponents of the singular L2 Moser iteration. -/

@[expose] public section
noncomputable section

namespace Wiener.LocalEnergy.Moser.Singular

/-- The source singular scaling parameter. -/
def _root_.PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda (n : ℕ) (p : ℝ) : ℝ := ((n : ℝ) + 1) * p - 2 * n
/-- The literal power of the initial square integral. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta (n : ℕ) (p : ℝ) : ℝ := p / (p + PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p)
/-- The exact source exponent of the radius gap. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gapExponent (n : ℕ) (p : ℝ) : ℝ := p * (n + p) / (p + PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p)
/-- The parabolic Sobolev exponent multiplier. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi (n : ℕ) (p : ℝ) : ℝ := 1 + p / n
/-- The fixed point of the source affine exponent recursion. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar (n : ℕ) (p : ℝ) : ℝ := n * (2-p) / p
/-- The power used in the zero-trace Sobolev function. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma (p m : ℝ) : ℝ := (m+p-2)/p

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos {n : ℕ} {p : ℝ} (hp : 2 * (n : ℝ) / (n + 1) < p) :
    0 < PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p := by
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have h := (div_lt_iff₀ hd).mp hp
  dsimp only [PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda]
  linarith only [h]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.p_lt_dimension {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p < 2) :
    p < (n : ℝ) := hp.trans_le (by exact_mod_cast hn)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi_gt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    1 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  exact lt_add_of_pos_right 1 (div_pos hp hn0)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar_lt_one {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp : 2 * (n : ℝ) / (n + 1) < p) : PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p < 1 := by
  have hl := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hp
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar]
  apply (div_lt_iff₀ hp0).mpr
  dsimp only [PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda] at hl
  linarith only [hl]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta_eq_inv {n : ℕ} {p : ℝ} (hp : p ≠ 0) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p = (2-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p)⁻¹ := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta, PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar, PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda]
  have heq : p + (((n : ℝ)+1)*p-2*n) = p*(2-(n*(2-p)/p)) := by field_simp; ring
  rw [heq, ← div_div, div_self hp, one_div]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos {p m : ℝ} (hp : 0 < p) (hm : 2 ≤ m) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m :=
  div_pos (by linarith only [hp, hm]) hp

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_le {p m : ℝ} (hp : 1 < p) (hm : 2 ≤ m) : PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m ≤ m := by
  apply (div_le_iff₀ (zero_lt_one.trans hp)).mpr
  nlinarith only [hp, hm]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_identity {p m : ℝ} (hp : p ≠ 0) :
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m - 1) * p = m-2 := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma]
  field_simp
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.sobolev_time_power_ge {p m : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hm : 2 ≤ m) :
    p ≤ m / PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m := by
  apply (le_div_iff₀ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos hp hm)).mpr
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma]
  rw [mul_div_cancel₀ _ hp.ne']
  linarith only [hp2]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.step_exponent_identity {n : ℕ} {p m : ℝ} (hn : (n : ℝ) ≠ 0)
    (hp : p ≠ 0) (hg : PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m ≠ 0) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m * (p + (m / PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m) * (p / n)) = PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p * m + p - 2 := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi]
  field_simp
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma]
  field_simp
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.affine_increment {n : ℕ} {p : ℝ} (hn : (n : ℝ) ≠ 0) (hp : p ≠ 0) :
    (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p)*PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p = p-2 := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi, PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar]
  field_simp
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exact_gap_coefficient {n : ℕ} {p : ℝ} (hn : (n : ℝ) ≠ 0)
    (hp : p ≠ 0) (hden : p + PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p ≠ 0) :
    p * PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p / ((2-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p)*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p-1)) = PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gapExponent n p := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi, PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar, PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gapExponent, PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda]
  have hd : p * 2 + p * n - n * 2 ≠ 0 := by
    convert hden using 1
    dsimp only [PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda]
    ring
  field_simp [hp, hn, hd]
  ring

end Wiener.LocalEnergy.Moser.Singular
