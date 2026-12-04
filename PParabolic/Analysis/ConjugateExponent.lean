/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import Mathlib.Data.Real.ConjExponents


/-! Literal conjugate exponents for Wiener's finite real exponent carrier. -/

@[expose] public section

open scoped ENNReal

namespace Wiener.Exponent

/-- Real Hölder conjugacy for the literal quotient `p.val / (p.val - 1)`. -/
theorem _root_.PParabolic.Exponent.real_holder_conjugate (p : PParabolic.Exponent) :
    p.val.HolderConjugate p.conjugate :=
  Real.HolderConjugate.conjExponent p.one_lt

theorem _root_.PParabolic.Exponent.one_lt_conjugate (p : PParabolic.Exponent) : 1 < p.conjugate :=
  p.real_holder_conjugate.symm.lt

/-- The conjugate exponent, with its value given by the literal quotient. -/
noncomputable def _root_.PParabolic.Exponent.dual (p : PParabolic.Exponent) : PParabolic.Exponent :=
  ⟨p.conjugate, p.one_lt_conjugate⟩

@[simp] theorem _root_.PParabolic.Exponent.dual_val (p : PParabolic.Exponent) : p.dual.val = p.conjugate := rfl

@[simp] theorem _root_.PParabolic.Exponent.dual_q (p : PParabolic.Exponent) : p.dual.q = ENNReal.ofReal p.conjugate := rfl

theorem _root_.PParabolic.Exponent.conjugate_conjugate (p : PParabolic.Exponent) : p.dual.conjugate = p.val :=
  p.real_holder_conjugate.symm.conjugate_eq.symm

/-- Exponents are determined by their real value. -/
@[ext] theorem _root_.PParabolic.Exponent.ext {p r : PParabolic.Exponent} (h : p.val = r.val) : p = r := by
  cases p
  cases r
  cases h
  rfl

@[simp] theorem _root_.PParabolic.Exponent.dual_dual (p : PParabolic.Exponent) : p.dual.dual = p :=
  PParabolic.Exponent.ext p.conjugate_conjugate

theorem _root_.PParabolic.Exponent.q_one_lt (p : PParabolic.Exponent) : 1 < p.q := by
  simpa only [PParabolic.Exponent.q, ← ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff p.pos).2 p.one_lt

theorem _root_.PParabolic.Exponent.q_lt_top (p : PParabolic.Exponent) : p.q < ∞ := ENNReal.ofReal_lt_top

theorem _root_.PParabolic.Exponent.q_ne_zero (p : PParabolic.Exponent) : p.q ≠ 0 := (zero_lt_one.trans p.q_one_lt).ne'

/-- A real exponent above two has conjugate exponent at least two in
`ℝ≥0∞`. -/
theorem _root_.PParabolic.Exponent.two_le_q_of_two_lt
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    (2 : ℝ≥0∞) ≤ p.q := by
  have hq : ENNReal.ofReal (2 : ℝ) ≤ ENNReal.ofReal p.val :=
    ENNReal.ofReal_le_ofReal (le_of_lt hp2)
  simpa [PParabolic.Exponent.q] using hq

/-- The finite-measure inclusion exponent is nonnegative when the real
exponent is above two. -/
theorem _root_.PParabolic.Exponent.sub_inv_nonneg_of_two_lt
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    0 ≤ 1 / (2 : ℝ) - 1 / p.val := by
  have hpval : (2 : ℝ) ≤ p.val := le_of_lt hp2
  have hrecip : 1 / p.val ≤ 1 / (2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hpval
  exact sub_nonneg.mpr hrecip

/-- ENNReal Hölder conjugacy for the two actual local `Lp` indices. -/
theorem _root_.PParabolic.Exponent.holder_conjugate (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.q p.dual.q :=
  p.real_holder_conjugate.ennrealOfReal

end Wiener.Exponent
