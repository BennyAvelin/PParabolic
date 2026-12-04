/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Exponent
end Wiener.Exponent


/-! Finite real exponents greater than one; singular exponents are included. -/

@[expose] public section

open scoped ENNReal

namespace Wiener

/-- A finite real exponent strictly greater than one. -/
structure _root_.PParabolic.Exponent where
  val : ℝ
  one_lt : 1 < val

/-- The same exponent in the ENNReal indexing convention of Mathlib's Lp. -/
noncomputable def _root_.PParabolic.Exponent.q (p : PParabolic.Exponent) : ℝ≥0∞ := ENNReal.ofReal p.val

instance _root_.PParabolic.Analysis.Internal.instExponentea797c8d (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨by simpa only [PParabolic.Exponent.q, ← ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal p.one_lt.le⟩

/-- The Hölder conjugate as a real number. -/
noncomputable def _root_.PParabolic.Exponent.conjugate (p : PParabolic.Exponent) : ℝ := p.val / (p.val - 1)

theorem _root_.PParabolic.Exponent.pos (p : PParabolic.Exponent) : 0 < p.val := lt_trans zero_lt_one p.one_lt

@[simp] theorem _root_.PParabolic.Exponent.q_toReal (p : PParabolic.Exponent) : p.q.toReal = p.val :=
  ENNReal.toReal_ofReal p.pos.le

end Wiener
