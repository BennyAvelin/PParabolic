/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener


/-! Translation continuity for actual Banach-valued Lebesgue Lp profiles. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

variable {X : Type*} [NormedAddCommGroup X]

/-- Right translations preserve membership, with no boundedness assumption. -/
theorem _root_.PParabolic.Analysis.Internal.memLp_translate (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) (s : ℝ) :
    MemLp (fun t => f (t - s)) p.q volume :=
  hf.comp_measurePreserving (measurePreserving_sub_right volume s)

/-- Translation continuity in the seminorm of an actual Lebesgue profile. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) :
    Tendsto (fun s : ℝ => eLpNorm (fun t => f (t - s) - f t) p.q volume)
      (𝓝 0) (𝓝 0) := by
  have : Fact (p.q ≠ ∞) := ⟨by exact ENNReal.ofReal_ne_top⟩
  have hc : Continuous (fun s : ℝ =>
      edist ((DomAddAct.mk (-s) : ℝᵈᵃᵃ) +ᵥ hf.toLp f) (hf.toLp f)) := by
    fun_prop
  have heq (s : ℝ) :
      edist ((DomAddAct.mk (-s) : ℝᵈᵃᵃ) +ᵥ hf.toLp f) (hf.toLp f) =
        eLpNorm (fun t => f (t - s) - f t) p.q volume := by
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    congr 1
    funext t
    simp only [Pi.sub_apply, vadd_eq_add, sub_eq_add_neg, add_comm (-s)]
  have hz : edist ((DomAddAct.mk (-(0 : ℝ)) : ℝᵈᵃᵃ) +ᵥ hf.toLp f)
      (hf.toLp f) = 0 := by simp
  simpa only [hz, heq] using (hc.tendsto (0 : ℝ))

end Wiener
