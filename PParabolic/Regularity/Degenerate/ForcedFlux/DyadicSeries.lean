/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- Both actual dyadic tails in the source converge for every original p>2
and n>=2, with structural constants independent of mass, time and radius. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_flux_geometric_tails (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    let a := (p.val-2)/p.val
    let b := 1/(n:ℝ)
    let r1 := (2:ℝ)^(-a)
    let r2 := (2:ℝ)^(-b)
    0 < a ∧ 0 < b ∧ 0 < r1 ∧ r1 < 1 ∧ 0 < r2 ∧ r2 < 1 ∧
      HasSum (fun j : ℕ => r1^j) (1-r1)⁻¹ ∧ HasSum (fun j : ℕ => r2^j) (1-r2)⁻¹ := by
  dsimp only
  have ha : 0 < (p.val-2)/p.val := div_pos (sub_pos.mpr hp) p.pos
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hb : 0 < 1/(n:ℝ) := one_div_pos.mpr hn0
  have hr1 : 0 < (2:ℝ)^(-((p.val-2)/p.val)) := Real.rpow_pos_of_pos (by norm_num) _
  have hr2 : 0 < (2:ℝ)^(-(1/(n:ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (2:ℝ)^(-((p.val-2)/p.val)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have h2 : (2:ℝ)^(-(1/(n:ℝ))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb)
  refine ⟨ha,hb,hr1,h1,hr2,h2,?_,?_⟩
  · exact hasSum_geometric_of_abs_lt_one (by rw [abs_of_pos hr1]; exact h1)
  · exact hasSum_geometric_of_abs_lt_one (by rw [abs_of_pos hr2]; exact h2)
end Wiener.Necessity
