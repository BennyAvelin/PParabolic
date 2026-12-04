/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
namespace Wiener.Necessity

/-- The source interpolation for ALL p>2 uses r=np/(n+p), strictly between
one and both n,p. Sobolev at r maps to p; no p<n restriction is introduced. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_interpolation_exponent (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ r : PParabolic.Exponent, r.val=(n:ℝ)*p.val/((n:ℝ)+p.val) ∧ r.val<p.val ∧ r.val<(n:ℝ) ∧
      1/p.val=1/r.val-1/(n:ℝ) ∧ 1/r.val=1/p.val+1/(n:ℝ) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)+p.val := add_pos hn0 p.pos
  have h1 : 1 < (n:ℝ)*p.val/((n:ℝ)+p.val) := by
    apply (lt_div_iff₀ hd).mpr
    nlinarith only [hn2,hp,mul_nonneg (by linarith : 0 ≤ (n:ℝ)-2) (by linarith : 0 ≤ p.val-2)]
  let r : PParabolic.Exponent := ⟨(n:ℝ)*p.val/((n:ℝ)+p.val),h1⟩
  refine ⟨r,rfl,?_,?_,?_,?_⟩
  · apply (div_lt_iff₀ hd).mpr
    nlinarith only [sq_pos_of_pos p.pos]
  · apply (div_lt_iff₀ hd).mpr
    nlinarith only [sq_pos_of_pos hn0]
  · change 1/p.val = 1/((n:ℝ)*p.val/((n:ℝ)+p.val))-1/(n:ℝ)
    field_simp [hn0.ne',p.pos.ne']
    ring
  · change 1/((n:ℝ)*p.val/((n:ℝ)+p.val)) = 1/p.val+1/(n:ℝ)
    field_simp [hn0.ne',p.pos.ne']
end Wiener.Necessity
