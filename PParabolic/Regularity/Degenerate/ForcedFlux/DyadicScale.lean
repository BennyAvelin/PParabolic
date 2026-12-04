/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- The actual source splitting height is positive and BOTH level-band
bounds have exactly the desired mass/duration scale there. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_flux_splitting_scale (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D M : ℝ) (hD : 0 < D) (hM : 0 < M) :
    let L := (n:ℝ)*(p.val-2)+p.val
    let k0 := M^(p.val/L)*D^(-(n:ℝ)/L)
    0 < L ∧ 0 < k0 ∧
      M*D^(1/p.val)*k0^((p.val-2)/p.val) = D^(1/L)*M^(1+(p.val-2)/L) ∧
      M^(1+1/(n:ℝ))*k0^(-1/(n:ℝ)) = D^(1/L)*M^(1+(p.val-2)/L) := by
  dsimp only
  let L := (n:ℝ)*(p.val-2)+p.val
  have hL : 0 < L := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (by linarith)) p.pos
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have eM1 : 1+(p.val/L)*((p.val-2)/p.val) = 1+(p.val-2)/L := by field_simp
  have eD1 : 1/p.val+(-(n:ℝ)/L)*((p.val-2)/p.val) = 1/L := by
    field_simp [p.pos.ne',hL.ne']
    dsimp only [L]
    ring
  have eM2 : (1+1/(n:ℝ))+(p.val/L)*(-1/(n:ℝ)) = 1+(p.val-2)/L := by
    field_simp [hn0.ne',hL.ne']
    dsimp only [L]
    ring
  have eD2 : (-(n:ℝ)/L)*(-1/(n:ℝ)) = 1/L := by field_simp
  refine ⟨hL,mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hD _),?_,?_⟩
  · rw [Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hD.le _)]
    simp only [← Real.rpow_mul hM.le,← Real.rpow_mul hD.le]
    calc
      _ = (M*M^((p.val/L)*((p.val-2)/p.val)))*(D^(1/p.val)*D^((-(n:ℝ)/L)*((p.val-2)/p.val))) := by ring
      _ = _ := by
        rw [show M*M^((p.val/L)*((p.val-2)/p.val)) = M^(1+(p.val/L)*((p.val-2)/p.val)) by rw [Real.rpow_add hM,Real.rpow_one],
          ← Real.rpow_add hD,eM1,eD1,mul_comm]
  · rw [Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hD.le _)]
    simp only [← Real.rpow_mul hM.le,← Real.rpow_mul hD.le]
    calc
      _ = (M^(1+1/(n:ℝ))*M^((p.val/L)*(-1/(n:ℝ))))*D^((-(n:ℝ)/L)*(-1/(n:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hM,eM2,eD2,mul_comm]
end Wiener.Necessity
