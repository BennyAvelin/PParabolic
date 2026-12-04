/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
namespace Wiener
end Wiener

/-! The nonlinear iteration and its threshold. -/
public section
open Filter
open scoped Topology
namespace Wiener

/-- The exact source threshold and inductive envelope. -/
theorem _root_.PParabolic.Regularity.Internal.nonlinear_iteration_threshold (N C B : ℝ) (hN : 0 < N) (hC : 0 < C) (hB : 1 < B)
    (Y : ℕ → ℝ) (hY : ∀ j, 0 ≤ Y j)
    (hrec : ∀ j, Y (j+1) ≤ C*B^j*(Y j)^(1+1/N))
    (hsmall : Y 0 ≤ C^(-N)*B^(-(N^2))) :
    (∀ j, Y j ≤ C^(-N)*B^(-N*(j:ℝ)-N^2)) ∧ Tendsto Y atTop (𝓝 0) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hα : 0 < 1+1/N := by positivity
  let K := fun j : ℕ => C^(-N)*B^(-N*(j:ℝ)-N^2)
  have hCexp : 1+(-N)*(1+1/N) = -N := by field_simp; ring
  have hBexp (j : ℕ) : (j:ℝ)+(-N*(j:ℝ)-N^2)*(1+1/N) =
      -N*((j:ℝ)+1)-N^2 := by field_simp; ring
  have hCid : C*C^((-N)*(1+1/N)) = C^(-N) := by
    nth_rw 1 [← Real.rpow_one C]
    rw [← Real.rpow_add hC,hCexp]
  have hBid (j : ℕ) : B^j*B^((-N*(j:ℝ)-N^2)*(1+1/N)) =
      B^(-N*((j:ℝ)+1)-N^2) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hB0,hBexp]
  have hstep (j : ℕ) : C*B^j*(K j)^(1+1/N) = K (j+1) := by
    calc
      _ = (C*C^((-N)*(1+1/N))) *
          (B^j*B^((-N*(j:ℝ)-N^2)*(1+1/N))) := by
        dsimp only [K]
        rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hB0.le _),
          ← Real.rpow_mul hC.le,← Real.rpow_mul hB0.le]
        ring
      _ = _ := by rw [hCid,hBid]; simp only [K,Nat.cast_add,Nat.cast_one]
  have hbound (j : ℕ) : Y j ≤ K j := by
    induction j with
    | zero => simpa only [K,Nat.cast_zero,mul_zero,zero_sub] using hsmall
    | succ j ih =>
      exact (hrec j).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hY j) ih hα.le) (mul_nonneg hC.le (pow_nonneg hB0.le j))).trans_eq
          (hstep j))
  have ht0 : 0 ≤ B^(-N) := Real.rpow_nonneg hB0.le _
  have ht1 : B^(-N) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB (neg_neg_of_pos hN)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1
  have hKeq (j : ℕ) : K j = (C^(-N)*B^(-N^2))*(B^(-N))^j := by
    dsimp only [K]
    rw [← Real.rpow_natCast (B^(-N)),← Real.rpow_mul hB0.le,
      mul_assoc,← Real.rpow_add hB0]
    congr 2
    ring
  have hKlim : Tendsto K atTop (𝓝 0) := by
    change Tendsto (fun j => K j) atTop (𝓝 0)
    simpa only [hKeq,mul_zero] using ht.const_mul (C^(-N)*B^(-N^2))
  exact ⟨hbound,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKlim hY hbound⟩

end Wiener
