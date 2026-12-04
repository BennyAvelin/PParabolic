/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection


/-! Positive geometric series, uniform integer choice, and finite subseries bounds. -/
public section
open scoped BigOperators
namespace Wiener.Selection

/-- The series over strictly positive integral indices. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.geometric_tail (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun n : ℕ => z ^ (n + 1)) ∧
      (∑' n : ℕ, z ^ (n + 1)) = z / (1 - z) := by
  have hs := summable_geometric_of_lt_one hz0 hz1
  refine ⟨hs.comp_injective Nat.succ_injective, ?_⟩
  simp only [pow_succ, tsum_mul_right]
  rw [tsum_geometric_of_lt_one hz0 hz1, div_eq_mul_inv, mul_comm]

/-- The source real-power term agrees with the corresponding natural geometric power. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.dyadic_term (d : ℝ) (m ℓ : ℕ) :
    (2 : ℝ) ^ (-((ℓ * m : ℕ) : ℝ) / d) =
      ((2 : ℝ) ^ (-(m : ℝ) / d)) ^ ℓ := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
  congr 1
  ring

/-- The source's exact positive dyadic geometric series identity. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.dyadic_series (d : ℝ) (hd : 0 < d) (m : ℕ) (hm : 0 < m) :
    let z := (2 : ℝ) ^ (-(m : ℝ) / d)
    0 < z ∧ z < 1 ∧ Summable (fun n : ℕ => z ^ (n + 1)) ∧
      (∑' n : ℕ, z ^ (n + 1)) = 1 / ((2 : ℝ) ^ ((m : ℝ) / d) - 1) := by
  dsimp only
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hz0 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(m : ℝ) / d)
  have hz1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (div_neg_of_neg_of_pos (neg_neg_of_pos hmR) hd)
  obtain ⟨hs, hsum⟩ := PParabolic.Analysis.Internal.Selection.geometric_tail _ hz0.le hz1
  refine ⟨hz0, hz1, hs, hsum.trans ?_⟩
  have hneg : -(m : ℝ) / d = -((m : ℝ) / d) := by ring
  rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((m : ℝ) / d)
  have hpow1 : 1 < (2 : ℝ) ^ ((m : ℝ) / d) :=
    Real.one_lt_rpow (by norm_num) (div_pos hmR hd)
  field_simp

/-- The geometric identity in the literal real-power notation of the source. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.dyadic_source_series (d : ℝ) (hd : 0 < d) (m : ℕ) (hm : 0 < m) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(((n + 1) * m : ℕ) : ℝ) / d)) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1) * m : ℕ) : ℝ) / d)) =
        1 / ((2 : ℝ) ^ ((m : ℝ) / d) - 1) := by
  simp only [PParabolic.Analysis.Internal.Selection.dyadic_term]
  exact ⟨(PParabolic.Analysis.Internal.Selection.dyadic_series d hd m hm).2.2.1, (PParabolic.Analysis.Internal.Selection.dyadic_series d hd m hm).2.2.2⟩

/-- Choose the spacing before the data, exceeding any prescribed integer. -/
private theorem exists_geometric_spacing (d C : ℝ) (hd : 0 < d) (hC : 0 < C) (B : ℤ) :
    ∃ m : ℕ, 0 < m ∧ B < (m : ℤ) ∧
      C * (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / d)) ^ (n + 1)) ≤ 1 := by
  have hb : 1 < (2 : ℝ) ^ (1 / d) := Real.one_lt_rpow (by norm_num) (div_pos zero_lt_one hd)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C + 1) hb
  let m := n + B.toNat + 1
  have hm : 0 < m := by dsimp only [m]; omega
  have hBm : B < (m : ℤ) := by
    have : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    dsimp only [m]
    omega
  have hnm : n ≤ m := by dsimp only [m]; omega
  have hbig : C + 1 < (2 : ℝ) ^ ((m : ℝ) / d) := by
    calc
      C + 1 < ((2 : ℝ) ^ (1 / d)) ^ n := hn
      _ ≤ ((2 : ℝ) ^ (1 / d)) ^ m := pow_le_pow_right₀ hb.le hnm
      _ = (2 : ℝ) ^ ((m : ℝ) / d) := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  refine ⟨m, hm, hBm, ?_⟩
  rw [(PParabolic.Analysis.Internal.Selection.dyadic_series d hd m hm).2.2.2]
  have hden : 0 < (2 : ℝ) ^ ((m : ℝ) / d) - 1 := by linarith only [hbig, hC]
  rw [← div_eq_mul_one_div, div_le_one hden]
  linarith only [hbig]

/-- The spacing choice in the source notation, including its exact geometric ratio. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.exists_source_spacing (d C : ℝ) (hd : 0 < d) (hC : 0 < C) (B : ℤ) :
    ∃ m : ℕ, 0 < m ∧ B < (m : ℤ) ∧
      Summable (fun n : ℕ => (2 : ℝ) ^ (-(((n + 1) * m : ℕ) : ℝ) / d)) ∧
      C * (∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1) * m : ℕ) : ℝ) / d)) =
        C / ((2 : ℝ) ^ ((m : ℝ) / d) - 1) ∧
      C / ((2 : ℝ) ^ ((m : ℝ) / d) - 1) ≤ 1 := by
  obtain ⟨m, hm, hB, hseries⟩ := Wiener.Selection.exists_geometric_spacing d C hd hC B
  obtain ⟨hs, heq⟩ := PParabolic.Analysis.Internal.Selection.dyadic_source_series d hd m hm
  refine ⟨m, hm, hB, hs, ?_, ?_⟩
  · rw [heq]
    ring
  · rw [(PParabolic.Analysis.Internal.Selection.dyadic_series d hd m hm).2.2.2] at hseries
    simpa only [one_div, div_eq_mul_inv, one_mul] using hseries

/-- A finite injective collection of positive powers is bounded by the whole positive series. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.injective_geometric_majorant {α : Type*} [DecidableEq α] (D : Finset α)
    (g : α → ℕ) (hgpos : ∀ k ∈ D, 0 < g k) (hginj : Set.InjOn g D)
    (z C : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) (hC : 0 ≤ C) :
    (∑ k ∈ D, C * z ^ (g k)) ≤ C * (∑' n : ℕ, z ^ (n + 1)) := by
  classical
  let f := fun k => g k - 1
  have hfinj : Set.InjOn f D := by
    intro i hi j hj heq
    apply hginj hi hj
    have hip := hgpos i hi
    have hjp := hgpos j hj
    dsimp only [f] at heq
    omega
  have heq : (∑ k ∈ D, z ^ (g k)) = ∑ n ∈ D.image f, z ^ (n + 1) := by
    rw [Finset.sum_image hfinj]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    dsimp only [f]
    exact (Nat.sub_add_cancel (hgpos k hk)).symm
  rw [← Finset.mul_sum, heq]
  apply mul_le_mul_of_nonneg_left _ hC
  exact (PParabolic.Analysis.Internal.Selection.geometric_tail z hz0 hz1).1.sum_le_tsum _ (fun n _ => pow_nonneg hz0 _)

end Wiener.Selection
