/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Series.Geometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tail sums of dyadic geometric series and the choice of a spacing with a small tail; used in the proof of `lem:selection`. -/

public section

open Filter Topology
open scoped BigOperators

namespace Wiener.Selection

/-- The dyadic tail in `lem:selection` is a summable geometric series with ratio `2^{-1/d}`. -/
private theorem dyadic_tail_series (d : ℝ) (hd : 0 < d) :
    let z := (2 : ℝ) ^ (-1 / d)
    0 < z ∧ z < 1 ∧ ∀ m : ℕ,
      Summable (fun ℓ : ℕ => (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) ∧
        (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) = z ^ m / (1 - z) := by
  let z := (2 : ℝ) ^ (-1 / d)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hz0 : 0 < z := Real.rpow_pos_of_pos htwo _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos zero_lt_one) hd)
  refine ⟨hz0, hz1, fun m => ?_⟩
  have hterm (ℓ : ℕ) : (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d) = z ^ ℓ * z ^ m := by
    dsimp only [z]
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul htwo.le]
    congr 1
    ring
  simp only [hterm]
  refine ⟨(summable_geometric_of_lt_one hz0.le hz1).mul_right _, ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one hz0.le hz1, div_eq_mul_inv, mul_comm]

/-- For `d > 0` and `C > 0`, every integer bound is exceeded by some `m ≥ 1` whose dyadic tail
`∑_{ℓ ≥ m} 2^{-ℓ/d}` is summable with `C` times it at most `1`; the choice of the spacing `m` in the proof of
`lem:selection`. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.exists_tail_spacing (d C : ℝ) (hd : 0 < d) (hC : 0 < C) (B : ℤ) :
    ∃ m : ℕ, 0 < m ∧ B < (m : ℤ) ∧
      Summable (fun ℓ : ℕ => (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) ∧
      C * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) ≤ 1 := by
  let z := (2 : ℝ) ^ (-1 / d)
  obtain ⟨hz0, hz1, hseries⟩ := dyadic_tail_series d hd
  have hlim : Tendsto (fun n : ℕ => z ^ n / (1 - z)) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1).div_const (1 - z)
  have hevent : ∀ᶠ n : ℕ in atTop, z ^ n / (1 - z) < 1 / C :=
    hlim.eventually (Iio_mem_nhds (one_div_pos.mpr hC))
  obtain ⟨n, hn⟩ := eventually_atTop.1 hevent
  let m := n + B.toNat + 1
  have hB := Int.self_le_toNat B
  obtain ⟨hs, heq⟩ := hseries m
  refine ⟨m, by dsimp only [m]; omega, by dsimp only [m]; omega, hs, ?_⟩
  rw [heq, ← le_div_iff₀' hC]
  exact (hn m (by dsimp only [m]; omega)).le

/-- If `Λ^{p/d}` times the dyadic tail from `m` is at most `1`, then `Λ^p ≤ 2^m`: the spacing of the proof of
`lem:selection` also controls the radius ratio. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.rpow_le_two_rpow_of_tail_spacing (d p Λ : ℝ) (hd : 0 < d) (hΛ : 0 < Λ)
    (m : ℕ) (htail : Λ ^ (p / d) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) ≤ 1) :
    Λ ^ p ≤ (2 : ℝ) ^ (m : ℝ) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hs := ((dyadic_tail_series d hd).2.2 m).1
  have hfirst : (2 : ℝ) ^ (-(m : ℝ) / d) ≤
      (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) := by
    simpa only [zero_add] using hs.le_tsum (0 : ℕ) (fun ℓ _ => Real.rpow_nonneg htwo.le _)
  have hΛpos : 0 < Λ ^ (p / d) := Real.rpow_pos_of_pos hΛ _
  have hpow : 0 < (2 : ℝ) ^ ((m : ℝ) / d) := Real.rpow_pos_of_pos htwo _
  have hsmall := (mul_le_mul_of_nonneg_left hfirst hΛpos.le).trans htail
  rw [neg_div, Real.rpow_neg htwo.le, ← div_eq_mul_inv, div_le_one hpow] at hsmall
  have h := (Real.rpow_le_rpow_iff hΛpos.le hpow.le hd).2 hsmall
  simpa only [← Real.rpow_mul hΛ.le, ← Real.rpow_mul htwo.le, div_mul_cancel₀ _ hd.ne'] using h

/-- Indices at pairwise different distances `≥ m`, each with weight at most `C 2^{-g/d} w`, have total weight at
most `C` times the dyadic tail from `m` times `w`: the distant discarded indices in the proof of `lem:selection`. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.distance_tail_majorant {α : Type*} [DecidableEq α]
    (D : Finset α) (g : α → ℕ) (m : ℕ) (hm : 0 < m)
    (hgm : ∀ k ∈ D, m ≤ g k) (hginj : Set.InjOn g D)
    (q : α → ℝ) (d C w : ℝ) (hd : 0 < d) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hweight : ∀ k ∈ D, q k ≤ C * (2 : ℝ) ^ (-((g k : ℕ) : ℝ) / d) * w) :
    (∑ k ∈ D, q k) ≤ C * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) * w := by
  let z := (2 : ℝ) ^ (-1 / d)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hz0 : 0 ≤ z := Real.rpow_nonneg htwo.le _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos zero_lt_one) hd)
  have hpower (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ) / d) = z ^ n := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast htwo.le]
    congr 1
    ring
  let shifted := fun k => g k - m + 1
  have hshift_pos : ∀ k ∈ D, 0 < shifted k := fun k _ => Nat.zero_lt_succ (g k - m)
  have hshift_inj : Set.InjOn shifted D := by
    intro i hi j hj hij
    apply hginj hi hj
    have him := hgm i hi
    have hjm := hgm j hj
    dsimp only [shifted] at hij
    omega
  obtain ⟨_, hseries⟩ := PParabolic.Analysis.Internal.Selection.geometric_tail z hz0 hz1
  have htail : (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) =
      z ^ (m - 1) * (z / (1 - z)) := by
    have hterm (ℓ : ℕ) : (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d) =
        z ^ (m - 1) * z ^ (ℓ + 1) := by
      rw [hpower, ← pow_add, show m - 1 + (ℓ + 1) = ℓ + m by omega]
    simp only [hterm, tsum_mul_left, hseries]
  calc
    (∑ k ∈ D, q k) ≤ ∑ k ∈ D, C * w * z ^ (m - 1) * z ^ (shifted k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm := hgm k hk
      have hsplit : z ^ (g k) = z ^ (m - 1) * z ^ (shifted k) := by
        rw [← pow_add, show m - 1 + shifted k = g k by dsimp only [shifted]; omega]
      calc
        q k ≤ C * (2 : ℝ) ^ (-((g k : ℕ) : ℝ) / d) * w := hweight k hk
        _ = C * w * z ^ (m - 1) * z ^ (shifted k) := by rw [hpower, hsplit]; ring
    _ ≤ C * w * z ^ (m - 1) * (∑' ℓ : ℕ, z ^ (ℓ + 1)) :=
      PParabolic.Analysis.Internal.Selection.injective_geometric_majorant D shifted hshift_pos
        hshift_inj z _ hz0 hz1 (mul_nonneg (mul_nonneg hC hw) (pow_nonneg hz0 _))
    _ = _ := by rw [hseries, htail]; ring

end Wiener.Selection
