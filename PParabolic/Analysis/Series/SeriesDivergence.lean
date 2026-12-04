/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Series.Geometric
public import PParabolic.Analysis.Series.IntrinsicPower
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection

public section
noncomputable section
open scoped BigOperators
namespace Wiener.Selection
/-- Literal positive-index partial-sum convention; no summability substitute. -/
@[expose] def _root_.PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (c : ℕ → ℝ) : Prop :=
  ¬ BddAbove (Set.range (fun N : ℕ => ∑ j ∈ Finset.Icc 1 N, c j))

theorem _root_.PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, 1 ≤ j → 0 ≤ c j) (k : ℕ) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries c ↔
      ¬ BddAbove (Set.range (fun N : ℕ => ∑ j ∈ Finset.Icc (k + 1) N, c j)) := by
  classical
  have htail (N : ℕ) :
      (∑ j ∈ Finset.Icc (k + 1) N, c j) ≤ ∑ j ∈ Finset.Icc 1 N, c j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j hj _
      exact hc j (Finset.mem_Icc.mp hj).1
  have hfull (N : ℕ) : (∑ j ∈ Finset.Icc 1 N, c j) ≤
      (∑ j ∈ Finset.Icc 1 k, c j) + ∑ j ∈ Finset.Icc (k + 1) N, c j := by
    rw [← Finset.sum_union]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢
        omega
      · intro j hj _
        simp only [Finset.mem_union, Finset.mem_Icc] at hj
        exact hc j (by omega)
    · apply Finset.disjoint_left.mpr
      intro j hj hk
      simp only [Finset.mem_Icc] at hj hk
      omega
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
  constructor
  · intro h hb
    apply h
    obtain ⟨B, hB⟩ := hb
    refine ⟨(∑ j ∈ Finset.Icc 1 k, c j) + B, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (hfull N).trans (add_le_add le_rfl (hB ⟨N, rfl⟩))
  · intro h hb
    apply h
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (htail N).trans (hB ⟨N, rfl⟩)


/-- Power rearrangement, pointwise bound, summability, and preservation of
positive-index partial-sum divergence. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.singular_nonlocal_series (p a R : ℝ) (q r : ℕ → ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hR : 0 < R)
    (hq : ∀ j : ℕ, 1 ≤ j → 0 < q j ∧ q j ≤ a)
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j)
    (hscale : ∀ j : ℕ, 1 ≤ j →
      q j ^ (2 - p) * r j ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    (∀ j : ℕ, 1 ≤ j → q j ^ (2 - p) = (2 : ℝ) ^ (-(j : ℝ)) / r j ^ p) ∧
    (∀ j : ℕ, 1 ≤ j → R ≤ r j →
      q j ≤ R ^ (-p / (2 - p)) * (2 : ℝ) ^ (-(j : ℝ) / (2 - p))) ∧
    Summable (fun k : ℕ => if R ≤ r (k + 1) then q (k + 1) else 0) ∧
    (∑' k : ℕ, if R ≤ r (k + 1) then q (k + 1) else 0) ≤
      R ^ (-p / (2 - p)) *
        ∑' k : ℕ, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / (2 - p)) ∧
    (PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q →
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (fun j => if r j < R then q j else 0)) := by
  classical
  have hd : 0 < 2 - p := sub_pos.mpr hp2
  have hid (j : ℕ) (hj : 1 ≤ j) :
      q j ^ (2 - p) = (2 : ℝ) ^ (-(j : ℝ)) / r j ^ p := by
    exact (eq_div_iff (Real.rpow_pos_of_pos (hr j hj) p).ne').mpr (hscale j hj)
  have hbound (j : ℕ) (hj : 1 ≤ j) (hjR : R ≤ r j) :
      q j ≤ R ^ (-p / (2 - p)) * (2 : ℝ) ^ (-(j : ℝ) / (2 - p)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hR hjR (by linarith only [hp] : -p ≤ 0)
    have hqi := PParabolic.Analysis.Internal.Selection.intrinsic_singular_identity p (q j) (r j) j (hr j hj) (hscale j hj)
    have hle : q j ^ (2 - p) ≤ (2 : ℝ) ^ (-(j : ℝ)) * R ^ (-p) := by
      rw [hqi]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (hq j hj).1 _) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (hq j hj).1,
      Real.log_rpow hR, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    apply (Real.log_le_log_iff (hq j hj).1 (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hR,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    apply (mul_le_mul_iff_right₀ hd).mp
    have he : (2 - p) * ((-p / (2 - p)) * Real.log R +
        (-(j : ℝ) / (2 - p)) * Real.log 2) =
        -(j : ℝ) * Real.log 2 + -p * Real.log R := by field_simp; ring
    rw [he]
    exact hlog
  let f : ℕ → ℝ := fun k => if R ≤ r (k + 1) then q (k + 1) else 0
  have hf0 (k : ℕ) : 0 ≤ f k := by
    dsimp only [f]
    split_ifs
    · exact (hq (k+1) (by omega)).1.le
    · exact le_rfl
  have hmajor (k : ℕ) : f k ≤ R ^ (-p / (2 - p)) *
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / (2 - p)) := by
    dsimp only [f]
    split_ifs with h
    · exact hbound (k+1) (by omega) h
    · positivity
  have hgeo : Summable (fun k : ℕ => (2 : ℝ) ^ (-((k+1 : ℕ) : ℝ) / (2-p))) := by
    simpa only [Nat.mul_one] using (PParabolic.Analysis.Internal.Selection.dyadic_source_series (2-p) hd 1 (by omega)).1
  have hm := hgeo.mul_left (R ^ (-p / (2-p)))
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hmajor hm
  refine ⟨hid, hbound, hf, ?_, ?_⟩
  · calc
      (∑' k, f k) ≤ ∑' k, R ^ (-p / (2-p)) *
          (2 : ℝ) ^ (-((k+1 : ℕ) : ℝ) / (2-p)) := hf.tsum_le_tsum hmajor hm
      _ = _ := tsum_mul_left
  · intro hdiv hlocal
    obtain ⟨B, hB⟩ := hlocal
    apply hdiv
    refine ⟨B + ∑' k, f k, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hnonlocal : (∑ j ∈ Finset.Icc 1 N, if R ≤ r j then q j else 0) ≤ ∑' k, f k := by
      let S := (Finset.Icc 1 N).image (fun j => j - 1)
      have heq : (∑ k ∈ S, f k) = ∑ j ∈ Finset.Icc 1 N, if R ≤ r j then q j else 0 := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro j hj
          simp only [f, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
        · intro i hi j hj hij
          dsimp only at hij
          have hi1 := (Finset.mem_Icc.mp hi).1
          have hj1 := (Finset.mem_Icc.mp hj).1
          omega
      rw [← heq]
      exact hf.sum_le_tsum S (fun k _ => hf0 k)
    have hsplit : (∑ j ∈ Finset.Icc 1 N, q j) =
        (∑ j ∈ Finset.Icc 1 N, if r j < R then q j else 0) +
        ∑ j ∈ Finset.Icc 1 N, if R ≤ r j then q j else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : r j < R
      · simp only [h, not_le.mpr h, ite_true, ite_false, add_zero]
      · simp only [h, le_of_not_gt h, ite_true, ite_false, zero_add]
    change (∑ j ∈ Finset.Icc 1 N, q j) ≤ _
    rw [hsplit]
    exact add_le_add (hB ⟨N, rfl⟩) hnonlocal

end Wiener.Selection


-- The summable deletion bound for the original data.
example (p a R : ℝ) (q r : ℕ → ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hR : 0 < R)
    (hq : ∀ j : ℕ, 1 ≤ j → 0 < q j ∧ q j ≤ a)
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j)
    (hscale : ∀ j : ℕ, 1 ≤ j →
      q j ^ (2 - p) * r j ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    Summable (fun k : ℕ => if R ≤ r (k + 1) then q (k + 1) else 0) :=
  (PParabolic.Analysis.Internal.Selection.singular_nonlocal_series p a R q r hp hp2 hR hq hr hscale).2.2.1
