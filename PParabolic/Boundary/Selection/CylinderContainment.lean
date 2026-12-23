/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection

public section
open Set
namespace Wiener.Selection

theorem _root_.PParabolic.Boundary.Internal.Selection.degenerate_selected_cylinder_containment (n : ℕ) (L : ℝ) (hL : 0 < L)
    (r : ℕ → ℝ) (j k m : ℕ)
    (hjk : j < k) (hgap : m ≤ k-j) (hm : 3 ≤ m) (hrad : r k ≤ r j / 8) :
    8*L*r k ≤ L*r j ∧
    PParabolic.Capacity.Necessity.dyadicTime k ≤ PParabolic.Capacity.Necessity.dyadicTime j / 8 ∧
    Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime k) (PParabolic.Capacity.Necessity.dyadicTime k) ⊆
      Icc (-5*PParabolic.Capacity.Necessity.dyadicTime j/8) (PParabolic.Capacity.Necessity.dyadicTime j/8) ∧
    Icc (-5*PParabolic.Capacity.Necessity.dyadicTime j/8) (PParabolic.Capacity.Necessity.dyadicTime j/8) ⊆
      Icc (-PParabolic.Capacity.Necessity.dyadicTime j) (PParabolic.Capacity.Necessity.dyadicTime j/2) ∧
    (PParabolic.euclideanBall (n := n) (8*L*r k) ×ˢ
      Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime k) (PParabolic.Capacity.Necessity.dyadicTime k)) ⊆
    (PParabolic.euclideanBall (n := n) (L*r j) ×ˢ
      Icc (-PParabolic.Capacity.Necessity.dyadicTime j) (PParabolic.Capacity.Necessity.dyadicTime j/2)) := by
  have hsep : j + 3 ≤ k := by omega
  have ht : PParabolic.Capacity.Necessity.dyadicTime k ≤ PParabolic.Capacity.Necessity.dyadicTime j / 8 := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    have he : -(k : ℝ) ≤ -(j : ℝ) - 3 := by exact_mod_cast (show -(k : ℤ) ≤ -(j : ℤ) - 3 by omega)
    calc
      (2 : ℝ) ^ (-(k : ℝ)) ≤ 2 ^ (-(j : ℝ) - 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he
      _ = 2 ^ (-(j : ℝ)) / 8 := by rw [Real.rpow_sub (by norm_num)]; norm_num
  have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
  have hx : 8*L*r k ≤ L*r j := by nlinarith only [mul_le_mul_of_nonneg_left hrad hL.le]
  have htime : Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime k) (PParabolic.Capacity.Necessity.dyadicTime k) ⊆
      Icc (-5*PParabolic.Capacity.Necessity.dyadicTime j/8) (PParabolic.Capacity.Necessity.dyadicTime j/8) := by
    intro t ht'
    exact ⟨by linarith only [ht'.1, ht], by linarith only [ht'.2, ht]⟩
  have htime' : Icc (-5*PParabolic.Capacity.Necessity.dyadicTime j/8) (PParabolic.Capacity.Necessity.dyadicTime j/8) ⊆
      Icc (-PParabolic.Capacity.Necessity.dyadicTime j) (PParabolic.Capacity.Necessity.dyadicTime j/2) := by
    intro t ht'
    exact ⟨by linarith only [ht'.1, hs], by linarith only [ht'.2, hs]⟩
  refine ⟨hx, ht, htime, htime', ?_⟩
  intro z hz
  exact ⟨lt_of_lt_of_le hz.1 hx, htime' (htime hz.2)⟩

/-- For `p > 2`, `m ≥ 3` and `r_k ≤ r_j/16`, the closure of the later selected cylinder lies in the earlier
reference cylinder: the nesting `eq:condenser-nesting`. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.degenerate_selected_cylinder_closure_containment (n : ℕ) (L : ℝ) (hL : 0 < L)
    (r : ℕ → ℝ) (j k m : ℕ)
    (hjk : j < k) (hgap : m ≤ k-j) (hm : 3 ≤ m) (hrad : r k ≤ r j / 16) :
    closure (PParabolic.euclideanBall (n := n) (8*L*r k) ×ˢ
      Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime k) (PParabolic.Capacity.Necessity.dyadicTime k)) ⊆
    PParabolic.euclideanBall (n := n) (L*r j) ×ˢ
      Ioo (-PParabolic.Capacity.Necessity.dyadicTime j) (PParabolic.Capacity.Necessity.dyadicTime j/2) := by
  have hspace : closure (PParabolic.euclideanBall (n := n) (8 * L * r k)) ⊆
      PParabolic.euclideanBall (n := n) (L * r j) := by
    by_cases hrk : 0 < r k
    · have hclosed : closure (PParabolic.euclideanBall (n := n) (8 * L * r k)) ⊆
          {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8 * L * r k} := by
        apply closure_minimal _
          (isClosed_le PParabolic.Analysis.continuous_spatialLength continuous_const)
        intro x hx
        change PParabolic.spatialLength x < 8 * L * r k at hx
        exact hx.le
      have hrj : 0 < r j := by linarith only [hrad, hrk]
      have hscale : 0 < 8 * L := mul_pos (by norm_num) hL
      have hhalf : 8 * L * r k ≤ L * r j / 2 := by
        linarith only [mul_le_mul_of_nonneg_left hrad hscale.le]
      intro x hx
      change PParabolic.spatialLength x < L * r j
      calc
        PParabolic.spatialLength x ≤ 8 * L * r k := hclosed hx
        _ ≤ L * r j / 2 := hhalf
        _ < L * r j := by linarith only [mul_pos hL hrj]
    · have hnonpos : 8 * L * r k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hL.le) (le_of_not_gt hrk)
      have hempty : PParabolic.euclideanBall (n := n) (8 * L * r k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        change PParabolic.spatialLength x < 8 * L * r k at hx
        rw [PParabolic.Analysis.spatialLength_eq_norm] at hx
        exact (not_lt_of_ge (norm_nonneg _)) (hx.trans_le hnonpos)
      rw [hempty, closure_empty]
      exact empty_subset _
  have hsep : j + 3 ≤ k := by omega
  have ht : PParabolic.Capacity.Necessity.dyadicTime k ≤
      PParabolic.Capacity.Necessity.dyadicTime j / 8 := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    have he : -(k : ℝ) ≤ -(j : ℝ) - 3 := by
      exact_mod_cast (show -(k : ℤ) ≤ -(j : ℤ) - 3 by omega)
    calc
      (2 : ℝ) ^ (-(k : ℝ)) ≤ 2 ^ (-(j : ℝ) - 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he
      _ = 2 ^ (-(j : ℝ)) / 8 := by rw [Real.rpow_sub (by norm_num)]; norm_num
  have hsj := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
  have hsk := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos k
  have htime_ne : -5 * PParabolic.Capacity.Necessity.dyadicTime k ≠
      PParabolic.Capacity.Necessity.dyadicTime k := by
    exact ne_of_lt (by linarith only [hsk])
  rw [closure_prod_eq, closure_Ioo htime_ne]
  intro z hz
  exact ⟨hspace hz.1, by
    have hlower := hz.2.1
    have hupper := hz.2.2
    exact ⟨by linarith only [hlower, ht, hsj], by linarith only [hupper, ht, hsj]⟩⟩
end Wiener.Selection
