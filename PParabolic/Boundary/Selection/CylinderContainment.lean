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
end Wiener.Selection
