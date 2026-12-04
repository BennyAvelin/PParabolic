/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

public import PParabolic.Analysis.Brouwer.ContinuousNoRetraction
import Mathlib.Analysis.InnerProductSpace.Calculus
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.Brouwer
end Wiener.Analysis.Brouwer


public section

open scoped ContDiff

open Set Metric MeasureTheory

namespace Wiener.Analysis.Brouwer

private theorem ray_exit_norm (n : ℕ) (x y : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    let a := ‖x - y‖ ^ 2
    let b := inner ℝ x (x - y)
    let l := (-b + Real.sqrt (b ^ 2 + a * (1 - ‖x‖ ^ 2))) / a
    ‖x + l • (x - y)‖ = 1 := by
  dsimp only
  let a := ‖x - y‖ ^ 2
  let b := inner ℝ x (x - y)
  let D := b ^ 2 + a * (1 - ‖x‖ ^ 2)
  let l := (-b + Real.sqrt D) / a
  have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith only [hx, norm_nonneg x]
  have hD : 0 ≤ D := add_nonneg (sq_nonneg b) (mul_nonneg ha.le (sub_nonneg.mpr hx2))
  have hs : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  have hl : a * l = -b + Real.sqrt D := mul_div_cancel₀ _ (ne_of_gt ha)
  have hsq : (a * l + b) ^ 2 = D := by rw [hl]; nlinarith only [hs]
  have hfactor : a * (a * l ^ 2 + 2 * b * l + ‖x‖ ^ 2 - 1) = 0 := by
    dsimp only [D] at hsq
    nlinarith only [hsq]
  have hquad := (mul_eq_zero.mp hfactor).resolve_left (ne_of_gt ha)
  have hnorm : ‖x + l • (x - y)‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    change ‖x‖ ^ 2 + 2 * (l * b) + l ^ 2 * a = 1
    linarith only [hquad]
  change ‖x + l • (x - y)‖ = 1
  nlinarith only [hnorm, norm_nonneg (x + l • (x - y))]

private theorem ray_exit_eq_on_sphere (n : ℕ) (x y : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (hne : x ≠ y) :
    let a := ‖x - y‖ ^ 2
    let b := inner ℝ x (x - y)
    x + ((-b + Real.sqrt (b ^ 2 + a * (1 - ‖x‖ ^ 2))) / a) • (x - y) = x := by
  dsimp only
  have ha : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith only [hy, norm_nonneg y]
  have hb : 0 ≤ inner ℝ x (x - y) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hh := norm_sub_sq_real x y
    rw [hx] at hh ⊢
    nlinarith only [hh, ha, hy2]
  rw [hx, one_pow, sub_self, mul_zero, add_zero, Real.sqrt_sq hb, neg_add_cancel,
    zero_div, zero_smul, add_zero]

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_fixed_point_unitBall_euclidean (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (closedBall 0 1))
    (hm : MapsTo f (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x = x := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨0, by simp only [mem_closedBall, dist_self, zero_le_one], ?_⟩
    exact Subsingleton.elim _ _
  by_contra h
  push Not at h
  have hne : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, x ≠ f x :=
    fun x hx => (h x hx).symm
  let a := fun x => ‖x - f x‖ ^ 2
  let b := fun x => inner ℝ x (x - f x)
  let l := fun x => (-b x + Real.sqrt (b x ^ 2 + a x * (1 - ‖x‖ ^ 2))) / a x
  let r := fun x => x + l x • (x - f x)
  have hc : ContinuousOn (fun x => x - f x) (closedBall 0 1) := continuousOn_id.sub hf
  have ha : ContinuousOn a (closedBall 0 1) := hc.norm.pow 2
  have hb : ContinuousOn b (closedBall 0 1) := continuousOn_id.inner hc
  have hl : ContinuousOn l (closedBall 0 1) :=
    (hb.neg.add ((hb.pow 2).add (ha.mul (continuousOn_const.sub (continuousOn_id.norm.pow 2)))).sqrt).div
      ha (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne x hx))))
  apply PParabolic.Analysis.Internal.Analysis.Brouwer.not_continuous_retraction n (Nat.pos_of_ne_zero hn) r
    (continuousOn_id.add (hl.smul hc))
  · intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    simpa only [mem_sphere, dist_zero_right] using Wiener.Analysis.Brouwer.ray_exit_norm n x (f x) hx1 (hne x hx)
  · intro x hx
    have hxc := sphere_subset_closedBall hx
    have hx1 : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    have hy1 : ‖f x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hm hxc
    exact Wiener.Analysis.Brouwer.ray_exit_eq_on_sphere n x (f x) hx1 hy1 (hne x hxc)

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_fixed_point_closedBall_euclidean (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (closedBall c ρ))
    (hm : Set.MapsTo f (closedBall c ρ) (closedBall c ρ)) :
    ∃ x ∈ closedBall c ρ, f x = x := by
  by_cases hzero : ρ = 0
  · subst ρ
    refine ⟨c, by simp only [mem_closedBall, dist_self, le_refl], ?_⟩
    simpa only [closedBall_zero, mem_singleton_iff] using hm (by simp only [mem_closedBall, dist_self, le_refl])
  have hpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hzero)
  let A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => c + ρ • x
  have hA : Continuous A := by fun_prop
  have hAin : MapsTo A (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (closedBall c ρ) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    change dist (c + ρ • x) c ≤ ρ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hρ
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => ρ⁻¹ • (f (A x) - c)
  have hg : ContinuousOn g (closedBall 0 1) :=
    ((hf.comp hA.continuousOn hAin).sub continuousOn_const).const_smul ρ⁻¹
  have hgin : MapsTo g (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (closedBall 0 1) := by
    intro x hx
    have hh : ‖f (A x) - c‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hm (hAin hx)
    rw [mem_closedBall, dist_zero_right]
    change ‖ρ⁻¹ • (f (A x) - c)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hpos).le).trans_eq (inv_mul_cancel₀ hzero)
  obtain ⟨x, hx, hgx⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_fixed_point_unitBall_euclidean n g hg hgin
  refine ⟨A x, hAin hx, ?_⟩
  have he := congrArg (fun y => c + ρ • y) hgx
  dsimp only [g] at he
  simp only [smul_smul, mul_inv_cancel₀ hzero, one_smul] at he
  calc
    f (A x) = c + (f (A x) - c) := by abel
    _ = c + ρ • x := he
    _ = A x := rfl

end Wiener.Analysis.Brouwer
