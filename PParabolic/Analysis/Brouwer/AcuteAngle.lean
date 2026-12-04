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

public import PParabolic.Analysis.Brouwer.ClosedBall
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

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_zero_of_inner_nonneg_on_sphere (n : ℕ)
    (ρ : ℝ) (hρ : 0 < ρ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ : ContinuousOn Φ (closedBall 0 ρ))
    (hangle : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) ρ, 0 ≤ inner ℝ (Φ x) x) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, Φ x = 0 := by
  classical
  by_contra h
  push Not at h
  have hnorm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, 0 < ‖Φ x‖ :=
    fun x hx => norm_pos_iff.mpr (h x hx)
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    (-ρ * ‖Φ x‖⁻¹) • Φ x
  have hf : ContinuousOn f (closedBall 0 ρ) :=
    (continuousOn_const.mul (hΦ.norm.inv₀ (fun x hx => ne_of_gt (hnorm x hx)))).smul hΦ
  have hfnorm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖f x‖ = ρ := by
    intro x hx
    simp only [f, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hρ,
      abs_of_pos (inv_pos.mpr (hnorm x hx)), mul_assoc,
      inv_mul_cancel₀ (ne_of_gt (hnorm x hx)), mul_one]
  have hm : MapsTo f (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) (closedBall 0 ρ) := by
    intro x hx
    simp only [mem_closedBall, dist_zero_right, hfnorm x hx, le_refl]
  obtain ⟨x, hx, hfx⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_fixed_point_closedBall_euclidean n 0 ρ hρ.le f hf hm
  have hsphere : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    simpa only [mem_sphere, dist_zero_right, hfx] using hfnorm x hx
  have hang := hangle x hsphere
  nth_rw 2 [← hfx] at hang
  change 0 ≤ inner ℝ (Φ x) ((-ρ * ‖Φ x‖⁻¹) • Φ x) at hang
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at hang
  have heq : (-ρ * ‖Φ x‖⁻¹) * ‖Φ x‖ ^ 2 = -ρ * ‖Φ x‖ := by
    field_simp
  rw [heq] at hang
  have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hρ) (hnorm x hx)
  exact (not_le_of_gt hneg) hang

end Wiener.Analysis.Brouwer
