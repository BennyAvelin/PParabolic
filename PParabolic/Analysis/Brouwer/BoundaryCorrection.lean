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

public import PParabolic.Analysis.Brouwer.SmoothApproximation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Module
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

private theorem norm_radial_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (hx : 0 < ‖x‖) (hx1 : ‖x‖ ≤ 1) :
    ‖‖x‖⁻¹ • x - x‖ = 1 - ‖x‖ := by
  have hi : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hx).mpr hx1
  calc
    ‖‖x‖⁻¹ • x - x‖ = ‖(‖x‖⁻¹ - 1) • x‖ := by rw [sub_smul, one_smul]
    _ = (‖x‖⁻¹ - 1) * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
    _ = 1 - ‖x‖ := by rw [sub_mul, inv_mul_cancel₀ (ne_of_gt hx), one_mul]

private theorem exists_radial_boundary_collar (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hr : ContinuousOn r (closedBall 0 1))
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      a < ‖x‖ → ‖‖x‖⁻¹ • x - r x‖ < 1 / 4 := by
  have hu := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).uniformContinuousOn_of_continuous hr
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (1 / 4) (by norm_num)
  let ρ := min (δ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (by norm_num)
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨1 - ρ, by linarith only [hρ1], by linarith only [hρ], ?_⟩
  intro x hx hax
  have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hxpos : 0 < ‖x‖ := by linarith only [hρ1, hax]
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp only [y, mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ (ne_of_gt hxpos)]
  have hdist : dist y x < δ := by
    rw [dist_eq_norm, norm_radial_sub n x hxpos hx1]
    linarith only [hax, hρδ]
  have h := hclose y (sphere_subset_closedBall hy) x hx hdist
  rw [hfix y hy, dist_eq_norm] at h
  exact h

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_smooth_retraction_of_continuous_retraction (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hr : ContinuousOn r (closedBall 0 1))
    (hs : Set.MapsTo r (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (sphere 0 1))
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) :
    ∃ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (U : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U ∧
      ContDiffOn ℝ ∞ q U ∧
      Set.MapsTo q (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (sphere 0 1) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, q x = x) := by
  obtain ⟨a, ha, ha1, hcollar⟩ := Wiener.Analysis.Brouwer.exists_radial_boundary_collar n r hr hfix
  obtain ⟨g, hg, hgr⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_smooth_uniform_approximation n (closedBall 0 1)
    (isCompact_closedBall _ _) r hr (1 / 4) (by norm_num)
  have hden : 0 < 1 - a ^ 2 := by nlinarith only [ha, ha1]
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    Real.smoothTransition ((‖x‖ ^ 2 - a ^ 2) / (1 - a ^ 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ0 : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ a → χ x = 0 := by
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg ?_ hden.le
    nlinarith only [hx, norm_nonneg x, ha]
  have hχ1 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, χ x = 1 := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    dsimp only [χ]
    rw [hx1, one_pow, div_self (ne_of_gt hden), Real.smoothTransition.one]
  have hχpos : ∀ x, 0 ≤ χ x := fun x => Real.smoothTransition.nonneg _
  have hχle : ∀ x, χ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    (1 - χ x) • g x + χ x • (‖x‖⁻¹ • x)
  have hw : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply hg.contDiffAt.congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds (show (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 a by
        simpa only [mem_ball, dist_self] using ha)] with y hy
      have hy' : ‖y‖ < a := by simpa only [mem_ball, dist_zero_right] using hy
      simp only [w, hχ0 y hy'.le, sub_zero, one_smul, zero_smul, add_zero]
    · exact ((contDiffAt_const.sub hχ.contDiffAt).smul hg.contDiffAt).add
        (hχ.contDiffAt.smul (((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id))
  have hwfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w x = x := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    simp only [w, hχ1 x hx, sub_self, zero_smul, one_smul, zero_add, hx1, inv_one]
  have hwclose : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖w x - r x‖ ≤ 1 / 4 := by
    intro x hx
    by_cases hχx : χ x = 0
    · simpa only [w, hχx, sub_zero, one_smul, zero_smul, add_zero] using (hgr x hx).le
    · have hax : a < ‖x‖ := lt_of_not_ge (fun h => hχx (hχ0 x h))
      have heq : w x - r x =
          (1 - χ x) • (g x - r x) + χ x • (‖x‖⁻¹ • x - r x) := by
        dsimp only [w]
        module
      rw [heq]
      calc
        _ ≤ ‖(1 - χ x) • (g x - r x)‖ + ‖χ x • (‖x‖⁻¹ • x - r x)‖ := norm_add_le _ _
        _ = (1 - χ x) * ‖g x - r x‖ + χ x * ‖‖x‖⁻¹ • x - r x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hχle x)), abs_of_nonneg (hχpos x)]
        _ ≤ (1 - χ x) * (1 / 4) + χ x * (1 / 4) := add_le_add
          (mul_le_mul_of_nonneg_left (hgr x hx).le (sub_nonneg.mpr (hχle x)))
          (mul_le_mul_of_nonneg_left (hcollar x hx hax).le (hχpos x))
        _ = _ := by ring
  have hwne : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≠ 0 := by
    intro x hx hwx
    have hh := hwclose x hx
    have hnorm : ‖r x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs hx
    rw [hwx, zero_sub, norm_neg, hnorm] at hh
    norm_num at hh
  let U := {x | w x ≠ 0}
  let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => ‖w x‖⁻¹ • w x
  refine ⟨q, U, isOpen_ne_fun hw.continuous continuous_const, hwne, ?_, ?_, ?_⟩
  · exact ((hw.contDiffOn.norm ℝ (fun x hx => hx)).inv
      (fun x hx => norm_ne_zero_iff.mpr hx)).smul hw.contDiffOn
  · intro x hx
    have hnorm : 0 < ‖w x‖ := norm_pos_iff.mpr (hwne x hx)
    simp only [q, mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ (ne_of_gt hnorm)]
  · intro x hx
    have hnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    simp only [q, hwfix x hx, hnorm, inv_one, one_smul]

end Wiener.Analysis.Brouwer
