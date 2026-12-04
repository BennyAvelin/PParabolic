/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c21_cut_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : Integrable f (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then f y else 0)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hs : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) s.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hfun : ({y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) s.val}.indicator f) =
      (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then f y else 0) := by
    funext y
    simp [Set.indicator]
  rw [← hfun]
  exact hf.indicator hs

/-- The two flux terms of opposite time cuts, for possibly different fluxes. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_product_flux_sum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (F₀ F₁ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF₀ : MemLp F₀ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF₁ : MemLp F₁ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g₀ g₁ z₀ z₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hz₀ : (z₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then g₁ y-g₀ y else 0)
    (hz₁ : (z₁ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then g₀ y-g₁ y else 0) :
    Integrable (fun y => inner ℝ (F₀ y) (z₀ y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => inner ℝ (F₁ y) (z₁ y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ y, inner ℝ (F₀ y) (z₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (∫ y, inner ℝ (F₁ y) (z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        inner ℝ (F₀ y-F₁ y) (g₀ y-g₁ y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hi₀ := PParabolic.Analysis.Internal.integrable_dual_inner p hF₀ (Lp.memLp z₀)
  have hi₁ := PParabolic.Analysis.Internal.integrable_dual_inner p hF₁ (Lp.memLp z₁)
  refine ⟨hi₀, hi₁, ?_⟩
  have hpoint : (fun y => inner ℝ (F₀ y) (z₀ y) + inner ℝ (F₁ y) (z₁ y)) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => -(if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        inner ℝ (F₀ y-F₁ y) (g₀ y-g₁ y) else 0) := by
    filter_upwards [hz₀, hz₁] with y h₀ h₁
    by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val
    · simp only [if_pos ht] at h₀ h₁ ⊢
      rw [h₀, h₁, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    · simp only [if_neg ht] at h₀ h₁ ⊢
      rw [h₀, h₁, inner_zero_right, inner_zero_right, add_zero, neg_zero]
  calc
    _ = ∫ y, (inner ℝ (F₀ y) (z₀ y) + inner ℝ (F₁ y) (z₁ y))
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := (integral_add hi₀ hi₁).symm
    _ = ∫ y, -(if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        inner ℝ (F₀ y-F₁ y) (g₀ y-g₁ y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
      integral_congr_ae hpoint
    _ = _ := integral_neg _

/-- Integrability, the integrated flux split, and the Cauchy--Schwarz error bound. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_product_flux_split_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (F₀ F₁ F₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF₀ : MemLp F₀ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF₁ : MemLp F₁ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF₂ : MemLp F₂ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g₀ g₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    let M := fun y => inner ℝ (F₀ y-F₂ y) (g₀ y-g₁ y)
    let e := fun y => inner ℝ (F₂ y-F₁ y) (g₀ y-g₁ y)
    let R := fun y => ‖F₂ y-F₁ y‖ * ‖g₀ y-g₁ y‖
    Integrable M (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable e (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then R y else 0)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
      inner ℝ (F₀ y-F₁ y) (g₀ y-g₁ y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    -(∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then R y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let M := fun y => inner ℝ (F₀ y-F₂ y) (g₀ y-g₁ y)
  let e := fun y => inner ℝ (F₂ y-F₁ y) (g₀ y-g₁ y)
  let R := fun y => ‖F₂ y-F₁ y‖ * ‖g₀ y-g₁ y‖
  have hg := (Lp.memLp g₀).sub (Lp.memLp g₁)
  have hiM : Integrable M (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (hF₀.sub hF₂) hg
  have hie : Integrable e (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (hF₂.sub hF₁) hg
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hiR : Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (hF₂.sub hF₁).norm.integrable_mul hg.norm
  have hiMc := Wiener.Resolutivity.Obstacle.c21_cut_integrable d s hiM
  have hiec := Wiener.Resolutivity.Obstacle.c21_cut_integrable d s hie
  have hiRc := Wiener.Resolutivity.Obstacle.c21_cut_integrable d s hiR
  refine ⟨hiM, hie, hiR, hiMc, hiec, hiRc, ?_, ?_⟩
  · calc
      _ = ∫ y, ((if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) +
          (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0)) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards with y
        by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val
        · simp only [if_pos ht]
          dsimp only [M, e]
          rw [inner_sub_left, inner_sub_left, inner_sub_left]
          ring
        · simp only [if_neg ht, add_zero]
      _ = _ := integral_add hiMc hiec
  · rw [← integral_neg]
    apply integral_mono hiec.neg hiRc
    intro y
    change -(if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0) ≤
      (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then R y else 0)
    by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val
    · simp only [if_pos ht]
      exact (neg_le_abs (e y)).trans (abs_real_inner_le_norm (F₂ y-F₁ y) (g₀ y-g₁ y))
    · simp only [if_neg ht, neg_zero, le_refl]

end Wiener.Resolutivity.Obstacle
end
