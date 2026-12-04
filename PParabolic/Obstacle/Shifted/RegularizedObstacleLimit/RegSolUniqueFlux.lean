/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_product_cut_flux_identity_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (F₀ F₁ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g₀ g₁ z₀ z₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut₀ : (z₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then g₁ y-g₀ y else 0)
    (hcut₁ : (z₁ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then g₀ y-g₁ y else 0)
    (hmono : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ inner ℝ (F₁ y-F₀ y) (g₁ y-g₀ y)) :
    (∫ y, inner ℝ (F₀ y) (z₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      ∫ y, inner ℝ (F₁ y) (z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        -(∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (F₁ y-F₀ y) (g₁ y-g₀ y) else 0)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      0 ≤ ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        inner ℝ (F₁ y-F₀ y) (g₁ y-g₀ y) else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let M : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (F₁ y-F₀ y) (g₁ y-g₀ y)
  have hi₀ : Integrable (fun y => inner ℝ (F₀ y) (z₀ y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F₀) (Lp.memLp z₀)
  have hi₁ : Integrable (fun y => inner ℝ (F₁ y) (z₁ y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F₁) (Lp.memLp z₁)
  have hiM : Integrable M μ := by
    exact PParabolic.Analysis.Internal.integrable_dual_inner p ((Lp.memLp F₁).sub (Lp.memLp F₀))
      ((Lp.memLp g₁).sub (Lp.memLp g₀))
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) s.val} :=
    measurableSet_preimage measurable_snd measurableSet_Ioc
  have hiMcut : Integrable (fun y =>
      if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) μ :=
    by
      have hfun : ({y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) s.val}.indicator M) =
          fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0 := by
        funext y
        simp [Set.indicator]
      rw [← hfun]
      exact hiM.indicator hset
  have hpoint : (fun y => inner ℝ (F₀ y) (z₀ y) +
      inner ℝ (F₁ y) (z₁ y)) =ᵐ[μ]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then -M y else 0 := by
    filter_upwards [hcut₀, hcut₁] with y h₀ h₁
    by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val
    · simp only [if_pos ht] at h₀ h₁
      simp only [if_pos ht]
      have hrev : g₀ y-g₁ y = -(g₁ y-g₀ y) := by abel
      rw [h₀, h₁, hrev, inner_neg_right]
      dsimp [M]
      rw [inner_sub_left]
      ring
    · simp only [if_neg ht] at h₀ h₁
      simp only [if_neg ht]
      simp [h₀, h₁]
  have hnonneg : 0 ≤ ∫ y,
      (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hmono] with y hy
    by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val
    · simpa [ht] using hy
    · simp [ht]
  refine ⟨?_, ?_⟩
  · calc
      (∫ y, inner ℝ (F₀ y) (z₀ y) ∂μ) +
          ∫ y, inner ℝ (F₁ y) (z₁ y) ∂μ =
        ∫ y, (inner ℝ (F₀ y) (z₀ y) + inner ℝ (F₁ y) (z₁ y)) ∂μ :=
          (integral_add hi₀ hi₁).symm
      _ = ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then -M y else 0) ∂μ :=
        integral_congr_ae hpoint
      _ = -(∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) ∂μ) := by
        have hfun : (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then -M y else 0) =
            fun y => -(if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) := by
          funext y
          by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val <;> simp [ht]
        rw [hfun, integral_neg]
  · simpa only [M, μ] using hnonneg

end Wiener.Resolutivity.Obstacle
end
