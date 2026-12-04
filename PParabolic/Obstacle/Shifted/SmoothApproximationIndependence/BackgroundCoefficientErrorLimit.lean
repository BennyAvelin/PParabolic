/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.BackgroundFluxError
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c26_approximation_coeff_difference_tendsto
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) :
    Tendsto
      (fun ij : ℕ × ℕ =>
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hleft : Tendsto (fun ij : ℕ × ℕ => (seq.fields ij.1).coefficient)
      (atTop ×ˢ atTop) (𝓝 a) := seq.tends.comp Filter.tendsto_fst
  have hright : Tendsto (fun ij : ℕ × ℕ => (seq.fields ij.2).coefficient)
      (atTop ×ˢ atTop) (𝓝 a) := seq.tends.comp Filter.tendsto_snd
  have hsub := hleft.sub hright
  have hn := (continuous_norm.tendsto (a - a)).comp hsub
  change Tendsto (fun ij : ℕ × ℕ =>
    ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖)
    (atTop ×ˢ atTop) (𝓝 ‖a - a‖) at hn
  simpa using hn

/-- The integrated error estimate makes the actual pairwise comparison errors tend to zero along one
fixed smooth approximation. The singular branch is unconditional in the
comparison gradients; the degenerate branch uses the uniform gradient bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_c25_error_tendsto (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
        (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a)
        (z : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        let E : ℕ × ℕ → ℝ := fun ij =>
          ‖PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.1).coefficient + z ij.2) -
            PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.1).coefficient -
            PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.2).coefficient + z ij.2) +
            PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.2).coefficient‖
        (p.val ≤ 2 → Tendsto E (atTop ×ˢ atTop) (𝓝 0)) ∧
        (2 < p.val →
          (∃ B : ℝ, ∀ k, ‖(seq.fields k).coefficient‖ ≤ B) →
          (∃ Z : ℝ, ∀ l, ‖z l‖ ≤ Z) →
          Tendsto E (atTop ×ˢ atTop) (𝓝 0)) := by
  obtain ⟨C, hC, hCbound⟩ := PParabolic.Obstacle.Internal.background_error_C25 p
  refine ⟨C, hC, ?_⟩
  intro n d a seq z
  let E : ℕ × ℕ → ℝ := fun ij =>
    ‖PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.1).coefficient + z ij.2) -
      PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.1).coefficient -
      PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.2).coefficient + z ij.2) +
      PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.2).coefficient‖
  change (p.val ≤ 2 → Tendsto E (atTop ×ˢ atTop) (𝓝 0)) ∧
    (2 < p.val →
      (∃ B : ℝ, ∀ k, ‖(seq.fields k).coefficient‖ ≤ B) →
      (∃ Z : ℝ, ∀ l, ‖z l‖ ≤ Z) →
      Tendsto E (atTop ×ˢ atTop) (𝓝 0))
  constructor
  · intro hsing
    have hdiff := Wiener.Resolutivity.Obstacle.c26_approximation_coeff_difference_tendsto d a seq
    let α : ℝ := p.val - 1
    have hα : 0 < α := by dsimp [α]; linarith [p.one_lt]
    have hrhs : Tendsto
        (fun ij : ℕ × ℕ => C *
          ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ ^ α)
        (atTop ×ˢ atTop) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ => C * x ^ α) :=
        continuous_const.mul (Real.continuous_rpow_const hα.le)
      have h := (hcont.tendsto 0).comp hdiff
      change Tendsto (fun ij : ℕ × ℕ => C *
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ ^ α)
        (atTop ×ˢ atTop) (𝓝 (C * (0 : ℝ) ^ α)) at h
      simpa [Real.zero_rpow (ne_of_gt hα)] using h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hrhs ε hε] with ij hsmall
    have hestimate := (hCbound d.dimension_pos
      (seq.fields ij.1).coefficient (seq.fields ij.2).coefficient (z ij.2)).1 hsing
    have hnon : 0 ≤ C *
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ ^ α :=
      mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmall' : C *
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ ^ α < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon] at hsmall
      exact hsmall
    have herrnon : 0 ≤ E ij := norm_nonneg _
    have herror : E ij ≤ C *
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ ^ α := by
      simpa only [E] using hestimate
    have hlt : E ij < ε := lt_of_le_of_lt herror hsmall'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herrnon]
    exact hlt
  · intro hpgt hfields hz
    rcases hfields with ⟨B, hB⟩
    rcases hz with ⟨Z, hZ⟩
    have hdiff := Wiener.Resolutivity.Obstacle.c26_approximation_coeff_difference_tendsto d a seq
    let β : ℝ := p.val - 2
    let Bsum : ℝ := 2 * max B 0 + max Z 0 + 1
    have hβ : 0 < β := by dsimp [β]; linarith
    have hBsum : 0 < Bsum := by dsimp [Bsum]; positivity
    have hsum (ij : ℕ × ℕ) :
        ‖(seq.fields ij.1).coefficient‖ +
          ‖(seq.fields ij.2).coefficient‖ + ‖z ij.2‖ ≤ Bsum := by
      have h1 := hB ij.1
      have h2 := hB ij.2
      have hz' := hZ ij.2
      dsimp [Bsum]
      have hB1 : ‖(seq.fields ij.1).coefficient‖ ≤ max B 0 := le_trans h1 (le_max_left _ _)
      have hB2 : ‖(seq.fields ij.2).coefficient‖ ≤ max B 0 := le_trans h2 (le_max_left _ _)
      have hZ1 : ‖z ij.2‖ ≤ max Z 0 := le_trans hz' (le_max_left _ _)
      linarith
    let K : ℝ := C * Bsum ^ β
    have hK : 0 < K := by
      dsimp [K]
      exact mul_pos hC (Real.rpow_pos_of_pos hBsum _)
    have hrhs : Tendsto
        (fun ij : ℕ × ℕ => K *
          ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖)
        (atTop ×ˢ atTop) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ => K * x) := continuous_const.mul continuous_id
      have h := (hcont.tendsto 0).comp hdiff
      change Tendsto (fun ij : ℕ × ℕ => K *
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖)
        (atTop ×ˢ atTop) (𝓝 (K * (0 : ℝ))) at h
      simpa using h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hrhs ε hε] with ij hsmall
    have hestimate := (hCbound d.dimension_pos
      (seq.fields ij.1).coefficient (seq.fields ij.2).coefficient (z ij.2)).2 hpgt
    have hpow := Real.rpow_le_rpow (by positivity) (hsum ij) hβ.le
    have hprod := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hC.le
        (norm_nonneg ((seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient)))
    have hbound : E ij ≤
        K * ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ := by
      calc
        E ij ≤ C * ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ *
            (‖(seq.fields ij.1).coefficient‖ +
              ‖(seq.fields ij.2).coefficient‖ + ‖z ij.2‖) ^ β := by
                simpa only [E] using hestimate
        _ ≤ C * ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ *
            Bsum ^ β := hprod
        _ = K * ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ := by
          dsimp [K]
          ring
    have hKnon : 0 ≤ K *
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ :=
      mul_nonneg hK.le (norm_nonneg _)
    have hsmall' : K *
        ‖(seq.fields ij.1).coefficient - (seq.fields ij.2).coefficient‖ < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hKnon] at hsmall
      exact hsmall
    have herrnon : 0 ≤ E ij := norm_nonneg _
    have hlt : E ij < ε := lt_of_le_of_lt hbound hsmall'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herrnon]
    exact hlt

end Wiener.Resolutivity.Obstacle
end
