/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Analysis.Monotone.Nemytskii.Continuity
import PParabolic.Analysis.Monotone.Nemytskii.AEAdapter
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Obstacle
/-- Dominated convergence for the capped-penalty Nemytskii operator on a finite
measure space. The shift is fixed throughout the sequence. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenalty_nemytskii_seqContinuous {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent) (epsilon : ℝ)
    (he : 0 < epsilon) (h : α → ℝ) (hhmeas : AEStronglyMeasurable h μ)
    (psi : α → ℝ) (hpsi : AEStronglyMeasurable psi μ)
    (hhLp : MemLp h p.dual.q μ)
    (uₙ : ℕ → α → ℝ) (huₙ : ∀ j, AEStronglyMeasurable (uₙ j) μ)
    (u : α → ℝ) (hu : MemLp u p.q μ)
    (huuₙ : PParabolic.Analysis.Internal.Function.ConvergesTo uₙ u p.q μ) :
    PParabolic.Analysis.Internal.Function.ConvergesTo
      (fun j x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x (uₙ j x - psi x))
      (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x (u x - psi x)) p.dual.q μ := by
  let f : α → ℝ → ℝ := fun x s => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x (s - psi x)
  have hf : ∀ s, AEStronglyMeasurable (f · s) μ := by
    intro s
    have harg : AEMeasurable (fun x => s - psi x) μ :=
      aemeasurable_const.sub hpsi.aemeasurable
    have hfactor : AEStronglyMeasurable
        (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (s - psi x)) μ :=
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_cappedPenaltyScalar epsilon he).measurable.comp_aemeasurable harg).aestronglyMeasurable
    change AEStronglyMeasurable
      (fun x => h x * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (s - psi x)) μ
    exact hhmeas.mul hfactor
  have hc : ∀ᵐ x ∂μ, Continuous (f x) := by
    filter_upwards with x
    change Continuous (fun s => h x * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (s - psi x))
    exact continuous_const.mul
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_cappedPenaltyScalar epsilon he).comp
        (continuous_id.sub continuous_const))
  have hgrowth : ∀ᵐ x ∂μ, ∀ s,
      ‖f x s‖ ≤ |h x| + 0 * ‖s‖ ^ (p.q / p.dual.q).toReal := by
    filter_upwards with x
    intro s
    have hscalar := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds (epsilon := epsilon)
      (s := s - psi x) he
    have hscalar_abs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (s - psi x)| ≤ 1 := by
      rw [abs_le]
      exact ⟨hscalar.1, hscalar.2.trans (by norm_num)⟩
    have hnorm : ‖f x s‖ ≤ |h x| := by
      rw [Real.norm_eq_abs]
      change |h x * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (s - psi x)| ≤ |h x|
      rw [abs_mul]
      calc
        |h x| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (s - psi x)| ≤ |h x| * 1 :=
          mul_le_mul_of_nonneg_left hscalar_abs (abs_nonneg _)
        _ = |h x| := mul_one _
    simpa only [zero_mul, add_zero] using hnorm
  have hp : p.q ≠ ∞ := by simp [PParabolic.Exponent.q]
  have hq : p.dual.q ≠ ∞ := by simp [PParabolic.Exponent.q]
  simpa only [f] using
    PParabolic.Analysis.Internal.seqContinuous_nemytskii_of_aeStronglyMeasurable
      hf hc p.q_one_lt.le hp p.dual.q_one_lt.le hq hhLp (C := 0) (by norm_num)
      hgrowth huₙ hu huuₙ



end Wiener.Resolutivity.Obstacle
end
