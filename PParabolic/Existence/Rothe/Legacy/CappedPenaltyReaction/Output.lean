/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Nemytskii
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The source capped penalty evaluated at an Lp input and the fixed shift. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) (epsilon : ℝ) (h psi : α → ℝ) (u : Lp ℝ p.q μ) : α → ℝ :=
  fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x (u x - psi x)

/-- Boundedness of the coefficient bounds every capped output. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (p : PParabolic.Exponent) (epsilon : ℝ) (he : 0 < epsilon)
    (h psi : α → ℝ) (hh : MemLp h ∞ μ) (hpsi : AEStronglyMeasurable psi μ)
    (u : Lp ℝ p.q μ) : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u) ∞ μ := by
  have hu : AEStronglyMeasurable (fun x => u x - psi x) μ :=
    (Lp.aestronglyMeasurable u).sub hpsi
  have hs : AEStronglyMeasurable (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (u x - psi x)) μ :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_cappedPenaltyScalar epsilon he).comp_aestronglyMeasurable hu
  have hm : AEStronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u) μ := by
    change AEStronglyMeasurable (fun x => h x * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (u x - psi x)) μ
    exact hh.aestronglyMeasurable.mul hs
  apply hh.norm.mono' hm
  filter_upwards with x
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds (epsilon := epsilon) (s := u x - psi x) he
  have habs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (u x - psi x)| ≤ 1 :=
    abs_le.mpr ⟨hb.1, hb.2.trans (by norm_num)⟩
  change ‖h x * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (u x - psi x)‖ ≤ ‖h x‖
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc
    |h x| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon (u x - psi x)| ≤ |h x| * 1 :=
      mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |h x| := mul_one _

/-- The bounded output used to define its time-dual representative. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) (epsilon : ℝ) (he : 0 < epsilon) (h psi : α → ℝ)
    (hh : MemLp h ∞ μ) (hpsi : AEStronglyMeasurable psi μ)
    (u : Lp ℝ p.q μ) : Lp ℝ ∞ μ :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi u).toLp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u)

/-- The same output in Lp-prime, used for convergence. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (p : PParabolic.Exponent) (epsilon : ℝ) (he : 0 < epsilon)
    (h psi : α → ℝ) (hh : MemLp h ∞ μ) (hpsi : AEStronglyMeasurable psi μ)
    (u : Lp ℝ p.q μ) : Lp ℝ p.dual.q μ :=
  ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi u).mono_exponent le_top).toLp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) (epsilon : ℝ) (he : 0 < epsilon) (h psi : α → ℝ)
    (hh : MemLp h ∞ μ) (hpsi : AEStronglyMeasurable psi μ) (u : Lp ℝ p.q μ) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi u : α → ℝ) =ᵐ[μ]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi u).coeFn_toLp

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (p : PParabolic.Exponent) (epsilon : ℝ) (he : 0 < epsilon) (h psi : α → ℝ)
    (hh : MemLp h ∞ μ) (hpsi : AEStronglyMeasurable psi μ) (u : Lp ℝ p.q μ) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi u : α → ℝ) =ᵐ[μ]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u :=
  ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi u).mono_exponent le_top).coeFn_toLp

/-- For each positive epsilon, the source output is continuous in Lp-prime. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_continuous {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent) (epsilon : ℝ) (he : 0 < epsilon)
    (h psi : α → ℝ) (hh : MemLp h ∞ μ) (hpsi : AEStronglyMeasurable psi μ) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi) := by
  apply continuous_iff_seqContinuous.mpr
  intro us u hus
  have hinput : PParabolic.Analysis.Internal.Function.ConvergesTo (fun j => (us j : α → ℝ)) (u : α → ℝ) p.q μ := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' us u).mp hus
  have hhp : MemLp h p.dual.q μ := hh.mono_exponent le_top
  have hraw : PParabolic.Analysis.Internal.Function.ConvergesTo
      (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi (us j))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u) p.dual.q μ := by
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenalty_nemytskii_seqContinuous p epsilon he h hh.aestronglyMeasurable psi hpsi hhp
      (fun j => (us j : α → ℝ)) (fun j => Lp.aestronglyMeasurable (us j))
      (u : α → ℝ) (Lp.memLp u) hinput
  have hm (j : ℕ) : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi (us j)) p.dual.q μ :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi (us j)).mono_exponent le_top
  have hm0 : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u) p.dual.q μ :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi hh hpsi u).mono_exponent le_top
  have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi (us j)) hm
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u) hm0).mpr hraw
  exact hconv
end Wiener.Resolutivity.Obstacle
end
