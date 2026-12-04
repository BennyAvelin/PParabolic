/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapNormBound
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

/-- The capped dual map is continuous by dominated convergence. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_continuous {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (epsilon : ℝ) (he : 0 < epsilon) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpsi : AEStronglyMeasurable psi ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi) := by
  let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  let top : Lp ℝ p.q μ → Lp ℝ ∞ μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi
  let dual : Lp ℝ p.q μ → Lp ℝ p.dual.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi
  have hbound (u v : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u) -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi v)‖ ≤
      ‖dual u - dual v‖ := by
    have hreps : (dual u - dual v : Lp ℝ p.dual.q μ) =ᵐ[μ]
        (top u - top v : Lp ℝ ∞ μ) := by
      have hdu : (dual u : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi u
      have hdv : (dual v : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi v :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi v
      have htu : (top u : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi u
      have htv : (top v : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi v :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi v
      exact (Lp.coeFn_sub (dual u) (dual v)).trans
        (((hdu.sub hdv).trans (htu.sub htv).symm).trans
          (Lp.coeFn_sub (top u) (top v)).symm)
    have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_norm_sub_le hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u v
      (dual u - dual v) hreps
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at *
    exact hb
  have hunder : Continuous (fun u => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi u)) := by
    apply continuous_iff_seqContinuous.mpr
    intro us u hus
    have hdual : Tendsto (fun j => dual (us j)) atTop (𝓝 (dual u)) :=
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_continuous p epsilon he h psi hh hpsi)).continuousAt.tendsto.comp hus
    have hzero := (tendsto_iff_norm_sub_tendsto_zero).mp hdual
    apply (tendsto_iff_norm_sub_tendsto_zero).mpr
    exact squeeze_zero (fun j => norm_nonneg _) (fun j => hbound (us j) u) hzero
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying at hunder
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier
  exact hunder

end Wiener.Resolutivity.Obstacle
end
