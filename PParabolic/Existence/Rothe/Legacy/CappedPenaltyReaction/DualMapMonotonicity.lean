/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapContinuity
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualLipschitzEstimate
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.OutputMonotone
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- Assuming `hpositive` and that `z - w` represents the graph value of `u`
(`hsection`), the time-dual penalty pairing of `z - w` is nonnegative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_pairing_nonnegative {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (epsilon : ℝ) (he : 0 < epsilon) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpsi : AEStronglyMeasurable psi ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpositive : ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)), 0 ≤ h y)
    (z w : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (z - w) (x, t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x) :
    0 ≤ ∫ t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w)) t (u t)
        ∂PParabolic.FunctionSpaces.timeMeasure T := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let μν := μ.prod ν
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  let top : Lp ℝ p.q μν → Lp ℝ ∞ μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi
  let dual : Lp ℝ p.q μν → Lp ℝ p.dual.q μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi
  let G : Lp ℝ p.dual.q μν := dual z - dual w
  have hreps : (G : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν] (top z - top w : Lp ℝ ∞ μν) := by
    have hdz : (dual z : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi z :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi z
    have hdw : (dual w : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi w :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi w
    have htz : (top z : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi z :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi z
    have htw : (top w : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi w :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi w
    exact (Lp.coeFn_sub (dual z) (dual w)).trans
      (((hdz.sub hdw).trans (htz.sub htw).symm).trans (Lp.coeFn_sub (top z) (top w)).symm)
  have hBz : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (top z) (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z).1
  have hBw : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (top w) (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w).1
  have hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (top z - top w)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w)) := by
    have heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z) - PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w) := by
      unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at *
      rfl
    rw [heq]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6ResidualPairing_sub p hD hDb T hT (top z) (top w)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w)) hBz hBw
  have hex : ∃ f : Lp ℝ p.q μν,
      (∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x) ∧
      (∫ t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w)) t (u t) ∂ν =
        ∫ y, G y * f y ∂μν) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_pairing_eq_lp_integral p hD hDb T (top z - top w)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w))
      hpair G hreps u
  refine hex.elim ?_
  intro f hf
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = (z - w) (x,t) := by
    filter_upwards [hf.1, hsection] with t hft hzt
    filter_upwards [hft, hzt] with x hfx hzx
    exact hfx.trans hzx.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | f y = (z - w) y} :=
    (Lp.stronglyMeasurable f).measurableSet_eq_fun (Lp.stronglyMeasurable (z - w))
  have hfclass : f = z - w := Lp.ext
    ((Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec))
  have hnonneg : 0 ≤ ∫ y, G y * (z - w) y ∂μν :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_integral_nonnegative p epsilon he h psi hh hpsi hpositive z w
  have heq : (∫ t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi w)) t (u t) ∂ν) =
      ∫ y, G y * (z - w) y ∂μν := by
    calc
      _ = ∫ y, G y * f y ∂μν := hf.2
      _ = _ := congrArg (fun k : Lp ℝ p.q μν => ∫ y, G y * k y ∂μν) hfclass
  exact hnonneg.trans_eq heq.symm
end Wiener.Resolutivity.Obstacle
end
