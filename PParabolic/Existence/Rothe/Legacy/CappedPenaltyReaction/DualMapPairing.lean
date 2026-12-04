/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapSpecification
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualLipschitzEstimate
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

/-- Assuming `hsection` identifies `f` with the graph value of `v`, the time
pairing of the selected penalty output equals the product integral. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_pairing_eq {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (epsilon : ℝ) (he : 0 < epsilon) (h psi : PParabolic.Space n × ℝ → ℝ)
    (hh : MemLp h ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hpsi : AEStronglyMeasurable psi ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (z f : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x, t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v t) x) :
    (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z) t (v t)
      ∂PParabolic.FunctionSpaces.timeMeasure T) =
    ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (z y - psi y) * f y
      ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let μν := μ.prod ν
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  let top : Lp ℝ ∞ μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi z
  let dual : Lp ℝ p.dual.q μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi z
  have hrep : (dual : PParabolic.Space n × ℝ → ℝ) =ᵐ[μν] (top : PParabolic.Space n × ℝ → ℝ) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi z).trans
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi z).symm
  have hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T top
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z).1
  have hex : ∃ k : Lp ℝ p.q μν,
      (∀ᵐ t ∂ν, ∀ᵐ x ∂μ, k (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (v t) x) ∧
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z) t (v t) ∂ν =
        ∫ y, dual y * k y ∂μν) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_pairing_eq_lp_integral p hD hDb T top
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map hn p hD hDb hDpos T hT epsilon he h psi hh hpsi z))
      hpair dual hrep v
  refine hex.elim ?_
  intro k hk
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, k (x,t) = f (x,t) := by
    filter_upwards [hk.1, hsection] with t hkt hft
    filter_upwards [hkt, hft] with x hkx hfx
    exact hkx.trans hfx.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | k y = f y} :=
    (Lp.stronglyMeasurable k).measurableSet_eq_fun (Lp.stronglyMeasurable f)
  have hkf : k = f := Lp.ext
    ((Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec))
  have hraw : (∫ y, dual y * f y ∂μν) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (z y - psi y) * f y ∂μν := by
    apply integral_congr_ae
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi z] with y hy
    change dual y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (z y - psi y) at hy
    rw [hy]
  calc
    _ = ∫ y, dual y * k y ∂μν := hk.2
    _ = ∫ y, dual y * f y ∂μν :=
      congrArg (fun q : Lp ℝ p.q μν => ∫ y, dual y * q y ∂μν) hkf
    _ = _ := hraw
end Wiener.Resolutivity.Obstacle
end
