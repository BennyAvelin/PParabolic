/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingUniqueness
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Analysis.LpSections
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_holder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_sub_norm_le_lp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) (hT : 0 < T)
    (g₁ g₂ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G₁ G₂ : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD T)
    (hpair₁ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₁ (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G₁))
    (hpair₂ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₂ (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T G₂))
    (gdiffLp : Lp ℝ p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hrep : (gdiffLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod
      (PParabolic.FunctionSpaces.timeMeasure T)]
        ((g₁ - g₂ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
          PParabolic.Space n × ℝ → ℝ)) :
    ‖G₁ - G₂‖ ≤ ‖gdiffLp‖ := by
  have hpairSub : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (g₁ - g₂)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (G₁ - G₂)) := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at *
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6ResidualPairing_sub p hD hDb T hT g₁ g₂ G₁ G₂ hpair₁ hpair₂
  have hnorm : ‖G₁ - G₂‖ = ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (G₁ - G₂)‖ := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier at *
    rfl
  rw [hnorm]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_norm_le_lp p hD hDb T hT (g₁ - g₂)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD T (G₁ - G₂)) hpairSub gdiffLp hrep


/-- Assuming `hpair` gives the time-dual pairing identity for `G` and `g`, and
`hrep` identifies `gLp` with `g`, there is an `L^p` representative of the graph
value for which the time pairing equals the product integral. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_pairing_eq_lp_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G)
    (gLp : Lp ℝ p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hrep : (gLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod
      (PParabolic.FunctionSpaces.timeMeasure T)] (g : PParabolic.Space n × ℝ → ℝ))
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∃ f : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f (x, t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x) ∧
      (∫ t, G t (u t) ∂(PParabolic.FunctionSpaces.timeMeasure T) =
        ∫ z, gLp z * f z ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) := by
  refine (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_exists n p D hD hDb T u).elim ?_
  intro f hfsec
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let μν := μ.prod ν
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  have hrepSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, gLp (x, t) = g (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hrep)
  have htime : ∀ᵐ t ∂ν, G t (u t) = ∫ x, gLp (x, t) * f (x, t) ∂μ := by
    filter_upwards [hpair, hrepSections, hfsec] with t hpairt hgt hft
    calc
      G t (u t) = ∫ x, g (x, t) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) : PParabolic.Space n → ℝ) x ∂μ := hpairt (u t)
      _ = ∫ x, gLp (x, t) * f (x, t) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hgt, hft, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD (u t)]
          with x hg hf hvx
        calc
          g (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) : PParabolic.Space n → ℝ) x =
              g (x, t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x :=
            congrArg (fun w : ℝ => g (x, t) * w) hvx
          _ = gLp (x, t) * f (x, t) :=
            congrArg₂ (fun a b : ℝ => a * b) hg.symm hf.symm
  have htimeIntegral : ∫ t, G t (u t) ∂ν =
      ∫ t, ∫ x, gLp (x, t) * f (x, t) ∂μ ∂ν := integral_congr_ae htime
  have hproduct : Integrable (fun z : PParabolic.Space n × ℝ => gLp z * f z) μν :=
    (Lp.memLp gLp).integrable_mul (Lp.memLp f)
  have hfubini : ∫ t, ∫ x, gLp (x, t) * f (x, t) ∂μ ∂ν =
      ∫ z, gLp z * f z ∂μν := (integral_prod_symm _ hproduct).symm
  exact ⟨f, hfsec, htimeIntegral.trans hfubini⟩


end Wiener.Resolutivity.Obstacle

end
