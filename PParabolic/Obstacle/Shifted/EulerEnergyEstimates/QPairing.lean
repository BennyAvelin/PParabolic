/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10QHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceA6TimeDual_pairing_to_product {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G)
    (gLp : Lp ℝ p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hrep : (gLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod
      (PParabolic.FunctionSpaces.timeMeasure T)] (g : PParabolic.Space n × ℝ → ℝ))
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (f : Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x) :
    (∫ t, G t (u t) ∂PParabolic.FunctionSpaces.timeMeasure T) =
      ∫ y, gLp y * f y ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let μν := μ.prod ν
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  have hex : ∃ k : Lp ℝ p.q μν,
      (∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
        k (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x) ∧
      (∫ t, G t (u t) ∂ν = ∫ y, gLp y * k y ∂μν) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_pairing_eq_lp_integral p hD hDb T g G hpair gLp hrep u
  obtain ⟨k, hk, htime⟩ := hex
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, k (x,t) = f (x,t) := by
    filter_upwards [hk, hf] with t hkt hft
    filter_upwards [hkt, hft] with x hkx hfx
    exact hkx.trans hfx.symm
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | k y = f y} :=
    (Lp.stronglyMeasurable k).measurableSet_eq_fun (Lp.stronglyMeasurable f)
  have hkf_ae : k =ᵐ[μν] f :=
    (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr hsec)
  have hkf : k = f := Lp.ext hkf_ae
  calc
    _ = ∫ y, gLp y * k y ∂μν := htime
    _ = ∫ y, gLp y * f y ∂μν := by
      apply integral_congr_ae
      filter_upwards [hkf_ae] with y hy
      rw [hy]

end Wiener.Resolutivity.Obstacle
end
