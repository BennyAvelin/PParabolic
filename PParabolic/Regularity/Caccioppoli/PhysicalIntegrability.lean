/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Physical
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Finiteness of every literal physical integral from original source data. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.physical_densities_integrable (hb : Bornology.IsBounded D)
    {χ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1)
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hU : MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (Mu : ℝ) (hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |U y| ≤ Mu) :
    Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  have hc : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => χ y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hχ.continuous.comp continuous_fst).aestronglyMeasurable
  have ht : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => θ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hθ.continuous.comp (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  have hcp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hc
  have htp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable ht
  have htm := (Real.continuous_rpow_const (sub_pos.mpr p.one_lt).le).comp_aestronglyMeasurable ht
  have hcb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖χ y.1 ^ p.val‖ ≤ 1 := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hχ0 _) _)]
    exact Real.rpow_le_one (hχ0 _) (hχ1 _) p.pos.le
  have htb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖θ y.2.val ^ p.val‖ ≤ 1 := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hθ0 _) _)]
    exact Real.rpow_le_one (hθ0 _) (hθ1 _) p.pos.le
  have htmb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖θ y.2.val ^ (p.val - 1)‖ ≤ 1 := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hθ0 _) _)]
    exact Real.rpow_le_one (hθ0 _) (hθ1 _) (sub_pos.mpr p.one_lt).le
  have hχC1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hdcont := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hχC1
  obtain ⟨K, hK⟩ := hdcont.norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcχ).norm
  have hd : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := (hdcont.comp continuous_fst).aestronglyMeasurable
  have hdp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hd.norm
  have hdb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      ‖‖PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1‖ ^ p.val‖ ≤ |K| ^ p.val := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((hK (mem_range_self y.1)).trans (le_abs_self K)) p.pos.le
  have hiG := (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integrable_norm_rpow_weighted p ha hcp hcb).mul_bdd htp htb
  have hiP : Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    change Integrable (fun y => |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1‖ ^ p.val *
      θ y.2.val ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
    simpa only [Real.norm_eq_abs] using
      (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integrable_norm_rpow_weighted p hU hdp hdb).mul_bdd htp htb
  have hU2 : MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    MemLp.of_bound hU.aestronglyMeasurable Mu (by simpa only [Real.norm_eq_abs] using hbound)
  have hθdcont : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  obtain ⟨J, hJ⟩ := hθdcont.norm.bddAbove_range_of_hasCompactSupport hcθ.deriv.norm
  have hθdm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => |deriv θ y.2.val|)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hθdcont.abs.comp (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  have hθdb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖|deriv θ y.2.val|‖ ≤ J := by
    filter_upwards with y
    simpa only [Real.norm_eq_abs, abs_abs] using hJ (mem_range_self y.2.val)
  refine ⟨hiG, hiP, ((hU2.integrable_sq.mul_bdd hcp hcb).mul_bdd htm htmb).mul_bdd hθdm hθdb, ?_⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integrable_flux_cutoff_error p ha hU
    (memLp_top_of_bound hd K (Eventually.of_forall fun y => hK (mem_range_self y.1)))
    hc ht (fun y => hχ0 y.1) (fun y => hχ1 y.1)
    (fun y => hθ0 y.2.val) (fun y => hθ1 y.2.val)

end Wiener.LocalEnergy.Caccioppoli
