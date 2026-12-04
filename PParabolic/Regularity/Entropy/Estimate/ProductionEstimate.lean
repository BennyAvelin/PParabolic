/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.SpatialEstimate
public import PParabolic.Regularity.Entropy.Estimate.FluxBound
public import PParabolic.Regularity.Entropy.Estimate.Integrability
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! A spatial entropy estimate with constants independent of the solution. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- The geometry and `p` determine the constants before the state and gradient
are chosen. The estimate includes Young absorption, cutoff zeros, Hölder's
inequality, and the linear entropy comparison. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_production_constants {n : ℕ} (p : PParabolic.Exponent) (hp2 : p.val < 2)
    {μ : Measure (PParabolic.Space n)} [IsFiniteMeasure μ]
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc 0 1)
    {K : ℝ} (hK : 0 ≤ K) (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ K) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧
      ∀ (u : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
        Integrable u μ → (∀ᵐ x ∂μ, 0 ≤ u x) → MemLp G p.q μ →
        -(∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) * ‖G x‖ ^ p.val *
            η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) ∂μ) -
          (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) * inner ℝ (PParabolic.Equation.pFlux p (G x))
            (PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => η y^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) x) ∂μ) ≤
        D*((∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ)+C)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val) := by
  have ha := PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha_mem_Ioo p.one_lt hp2
  have he := PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon_pos p.one_lt hp2
  have hk := PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt_p p.one_lt hp2
  have hηm := hη.continuous.aemeasurable (μ := μ)
  have hgm := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hη.of_le (by norm_num))).norm.aemeasurable (μ := μ)
  have hηae : ∀ᵐ x ∂μ, η x ∈ Icc 0 1 := ae_of_all μ hη01
  have hgae : ∀ᵐ x ∂μ, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ∈ Icc 0 K :=
    ae_of_all μ (fun x => ⟨norm_nonneg _, hgrad x⟩)
  obtain ⟨C, D, hC, hD, hspatial⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_spatial_error_constants p hp2
    hK hηm hgm hηae hgae
  obtain ⟨B, hB, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_gradient_flux_constant p
  let A : ℝ := B*(PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)^(1-p.val)*(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)^p.val
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg hB (Real.rpow_nonneg he.le _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨C, A*D, hC, mul_nonneg hA hD, ?_⟩
  intro u G hu hu0 hG
  have hφ01 := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.cutoff_pow_bounds hη hη01 hgrad (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)).1
  have hφgrad := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.cutoff_pow_bounds hη hη01 hgrad (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)).2
  have hφ := hη.pow (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)
  have hφ1 : ∀ᵐ x ∂μ, |η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)| ≤ 1 := by
    filter_upwards with x
    rw [abs_of_nonneg (hφ01 x).1]
    exact (hφ01 x).2
  have hpri := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_principal p he.le hu.1 hG
    hφ.continuous.aestronglyMeasurable hφ1
  have hcross := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_cross p he.le hu.1 hu0 hG
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).aestronglyMeasurable
    (K := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)*K) (ae_of_all μ hφgrad)
  have hbase : Integrable (fun x => (1+u x)*η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) μ := by
    apply ((integrable_const (1 : ℝ)).add hu).mul_bdd
      hφ.continuous.aestronglyMeasurable
    exact hφ1
  have hres := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_residual hηm hgm hηae hgae
    (div_pos p.pos (sub_pos.mpr ha.2)).le (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoff_residual_pos (p := p.val)).le
  have herr := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_cutoff_error p.pos ha.1 ha.2
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt (p := p.val)).le hk hu0
    (hηae.mono (fun _ hx => hx.1)) (hgae.mono (fun _ hx => hx.1)) hbase hres
  have hpoint : ∀ᵐ x ∂μ,
      - (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x)*‖G x‖^p.val*η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) -
        PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x)*inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => η y^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) x) ≤
      A*((1+u x)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*η x^((PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)-p.val)*
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖^p.val) := by
    filter_upwards [hu0] with x hx
    have hy := hY n η hη x (G x) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)
      he hx (hη01 x).1 hk
    have hp0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x)*‖G x‖^p.val*η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) :=
      mul_nonneg (mul_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature_pos he _).le
        (Real.rpow_nonneg (norm_nonneg _) _)) (hφ01 x).1
    have hneg := neg_le_abs (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x)*inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => η y^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) x))
    have hexp : (p.val-1)*(1+PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) = PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val := rfl
    rw [hexp] at hy
    have hrem : B*(PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)^(1-p.val)*(1+u x)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*
        (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)^p.val*η x^((PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)-p.val)*
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖^p.val =
        A*((1+u x)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*η x^((PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)-p.val)*
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖^p.val) := by dsimp only [A]; ring
    rw [hrem] at hy
    nlinarith only [hy, hneg, hp0]
  have hint := integral_mono_ae (hpri.neg.sub hcross) (herr.const_mul A) hpoint
  simp only [Pi.sub_apply, Pi.neg_apply] at hint
  have hsplit := integral_sub hpri.neg hcross
  simp only [Pi.neg_apply] at hsplit
  rw [hsplit, integral_neg, integral_const_mul] at hint
  have hfin := mul_le_mul_of_nonneg_left (hspatial u hu hu0) hA
  calc
    _ ≤ A*(∫ x, (1+u x)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*η x^((PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)-p.val)*
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖^p.val ∂μ) := hint
    _ ≤ A*(D*((∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ)+C)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)) := hfin
    _ = _ := by ring

end Wiener.LocalEnergy.Entropy.Estimate
