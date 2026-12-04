/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Analysis.SmoothApproximation.JointValueUniform
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution Pointwise
open Wiener.LocalEnergy.Weak.Density
open Wiener.LocalEnergy.Weak
open Wiener.SpatialLpMollification
namespace Wiener

private theorem hasWeakTimeDerivative_coordinate_of_distributional_identity
    {n : ℕ} {f h : PParabolic.Space n × ℝ → ℝ}
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z * fderiv ℝ φ z (0,1)) = -(∫ z, h z * φ z)) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn univ (0 : Fin (n + 1))
      (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      (fun y => h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) := by
  intro φ hφ hcφ _
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => φ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.contDiff
  have hcψ : HasCompactSupport ψ := hcφ.comp_homeomorph PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph
  have hi := htime ψ hψ hcψ
  have hd (z : PParabolic.Space n × ℝ) :
      fderiv ℝ ψ z (0,1) = fderiv ℝ φ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) (PParabolic.FunctionSpaces.Internal.basisVec 0) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.timeDerivative_coordinate_pullback (hφ.of_le (by norm_num)) z
  rw [Measure.restrict_univ]
  have hmp := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n)
  calc
    (∫ y, f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y) * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec 0)) =
        ∫ z, f z * fderiv ℝ ψ z (0,1) := by
      rw [← hmp.integral_comp PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph.measurableEmbedding]
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply, hd]
    _ = -(∫ z, h z * ψ z) := hi
    _ = -(∫ y, h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y) * φ y) := by
      rw [← hmp.integral_comp PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph.measurableEmbedding]
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply, ψ]

theorem _root_.PParabolic.Equation.Internal.testTimeDerivative_jointSmooth_of_distributional_identity
    {n : ℕ} (p : PParabolic.Exponent) {f h : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q volume)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z * fderiv ℝ φ z (0,1)) = -(∫ z, h z * φ z))
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) z = PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r h z := by
  let fc : PParabolic.Space (n + 1) → ℝ := fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)
  have hfc : MemLp fc p.q volume := by
    simpa only [fc] using PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hweak := Wiener.hasWeakTimeDerivative_coordinate_of_distributional_identity htime
  have hjoint : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f =
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth r fc (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) := rfl
  rw [hjoint]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.timeDerivative_coordinate_pullback ((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfc r).of_le (by norm_num)) z]
  rw [PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hfc hweak r (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)]
  rfl

private theorem tendstoUniformlyOn_jointSmooth_time_derivative
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {f h : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume) (hh : Integrable h volume)
    (hfcont : ContinuousOn f U) (hhcont : ContinuousOn h U)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z * fderiv ℝ φ z (0,1)) = -(∫ z, h z * φ z))
    (r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (hr : Tendsto (fun k => (r k).val) atTop (𝓝 0))
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    TendstoUniformlyOn (fun k => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) f) f atTop K ∧
    TendstoUniformlyOn (fun k z => fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) f) z (0,1)) h atTop K := by
  constructor
  · exact PParabolic.Equation.Internal.tendstoUniformlyOn_jointSmooth_of_continuousOn
      hU hK hKU hf hfcont hr
  · have hh1 : MemLp h 1 volume := memLp_one_iff_integrable.mpr hh
    have hconv := PParabolic.Equation.Internal.tendstoUniformlyOn_jointSmooth_of_continuousOn
      hU hK hKU hh1 hhcont hr
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    filter_upwards [hconv ε hε] with k hk
    intro z hz
    have hcomm := PParabolic.Equation.Internal.testTimeDerivative_jointSmooth_of_distributional_identity p hf htime (r k) z
    have hcomm_deriv : fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) f) z (0,1) = PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) h z := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using hcomm
    rw [hcomm_deriv]
    exact hk z hz

end Wiener
