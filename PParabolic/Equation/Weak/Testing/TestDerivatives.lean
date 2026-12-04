/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Continuation
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution

/-! Derivative identities for smooth joint space-time tests. -/

public section

open MeasureTheory
open scoped ENNReal Topology ContDiff

namespace PParabolic.Equation.LocalEnergy.Weak

/-- The spatial gradient of a smooth time slice is the spatial component of
the joint test gradient. -/
theorem smoothSpatialGradient_slice_eq_testSpatialGradient {n : ℕ}
    {v : PParabolic.Space n × ℝ → ℝ} (hv : Differentiable ℝ v)
    (x : PParabolic.Space n) (t : ℝ) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => v (y, t)) x =
      testSpatialGradient v (x, t) := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y : PParabolic.Space n => v (y, t)) x
      (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  let g : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have hg : HasFDerivAt g
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [g] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  rw [show (fun y : PParabolic.Space n => v (y, t)) = v ∘ g from rfl]
  rw [fderiv_comp x (hv (x, t)) hg.differentiableAt]
  simp [testSpatialGradient, g, hg.fderiv]

/-- A smooth joint scalar test has a continuously differentiable spatial test
gradient. -/
theorem contDiff_testSpatialGradient {n : ℕ}
    {v : PParabolic.Space n × ℝ → ℝ} (hv : ContDiff ℝ (∞ : ℕ∞ω) v) :
    ContDiff ℝ 1 (testSpatialGradient v) := by
  have hcoord (i : Fin n) : ContDiff ℝ 1
      (fun z : PParabolic.Space n × ℝ =>
        fderiv ℝ v z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) := by
    exact (hv.contDiff_fderiv_apply (by
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_id.prodMk contDiff_const)
  have hpi : ContDiff ℝ 1
      (fun z : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ v z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) := by
    exact (contDiff_pi).2 hcoord
  change ContDiff ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘ fun z => fun i : Fin n =>
      fderiv ℝ v z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
  exact PParabolic.HilbertVec.ofVecL n |>.contDiff.comp hpi

/-- The spatial test gradient commutes with multiplication by a constant. -/
theorem testSpatialGradient_const_smul {n : ℕ}
    (a : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (z : PParabolic.Space n × ℝ) :
    testSpatialGradient (a • φ) z = a • testSpatialGradient φ z := by
  unfold testSpatialGradient
  rw [fderiv_const_smul (hφ.differentiable (by simp) z)]
  rfl

/-- The time test derivative commutes with multiplication by a constant. -/
theorem testTimeDerivative_const_smul {n : ℕ}
    (a : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (z : PParabolic.Space n × ℝ) :
    testTimeDerivative (a • φ) z = a * testTimeDerivative φ z := by
  change (fderiv ℝ (a • φ) z) (0, 1) = _
  rw [fderiv_const_smul (hφ.differentiable (by simp) z)]
  rfl

/-- The extended-real spatial gradient energy scales by the absolute value of
the constant to the test exponent. -/
theorem lintegral_norm_testSpatialGradient_const_smul {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b c : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) :
    (∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖testSpatialGradient (c • ψ) z‖ ^ p.val) =
    ENNReal.ofReal (|c| ^ p.val) *
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal ‖testSpatialGradient ψ z‖ ^ p.val) := by
  let G : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ‖testSpatialGradient ψ z‖ ^ p.val
  have hG : Measurable G := by
    have hgrad : Continuous (testSpatialGradient ψ) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
        (hψ.of_le (by norm_num))
    have hnorm : Continuous fun z => ‖testSpatialGradient ψ z‖ := hgrad.norm
    have hofReal : Measurable fun z =>
        ENNReal.ofReal ‖testSpatialGradient ψ z‖ :=
      ENNReal.measurable_ofReal.comp hnorm.measurable
    exact hofReal.pow_const p.val
  change (∫⁻ z, ENNReal.ofReal
      ‖testSpatialGradient (c • ψ) z‖ ^ p.val
      ∂volume.restrict (PParabolic.GeneralReference.continuation D b)) = _
  calc
    _ = ∫⁻ z, ENNReal.ofReal (|c| ^ p.val) * G z
        ∂volume.restrict (PParabolic.GeneralReference.continuation D b) := by
      apply lintegral_congr_ae
      filter_upwards with z
      rw [testSpatialGradient_const_smul c ψ hψ z, norm_smul,
        Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (abs_nonneg c) (norm_nonneg _)) p.pos.le]
      rw [Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ENNReal.ofReal_mul
        (Real.rpow_nonneg (abs_nonneg c) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    _ = ENNReal.ofReal (|c| ^ p.val) *
        ∫⁻ z, G z ∂volume.restrict (PParabolic.GeneralReference.continuation D b) :=
      lintegral_const_mul _ hG
    _ = _ := by rfl

/-- The time test derivative obeys the product rule for a time-only factor. -/
theorem testTimeDerivative_mul_time {n : ℕ}
    (χ : ℝ → ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (z : PParabolic.Space n × ℝ) :
    testTimeDerivative (fun y => χ y.2 * v y) z =
      deriv χ z.2 * v z + χ z.2 * testTimeDerivative v z := by
  have hχd : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z :=
    (hχ.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hvd : DifferentiableAt ℝ v z := hv.differentiable (by simp) z
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => χ y.2) * v) z) (0, 1) = _
  have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z =
      (fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hχ.differentiable (by simp)).differentiableAt differentiableAt_snd)
  rw [fderiv_mul hχd hvd, hdf]
  change χ z.2 * (fderiv ℝ v z) (0, 1) +
      v z * (fderiv ℝ χ z.2) 1 = _
  rw [fderiv_apply_one_eq_deriv]
  change χ z.2 * testTimeDerivative v z + v z * deriv χ z.2 = _
  ring

/-- The spatial test gradient is multiplied by the time factor when a smooth
test is multiplied by a time-only function. -/
theorem testSpatialGradient_mul_time {n : ℕ}
    (χ : ℝ → ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (z : PParabolic.Space n × ℝ) :
    testSpatialGradient (fun y => χ y.2 * v y) z =
      χ z.2 • testSpatialGradient v z := by
  apply PiLp.ext
  intro i
  have hχd : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z :=
    (hχ.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hvd : DifferentiableAt ℝ v z := hv.differentiable (by simp) z
  have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z =
      (fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hχ.differentiable (by simp)).differentiableAt differentiableAt_snd)
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => χ y.2) * v) z)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_mul hχd hvd, hdf]
  change χ z.2 * (fderiv ℝ v z)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) +
    v z * (fderiv ℝ χ z.2) 0 = _
  rw [map_zero, mul_zero, add_zero]
  rfl

end PParabolic.Equation.LocalEnergy.Weak
