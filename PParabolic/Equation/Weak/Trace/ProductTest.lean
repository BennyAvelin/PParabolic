/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Equation.Weak.Trace.Profile
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Literal compact product tests in the joint weak equation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Trace

variable {n : ℕ}

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ψ : PParabolic.Space n → ℝ) (φ : ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  ψ y.1 * φ y.2

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest {ψ : PParabolic.Space n → ℝ} {φ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) :=
  (hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest {ψ : PParabolic.Space n → ℝ} {φ : ℝ → ℝ} :
    tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) ⊆ tsupport ψ ×ˢ tsupport φ := by
  apply closure_minimal _ ((isClosed_tsupport ψ).prod (isClosed_tsupport φ))
  intro y hy
  exact ⟨subset_tsupport ψ (mul_ne_zero_iff.mp hy).1,
    subset_tsupport φ (mul_ne_zero_iff.mp hy).2⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest {ψ : PParabolic.Space n → ℝ} {φ : ℝ → ℝ}
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ) :
    HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) :=
  (hcψ.isCompact.prod hcφ.isCompact).of_isClosed_subset
    (isClosed_tsupport _) PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative {ψ : PParabolic.Space n → ℝ} {φ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) y = ψ y.1 * deriv φ y.2 := by
  have hf : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => ψ y.1) y :=
    (hψ.differentiable (by simp)).differentiableAt.comp y differentiableAt_fst
  have hg : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => φ y.2) y :=
    (hφ.differentiable (by simp)).differentiableAt.comp y differentiableAt_snd
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => ψ y.1) * (fun y => φ y.2)) y) (0, 1) = _
  have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => ψ y.1) y =
      (fderiv ℝ ψ y.1).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_fst, Function.comp_def] using
      (fderiv_comp y (hψ.differentiable (by simp)).differentiableAt differentiableAt_fst)
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ y.2) y =
      (fderiv ℝ φ y.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp y (hφ.differentiable (by simp)).differentiableAt differentiableAt_snd)
  rw [fderiv_mul hf hg, hdf, hdt]
  change ψ y.1 * (fderiv ℝ φ y.2) 1 + φ y.2 * (fderiv ℝ ψ y.1) 0 = _
  rw [map_zero, mul_zero, add_zero, fderiv_apply_one_eq_deriv]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient {ψ : PParabolic.Space n → ℝ} {φ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) y = φ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1 := by
  have hf : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => ψ y.1) y :=
    (hψ.differentiable (by simp)).differentiableAt.comp y differentiableAt_fst
  have hg : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => φ y.2) y :=
    (hφ.differentiable (by simp)).differentiableAt.comp y differentiableAt_snd
  apply PiLp.ext
  intro i
  unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest PParabolic.FunctionSpaces.smoothSpatialGradient
  simp only [PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => ψ y.1) * (fun y => φ y.2)) y) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => ψ y.1) y =
      (fderiv ℝ ψ y.1).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_fst, Function.comp_def] using
      (fderiv_comp y (hψ.differentiable (by simp)).differentiableAt differentiableAt_fst)
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ y.2) y =
      (fderiv ℝ φ y.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp y (hφ.differentiable (by simp)).differentiableAt differentiableAt_snd)
  rw [fderiv_mul hf hg, hdf, hdt]
  change ψ y.1 * (fderiv ℝ φ y.2) 0 + φ y.2 * (fderiv ℝ ψ y.1) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [map_zero, mul_zero, zero_add]

/-- Physical product gradient, including zeros of either factor. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.smoothSpatialGradient_mul {q ψ : PParabolic.Space n → ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (q * ψ) x =
      q x • PParabolic.FunctionSpaces.smoothSpatialGradient ψ x + ψ x • PParabolic.FunctionSpaces.smoothSpatialGradient q x := by
  apply PiLp.ext
  intro i
  simp only [PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.HilbertVec.ofVec, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_mul (hq.differentiable (by simp)).differentiableAt
    (hψ.differentiable (by simp)).differentiableAt]
  rfl

/-- The actual joint PDE gives its separated smooth identity. Full energy on
this inner cylinder is used solely for Fubini, and is derived locally upstream. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_identity {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo b T) :
    (∫ t in Ioo b T, (∫ x, V (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t) =
      ∫ t in Ioo b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let f : PParabolic.Space n × ℝ → ℝ := fun y => V y * (ψ y.1 * deriv φ y.2)
  let g : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
    (φ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1)
  have hψtop : MemLp ψ ∞ (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  have hφtop : MemLp φ ∞ (volume.restrict (Ioo b T)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict _
  have hφ'top : MemLp (deriv φ) ∞ (volume.restrict (Ioo b T)) :=
    ((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcφ.deriv).restrict _
  have hft : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have ht := (hE.value_memLp.integrable p.q_one_lt.le).smul_of_top_right
      ((hψtop.comp_fst _).mul (hφ'top.comp_snd _))
    apply ht.congr
    filter_upwards with y
    change (deriv φ y.2 * ψ y.1) * V y = V y * (ψ y.1 * deriv φ y.2)
    ring
  have hgt : Integrable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp)
      ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).comp_fst _ |>.smul (hφtop.comp_snd _))
  let Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hψ hφ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcψ hcφ,
      fun y hy => ⟨hsψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).1, hsφ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩⟩
  have heq : (∫ y, -f y + g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
    convert h.equation Φ using 1
    apply integral_congr_ae
    filter_upwards with y
    change -f y + g y = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) y
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hψ hφ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hψ hφ]
    dsimp [f, g]
    ring
  rw [show (∫ y, -f y + g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      -(∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) + ∫ y, g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T by
    simpa only [Pi.neg_apply, integral_neg] using (integral_add hft.neg hgt)] at heq
  have hfg : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    linarith only [heq]
  change (∫ y, f y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))) =
    ∫ y, g y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T)) at hfg
  rw [integral_prod_symm f hft, integral_prod_symm g hgt] at hfg
  convert hfg using 1
  · apply integral_congr_ae
    filter_upwards with t
    rw [← integral_mul_const]
    congr 1
    funext x
    dsimp [f]
    ring
  · apply integral_congr_ae
    filter_upwards with t
    rw [← integral_mul_const]
    congr 1
    funext x
    dsimp [g]
    rw [inner_smul_right]
    ring

end Wiener.LocalEnergy.Weak.Trace
end
