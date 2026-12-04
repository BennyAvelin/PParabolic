/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.SmoothCap
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Module
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Literal classical gradients under affine orthogonal reflection. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Wiener.LocalEnergy.Singular
open SobolevTruncation

/-- The coordinate continuous linear part of the Euclidean reflection. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionLinear {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) :
    PParabolic.Space n →L[ℝ] PParabolic.Space n :=
  (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap.comp
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).toContinuousLinearEquiv.toContinuousLinearMap.comp (PParabolic.HilbertVec.ofVecL n))

private theorem hasFDerivAt_planeReflection {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (x : PParabolic.Space n) : HasFDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionLinear e he) x := by
  have h := ((PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionLinear e he).hasFDerivAt (x := x)).add_const (((2*a) • e).toVec)
  have heq : PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a =
      (fun y => PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionLinear e he y + ((2*a) • e).toVec) := by
    funext y
    rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_eq_affine e he a]
    rfl
  rw [heq]
  exact h

/-- The coordinate classical gradient is the Euclidean Riesz vector of the
actual Frechet derivative; no default maximum-norm gradient is substituted. -/
private theorem inner_smoothSpatialGradient {n : ℕ} (f : PParabolic.Space n → ℝ) (x : PParabolic.Space n)
    (v : PParabolic.HilbertVec n) :
    inner ℝ (PParabolic.FunctionSpaces.smoothSpatialGradient f x) v = fderiv ℝ f x v.toVec := by
  have hv : v.toVec = ∑ i, v i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, PParabolic.FunctionSpaces.Internal.basisVec_apply, smul_eq_mul, mul_ite,
      mul_one,mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => v i)]
    simp only [Finset.mem_univ,ite_true,PParabolic.HilbertVec.toVec]
  rw [hv,map_sum]
  simp only [map_smul,smul_eq_mul,PParabolic.FunctionSpaces.smoothSpatialGradient,PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection_involutive {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) :
    Function.Involutive (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he) :=
  (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).left_inv

/-- Orthogonal reflection transports the actual classical Euclidean gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_comp_planeReflection {n : ℕ} (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (a : ℝ) {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (f ∘ PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) x =
      PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.FunctionSpaces.smoothSpatialGradient f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [Wiener.LocalEnergy.Singular.inner_smoothSpatialGradient]
  have hd := ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x
    (Wiener.LocalEnergy.Singular.hasFDerivAt_planeReflection e he a x)
  rw [hd.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he v).toVec = _
  rw [← Wiener.LocalEnergy.Singular.inner_smoothSpatialGradient]
  have hi := (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).inner_map_map
    (PParabolic.FunctionSpaces.smoothSpatialGradient f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he v)
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection_involutive e he v] at hi
  exact hi.symm

/-- On the actual outer cap, the smooth approximant has its literal strict
one-sided scalar multiplier and reflected physical gradient difference. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_capPositiveApprox {n : ℕ} (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (a δ : ℝ) {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : PParabolic.Space n} (hx : a < inner ℝ (PParabolic.HilbertVec.ofVec x) e) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) x =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ (f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) •
        (PParabolic.FunctionSpaces.smoothSpatialGradient f x-PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.FunctionSpaces.smoothSpatialGradient f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))) := by
  have hinner : Continuous (fun y : PParabolic.Space n => inner ℝ (PParabolic.HilbertVec.ofVec y) e) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.inner continuous_const
  have hq : PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f =ᶠ[𝓝 x]
      (fun y => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (f y-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a y))) := by
    filter_upwards [(isOpen_lt continuous_const hinner).mem_nhds hx] with y hy
    exact if_pos hy
  have hd := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt 0 δ (f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))).comp_hasFDerivAt x
    (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).sub
      (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x
        (Wiener.LocalEnergy.Singular.hasFDerivAt_planeReflection e he a x)))
  have hder := (hd.congr_of_eventuallyEq hq).fderiv
  apply PiLp.ext
  intro i
  change fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hder]
  have hg := congrArg (fun v : PParabolic.HilbertVec n => v i)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_comp_planeReflection e he a hf x)
  change _ = PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ (f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) *
    ((PParabolic.FunctionSpaces.smoothSpatialGradient f x) i-(PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.FunctionSpaces.smoothSpatialGradient f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))) i)
  rw [← hg]
  have hdcomp := ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x
    (Wiener.LocalEnergy.Singular.hasFDerivAt_planeReflection e he a x)
  change _ = PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ (f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) *
    (fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-fderiv ℝ (f ∘ PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) x (PParabolic.FunctionSpaces.Internal.basisVec i))
  rw [hdcomp.fderiv]
  rfl

end Wiener.LocalEnergy.Singular
