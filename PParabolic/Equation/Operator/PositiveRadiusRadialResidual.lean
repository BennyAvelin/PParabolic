/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Operator.ClassicalResidual
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Positive-radius radial calculus and the local smooth-to-weak bridge. -/

@[expose] public section

open MeasureTheory
open Filter
open scoped Topology
open scoped ContDiff

noncomputable section

namespace PParabolic.Equation.Internal

/-- The spatial gradient of a radial scalar profile. -/
def radialSliceGradient {n : ℕ} (f : ℝ → ℝ) (x : PParabolic.Space n) :
    PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec
    (fun i : Fin n => fderiv ℝ (fun y : PParabolic.Space n => f (PParabolic.spatialLength y)) x
      (PParabolic.FunctionSpaces.Internal.basisVec i))

/-- At positive radius, the radial gradient is the usual radial multiple. -/
theorem radialSliceGradient_eq {n : ℕ} (f : ℝ → ℝ) (x : PParabolic.Space n)
    (hr : 0 < PParabolic.spatialLength x) (hf : DifferentiableAt ℝ f (PParabolic.spatialLength x)) :
    radialSliceGradient f x =
      (deriv f (PParabolic.spatialLength x) / PParabolic.spatialLength x) •
        PParabolic.HilbertVec.ofVec x := by
  apply PiLp.ext
  intro i
  have hlen := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hr
  have hcomp := hf.hasDerivAt.comp_hasFDerivAt x hlen
  change fderiv ℝ (f ∘ PParabolic.spatialLength) x
      (PParabolic.FunctionSpaces.Internal.basisVec i) =
    (deriv f (PParabolic.spatialLength x) / PParabolic.spatialLength x) * x i
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    PParabolic.HilbertVec.ofVecL_apply]
  rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
  simp only [PParabolic.Analysis.Internal.spatialPairing,
    PParabolic.FunctionSpaces.Internal.basisVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp [ne_of_gt hr]

private theorem hasDerivAt_abs_rpow_mul {g : ℝ → ℝ} {g' x α : ℝ}
    (hg : HasDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasDerivAt (fun s => |g s| ^ α * g s)
      ((α + 1) * |g x| ^ α * g') x := by
  have hAbs := (hasDerivAt_abs hg0).comp x hg
  have hpow := hAbs.rpow_const (p := α) (Or.inl (abs_ne_zero.mpr hg0))
  have hmul := hpow.mul hg
  have hbase : |g x| * |g x| ^ (α - 1) = |g x| ^ α := by
    calc
      |g x| * |g x| ^ (α - 1) = |g x| ^ (α - 1) * |g x| := by ring
      _ = |g x| ^ α := by
        calc
          |g x| ^ (α - 1) * |g x| =
              |g x| ^ (α - 1) * |g x| ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = |g x| ^ ((α - 1) + 1) :=
            (Real.rpow_add (abs_pos.mpr hg0) (α - 1) 1).symm
          _ = |g x| ^ α := by congr 1 <;> ring
  apply hmul.congr_deriv
  calc
    ((SignType.sign (g x) : ℝ) * g') * α * |g x| ^ (α - 1) * g x +
        |g x| ^ α * g' =
        α * g' * ((SignType.sign (g x) : ℝ) * g x) *
          |g x| ^ (α - 1) + |g x| ^ α * g' := by ring
    _ = α * g' * (|g x| * |g x| ^ (α - 1)) + |g x| ^ α * g' := by
      rw [sign_mul_self]
      ring
    _ = (α + 1) * |g x| ^ α * g' := by rw [hbase]; ring

end PParabolic.Equation.Internal

namespace PParabolic.Equation

/-- For the heat exponent, the positive-radius radial Laplacian has its usual
one-dimensional form under smoothness near the radius in question. -/
theorem spatialDivergence_pFlux_radial_heat_local {n : ℕ} {f : ℝ → ℝ}
    {x : PParabolic.Space n}
    (hf : ContDiffAt ℝ 1 f (PParabolic.spatialLength x))
    (hr : 0 < PParabolic.spatialLength x)
    (h2 : HasDerivAt (deriv f) (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x)) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux ⟨2, by norm_num⟩
          (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      deriv (deriv f) (PParabolic.spatialLength x) +
          ((n : ℝ) - 1) / PParabolic.spatialLength x * deriv f (PParabolic.spatialLength x) := by
  let r := PParabolic.spatialLength x
  let A : ℝ → ℝ := fun s => deriv f s / s
  have hrne : r ≠ 0 := ne_of_gt hr
  have hA : HasDerivAt A
      ((deriv (deriv f) r * id r - deriv f r * 1) / (id r) ^ 2) r := by
    dsimp [A]
    change HasDerivAt (deriv f / id)
      ((deriv (deriv f) r * id r - deriv f r * 1) / (id r) ^ 2) r
    exact h2.div (hasDerivAt_id r) hrne
  let p2 : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hfluxTwo (g : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p2 g = g := by
    simp [PParabolic.Equation.pFlux, p2]
  have hlengthContinuous : Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
    rw [show PParabolic.spatialLength =
        (fun y : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec y‖) from by
          funext y
          exact PParabolic.Analysis.spatialLength_eq_norm y]
    simpa only [PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlengthContinuous.continuousAt.eventually (Ioi_mem_nhds hr)
  have hdiffNear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      DifferentiableAt ℝ f (PParabolic.spatialLength y) :=
    hlengthContinuous.continuousAt.eventually
      ((hf.eventually (by norm_num)).mono fun _ hs => hs.differentiableAt_one)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n =>
        PParabolic.Equation.pFlux p2
          (PParabolic.Equation.Internal.radialSliceGradient f y) i) =ᶠ[𝓝 x]
      (fun y => A (PParabolic.spatialLength y) * y i) := by
    filter_upwards [hnear, hdiffNear] with y hy hfy
    have hgrad := PParabolic.Equation.Internal.radialSliceGradient_eq f y hy hfy
    rw [hfluxTwo, hgrad]
    simp [A, smul_eq_mul, PParabolic.HilbertVec.ofVec]
  have hdiv :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.divergence_radial_coefficient
      (A := A) hr hA
  change (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
    PParabolic.Equation.pFlux p2
      (PParabolic.Equation.Internal.radialSliceGradient f y) i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  calc
    _ = ∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
        A (PParabolic.spatialLength y) * y i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
        L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
    _ = _ := by
      rw [hdiv]
      dsimp [A, r]
      field_simp [hrne]
      ring

/-- The globally smooth form is retained for existing consumers. -/
theorem spatialDivergence_pFlux_radial_heat {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {x : PParabolic.Space n}
    (hr : 0 < PParabolic.spatialLength x)
    (h2 : HasDerivAt (deriv f) (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x)) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux ⟨2, by norm_num⟩
          (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      deriv (deriv f) (PParabolic.spatialLength x) +
          ((n : ℝ) - 1) / PParabolic.spatialLength x * deriv f (PParabolic.spatialLength x) := by
  exact spatialDivergence_pFlux_radial_heat_local hf.contDiffAt hr h2

/-- At positive radius and nonzero radial derivative, the p-flux divergence
has the source's one-dimensional radial formula. -/
theorem spatialDivergence_pFlux_radial_local {n : ℕ} (p : PParabolic.Exponent)
    {f : ℝ → ℝ} {x : PParabolic.Space n}
    (hf : ContDiffAt ℝ 1 f (PParabolic.spatialLength x))
    (hr : 0 < PParabolic.spatialLength x)
    (h2 : HasDerivAt (deriv f) (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x))
    (hf' : deriv f (PParabolic.spatialLength x) ≠ 0) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      |deriv f (PParabolic.spatialLength x)| ^ (p.val - 2) *
        ((p.val - 1) * deriv (deriv f) (PParabolic.spatialLength x) +
          ((n : ℝ) - 1) * deriv f (PParabolic.spatialLength x) /
            PParabolic.spatialLength x) := by
  let r := PParabolic.spatialLength x
  let q : ℝ → ℝ := fun s => |deriv f s| ^ (p.val - 2) * deriv f s
  let A : ℝ → ℝ := (fun s => q s) / id
  have hrne : r ≠ 0 := ne_of_gt hr
  have hq := PParabolic.Equation.Internal.hasDerivAt_abs_rpow_mul
    (α := p.val - 2) h2 hf'
  have hA := hq.div (hasDerivAt_id r) hrne
  have hlengthContinuous : Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
    rw [show PParabolic.spatialLength =
        (fun y : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec y‖) from by
          funext y
          exact PParabolic.Analysis.spatialLength_eq_norm y]
    simpa only [PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlengthContinuous.continuousAt.eventually (Ioi_mem_nhds hr)
  have hdiffNear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      DifferentiableAt ℝ f (PParabolic.spatialLength y) :=
    hlengthContinuous.continuousAt.eventually
      ((hf.eventually (by norm_num)).mono fun _ hs => hs.differentiableAt_one)
  have hfluxCoordinate (i : Fin n) :
      (fun y : PParabolic.Space n =>
        PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient f y) i) =ᶠ[𝓝 x]
      (fun y => A (PParabolic.spatialLength y) * y i) := by
    filter_upwards [hnear, hdiffNear] with y hy hfy
    have hgrad := PParabolic.Equation.Internal.radialSliceGradient_eq f y hy hfy
    have hnorm :
        ‖PParabolic.Equation.Internal.radialSliceGradient f y‖ =
          |deriv f (PParabolic.spatialLength y)| := by
      rw [hgrad, norm_smul, ← PParabolic.Analysis.spatialLength_eq_norm,
        Real.norm_eq_abs, abs_div, abs_of_pos hy]
      field_simp [ne_of_gt hy]
    rw [PParabolic.Equation.pFlux, hnorm, hgrad]
    simp only [smul_smul, PParabolic.HilbertVec.ofVec]
    dsimp [A, q]
    field_simp [ne_of_gt hy]
  have hdiv :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.divergence_radial_coefficient hr hA
  change (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
    PParabolic.Equation.pFlux p
      (PParabolic.Equation.Internal.radialSliceGradient f y) i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  calc
    _ = ∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
        A (PParabolic.spatialLength y) * y i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
        L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hfluxCoordinate i).fderiv_eq
    _ = _ := by
      rw [hdiv]
      dsimp [A, q]
      field_simp [hrne]
      ring

/-- The globally smooth form is retained for existing consumers. -/
theorem spatialDivergence_pFlux_radial {n : ℕ} (p : PParabolic.Exponent)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {x : PParabolic.Space n}
    (hr : 0 < PParabolic.spatialLength x)
    (h2 : HasDerivAt (deriv f) (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x))
    (hf' : deriv f (PParabolic.spatialLength x) ≠ 0) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      |deriv f (PParabolic.spatialLength x)| ^ (p.val - 2) *
        ((p.val - 1) * deriv (deriv f) (PParabolic.spatialLength x) +
          ((n : ℝ) - 1) * deriv f (PParabolic.spatialLength x) /
            PParabolic.spatialLength x) := by
  exact spatialDivergence_pFlux_radial_local p hf.contDiffAt hr h2 hf'

/-- A smooth profile whose classical residual is nonnegative is a weak
supersolution by the source local integration by parts argument. -/
theorem smooth_to_weak_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ y ∈ U, ContDiffAt ℝ 1 f y)
    (hflux : ∀ y ∈ U, ContDiffAt ℝ 1
      (fun z => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) y)
    (hsign : ∀ᵐ y ∂volume.restrict U,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, y.2)) i)
            y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) :
    PParabolic.IsWeakSupersolutionWith p U f
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.raw_supersolution_of_local_classical
    p U hU f hf hflux hsign

#print axioms PParabolic.Equation.Internal.radialSliceGradient_eq
#print axioms PParabolic.Equation.spatialDivergence_pFlux_radial_heat
#print axioms PParabolic.Equation.spatialDivergence_pFlux_radial
#print axioms PParabolic.Equation.smooth_to_weak_supersolution

end PParabolic.Equation
