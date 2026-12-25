/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Local collar variant of spatial weak-gradient smoothing. -/
module

public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
public import PParabolic.FunctionSpaces.Sobolev.SpatialWeakGradientSmoothing
import Mathlib.Topology.MetricSpace.Bounded
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Local mollification with a geometric support guard, on original Sobolev data. -/

public section
open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution
noncomputable section
namespace Wiener.BoundaryTrace

/-- Inside a convolution collar, the original local product gradient is the derivative
of the actual smoothing of the zero-extended VALUE FIELD. This conditional helper
requires a geometric support guard, not a Sobolev extension assertion. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.fderiv_smooth_localized {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) {χ : PParabolic.Space n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (a : PParabolic.Space n)
    (hlocal : ∀ y ∈ tsupport χ, ‖a - y‖ ≤ r.val → y ∈ D) (i : Fin n) :
    fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator (fun y => χ y * u.toFun y))) a (PParabolic.FunctionSpaces.Internal.basisVec i) =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator (fun y => χ y * u.grad y i +
          u.toFun y * fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i))) a := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let F := D.indicator (fun y => χ y * u.toFun y)
  let H := fun y => χ y * u.grad y i + u.toFun y * fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hF : MemLp F p.q volume := (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p u.memLp hχ hcχ)
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  let θ : PParabolic.Space n → ℝ := fun y => κ (a - y)
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r
  have hcκ : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := hκ.comp (contDiff_const.sub contDiff_id)
  have hcθ : HasCompactSupport θ := hcκ.comp_homeomorph (Homeomorph.subLeft a)
  have hsθ : ∀ y ∈ tsupport θ, ‖a - y‖ ≤ r.val := by
    change tsupport θ ⊆ {y | ‖a - y‖ ≤ r.val}
    apply closure_minimal
    · intro y hy
      exact PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hy
    · exact isClosed_le (continuous_const.sub continuous_id).norm continuous_const
  have hs : tsupport (χ * θ) ⊆ D := by
    intro y hy
    exact hlocal y (tsupport_mul_subset_left hy) (hsθ y (tsupport_mul_subset_right hy))
  have hdθ (y : PParabolic.Space n) : fderiv ℝ θ y (PParabolic.FunctionSpaces.Internal.basisVec i) =
      -fderiv ℝ κ (a - y) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hin : HasFDerivAt (fun z : PParabolic.Space n => a - z)
        (-(ContinuousLinearMap.id ℝ (PParabolic.Space n))) y := by
      simpa only [sub_eq_add_neg, zero_add] using!
        (hasFDerivAt_const a y).sub (hasFDerivAt_id y)
    have hout := (hκ.differentiable (by norm_num)).differentiableAt.hasFDerivAt (x := a - y)
    have h : HasFDerivAt θ
        ((fderiv ℝ κ (a - y)).comp (-(ContinuousLinearMap.id ℝ (PParabolic.Space n)))) y := hout.comp y hin
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have hDχ : Continuous (fun y => fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDκ : Continuous (fun y => fderiv ℝ κ (a - y) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    ((hκ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)
  have hcDκ : HasCompactSupport (fun y => fderiv ℝ κ (a - y) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hcκ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).comp_homeomorph (Homeomorph.subLeft a)
  have hInt {f c : PParabolic.Space n → ℝ} (hf : MemLp f p.q (volume.restrict D))
      (hcont : Continuous c) (hc : HasCompactSupport c) :
      Integrable (fun y => f y * c y) (volume.restrict D) := by
    have hm : MemLp (fun y => c y * f y) p.q (volume.restrict D) :=
      ((hcont.memLp_of_hasCompactSupport hc).restrict D :
        MemLp c ∞ (volume.restrict D)).fun_mul hf
    simpa only [mul_comm] using MemLp.integrable (Fact.out : 1 ≤ p.q) hm
  have hA : Integrable (fun y => u.toFun y * (χ y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i)))
      (volume.restrict D) := hInt u.memLp (hχ.continuous.mul hDκ) hcDκ.mul_left
  have hB : Integrable (fun y => u.toFun y * (fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i) * θ y))
      (volume.restrict D) := hInt u.memLp (hDχ.mul hθ.continuous) hcθ.mul_left
  have hC : Integrable (fun y => u.grad y i * (χ y * θ y))
      (volume.restrict D) := hInt (u.gradMemLp i) (hχ.continuous.mul hθ.continuous) hcθ.mul_left
  have hprod (y : PParabolic.Space n) : fderiv ℝ (χ * θ) y (PParabolic.FunctionSpaces.Internal.basisVec i) =
      fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i) * θ y - χ y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [fderiv_mul (hχ.differentiable (by norm_num)).differentiableAt
      (hθ.differentiable (by norm_num)).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul, hdθ]
    ring
  have hw := u.hasWeakGradient i (χ * θ) (hχ.mul hθ) hcθ.mul_left hs
  simp_rw [hprod, mul_sub] at hw
  rw [integral_sub hB hA] at hw
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by ext; rfl
  have hul := hF.locallyIntegrable (Fact.out : 1 ≤ p.q)
  have hd := hcκ.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hul
    (hκ.of_le (by norm_num)) a
  have hsmooth : PParabolic.Analysis.Internal.SpatialLpMollification.smooth r F =
      F ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ := by
    rw [PParabolic.Analysis.Internal.SpatialLpMollification.smooth, ← convolution_flip, hflip]
  change fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r F) a (PParabolic.FunctionSpaces.Internal.basisVec i) =
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (D.indicator H) a
  rw [hsmooth, hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
    hul (hcκ.fderiv ℝ) (hκ.continuous_fderiv (by norm_num))]
  change (∫ y, F y * fderiv ℝ κ (a - y) (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  have hl : (∫ y, F y * fderiv ℝ κ (a - y) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ y in D, u.toFun y * (χ y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    have heq : (fun y => F y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        D.indicator (fun y => (χ y * u.toFun y) * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      funext y
      exact (indicator_mul_left D (fun y => χ y * u.toFun y)
        (fun y => fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i))).symm
    rw [heq, integral_indicator hD.measurableSet]
    congr 1
    funext y
    ring
  have hr : PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (D.indicator H) a =
      ∫ y in D, u.grad y i * (χ y * θ y) +
        u.toFun y * (fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i) * θ y) := by
    rw [PParabolic.Analysis.Internal.SpatialLpMollification.smooth, ← convolution_flip, hflip]
    change (∫ y, D.indicator H y * θ y) = _
    have heq : (fun y => D.indicator H y * θ y) = D.indicator (fun y => H y * θ y) := by
      funext y
      exact (indicator_mul_left D H θ).symm
    rw [heq, integral_indicator hD.measurableSet]
    congr 1
    funext y
    dsimp only [H]
    ring
  rw [hl, hr, integral_add hC hB]
  change (∫ y in D, u.toFun y * (χ y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i))) = _
  change (∫ y in D, u.toFun y * (fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i) * θ y)) -
    (∫ y in D, u.toFun y * (χ y * fderiv ℝ κ (a-y) (PParabolic.FunctionSpaces.Internal.basisVec i))) =
    -(∫ y in D, u.grad y i * (χ y * θ y)) at hw
  linarith only [hw]

end Wiener.BoundaryTrace
end
