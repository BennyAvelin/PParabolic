/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
namespace Wiener
end Wiener
namespace Wiener.SpatialLpMollification
end Wiener.SpatialLpMollification


/-! Classical derivatives of the literal global spatial mollification. -/

@[expose] public section

open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace Wiener.SpatialLpMollification

noncomputable section

private theorem scalar_lsmul_flip :
    (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext
  rfl

/-- The derivative commutes pointwise with spatial smoothing, using the original
full test-function definition of the weak derivative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply {n : ℕ} (p : PParabolic.Exponent) {u gi : PParabolic.Space n → ℝ}
    (hu : MemLp u p.q volume) {i : Fin n}
    (hw : PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i u gi) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) :
    (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = PParabolic.Analysis.Internal.SpatialLpMollification.smooth r gi x := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r
  have hcκ : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hul : LocallyIntegrable u volume := hu.locallyIntegrable Fact.out
  have hd := hcκ.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hul
    (hκ.of_le (by norm_num)) x
  have hsmooth : PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u = u ⋆[lsmul ℝ ℝ, volume] κ := by
    rw [PParabolic.Analysis.Internal.SpatialLpMollification.smooth, ← convolution_flip, Wiener.SpatialLpMollification.scalar_lsmul_flip]
  rw [hsmooth, hd.fderiv, convolution_precompR_apply (lsmul ℝ ℝ) hul
    (hcκ.fderiv ℝ) (hκ.continuous_fderiv (by norm_num))]
  let φ : PParabolic.Space n → ℝ := fun y => κ (x - y)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    hκ.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport φ :=
    hcκ.comp_homeomorph (Homeomorph.subLeft x)
  have hdφ (y : PParabolic.Space n) :
      (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i) = -(fderiv ℝ κ (x - y)) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hinner : HasFDerivAt (fun z : PParabolic.Space n => x - z)
        (-(ContinuousLinearMap.id ℝ (PParabolic.Space n))) y := by
      simpa only [sub_eq_add_neg, zero_add] using!
        (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    have houter : HasFDerivAt κ (fderiv ℝ κ (x - y)) (x - y) :=
      (hκ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have h : HasFDerivAt φ
        ((fderiv ℝ κ (x - y)).comp (-(ContinuousLinearMap.id ℝ (PParabolic.Space n)))) y :=
      houter.comp y hinner
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have hwφ := hw φ hφ hcφ (Set.subset_univ _)
  simp only [Measure.restrict_univ, hdφ] at hwφ
  change (∫ y, u y * (fderiv ℝ κ (x - y)) (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  have heq : (∫ y, u y * (fderiv ℝ κ (x - y)) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ y, gi y * κ (x - y) := by
    simpa only [mul_neg, integral_neg, neg_inj] using hwφ
  rw [heq]
  rw [PParabolic.Analysis.Internal.SpatialLpMollification.smooth, ← convolution_flip, Wiener.SpatialLpMollification.scalar_lsmul_flip]
  rfl

end
end Wiener.SpatialLpMollification
