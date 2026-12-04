/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SpatialLpMollification
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace Wiener
end Wiener

public section
open MeasureTheory
open scoped Convolution
namespace Wiener

private theorem sub_left_measurePreserving {n : ℕ} (x : PParabolic.Space n) :
    MeasurePreserving (fun y : PParabolic.Space n => x-y) volume volume := by
  simpa only [Function.comp_def, neg_sub] using
    (Measure.measurePreserving_neg (volume : Measure (PParabolic.Space n))).comp
      (measurePreserving_sub_right volume x)

/-- If `f` satisfies the almost-everywhere bound `hbound`, spatial convolution
preserves that absolute bound for every representative value. -/
theorem _root_.PParabolic.Analysis.Internal.spatial_mollification_preserves_ae_abs_bound
    {n : ℕ} (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume)
    {M : ℝ} (hbound : ∀ᵐ y ∂volume, |f y| ≤ M)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) :
    |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x| ≤ M := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hκcont : Continuous κ :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκc : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hκ0 : ∀ y, 0 ≤ κ y := PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r
  have hκi : (∫ y : PParabolic.Space n, κ y) = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  have hκint : Integrable κ volume := hκcont.integrable_of_hasCompactSupport hκc
  have hconv : MeasureTheory.ConvolutionExists κ f
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hf hκcont hκc
  have hI : Integrable (fun y : PParabolic.Space n => κ y * f (x-y)) volume := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv x
  have hmp := Wiener.sub_left_measurePreserving x
  have hshift : ∀ᵐ y ∂volume, |f (x-y)| ≤ M :=
    hmp.quasiMeasurePreserving.ae hbound
  have hpoint : ∀ᵐ y ∂volume, |κ y * f (x-y)| ≤ κ y * M := by
    filter_upwards [hshift] with y hy
    rw [abs_mul, abs_of_nonneg (hκ0 y)]
    exact mul_le_mul_of_nonneg_left hy (hκ0 y)
  calc
    |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x| =
        |∫ y : PParabolic.Space n, κ y * f (x-y)| := rfl
    _ ≤ ∫ y : PParabolic.Space n, |κ y * f (x-y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : PParabolic.Space n, κ y * M := integral_mono_ae hI.norm (hκint.mul_const M) hpoint
    _ = M := by rw [integral_mul_const, hκi, one_mul]

/-- If `f` is almost everywhere nonnegative (`hnonneg`), its spatial
mollification is nonnegative everywhere. -/
theorem _root_.PParabolic.Analysis.Internal.spatial_mollification_preserves_ae_nonneg
    {n : ℕ} (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume)
    (hnonneg : ∀ᵐ y ∂volume, 0 ≤ f y)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) :
    0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hκcont : Continuous κ :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκc : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hconv : MeasureTheory.ConvolutionExists κ f
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hf hκcont hκc
  have hI : Integrable (fun y : PParabolic.Space n => κ y * f (x-y)) volume := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv x
  have hmp := Wiener.sub_left_measurePreserving x
  have hshift : ∀ᵐ y ∂volume, 0 ≤ f (x-y) :=
    hmp.quasiMeasurePreserving.ae hnonneg
  have hprod : ∀ᵐ y ∂volume, 0 ≤ κ y * f (x-y) := by
    filter_upwards [hshift] with y hy
    exact mul_nonneg (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r y) hy
  change 0 ≤ ∫ y : PParabolic.Space n, κ y * f (x-y)
  exact integral_nonneg_of_ae hprod

end Wiener
end
