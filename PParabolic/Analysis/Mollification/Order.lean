/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space

/-! Order estimates for spatial mollification. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution

noncomputable section

namespace PParabolic.Analysis

/-- Convolution preserves a constant indicator lower bound for a nonnegative
`Lp` representative after zero extension from an open set. -/
theorem integral_kernel_indicator_le_smooth_of_ae_le
    {n : ℕ} (p : PParabolic.Exponent) {D B : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hB : MeasurableSet B) (hBD : B ⊆ D)
    (v : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (c : ℝ) (hc : 0 ≤ c)
    (hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v x)
    (hmajor : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      B.indicator (fun _ : PParabolic.Space n => c) x ≤ v x)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (x : PParabolic.Space n) :
    (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y *
      B.indicator (fun _ : PParabolic.Space n => c) (x-y)) ≤
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator (v : PParabolic.Space n → ℝ)) x := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  let f : PParabolic.Space n → ℝ := D.indicator (v : PParabolic.Space n → ℝ)
  let g : PParabolic.Space n → ℝ :=
    B.indicator (fun _ : PParabolic.Space n => c)
  have hf : MemLp f p.q volume := by
    rw [show f = D.indicator (v : PParabolic.Space n → ℝ) by rfl,
      memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet]
    simpa [PParabolic.FunctionSpaces.spatialMeasure] using (Lp.memLp v)
  have hconv :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp
      p hf (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
      (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
  have hleftInt : Integrable (fun y => κ y * f (x-y)) volume := by
    simpa only [κ, f, ConvolutionExistsAt,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv x
  have hκint : Integrable κ volume := by
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
      |>.integrable_of_hasCompactSupport
        (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
  have hgmeas : Measurable (fun y : PParabolic.Space n => g (x-y)) := by
    apply (Measurable.indicator measurable_const hB).comp
    exact measurable_const.sub measurable_id
  have hgbound : ∀ᵐ y ∂volume, ‖g (x-y)‖ ≤ |c| := by
    filter_upwards with y
    by_cases hy : x-y ∈ B
    · simp [g, hy, abs_of_nonneg hc]
    · simp [g, hy]
  have hrightInt : Integrable (fun y => κ y * g (x-y)) volume :=
    hκint.mul_bdd hgmeas.aestronglyMeasurable hgbound
  have hnonnegVol : ∀ᵐ z ∂volume, z ∈ D → 0 ≤ (v : PParabolic.Space n → ℝ) z :=
    (ae_restrict_iff' hD.measurableSet).1 hnonneg
  have hmajorVol : ∀ᵐ z ∂volume, z ∈ D →
      B.indicator (fun _ : PParabolic.Space n => c) z ≤ v z :=
    (ae_restrict_iff' hD.measurableSet).1 hmajor
  have hpointZ : ∀ᵐ z ∂volume, g z ≤ f z := by
    filter_upwards [hnonnegVol, hmajorVol] with z hnonnegZ hmajorZ
    by_cases hzB : z ∈ B
    · have hzD : z ∈ D := hBD hzB
      have hv : c ≤ v z := by
        simpa [Set.indicator_of_mem hzB] using hmajorZ hzD
      simpa [g, f, hzB, hzD] using hv
    · change B.indicator (fun _ : PParabolic.Space n => c) z ≤
        D.indicator (v : PParabolic.Space n → ℝ) z
      by_cases hzD : z ∈ D
      · have hv : 0 ≤ v z := hnonnegZ hzD
        simpa [g, f, hzB, hzD] using hv
      · simp [hzB, hzD]
  have hpoint : (fun y => g (x-y)) ≤ᵐ[volume] (fun y => f (x-y)) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hpointZ
  have hmul : (fun y => κ y * g (x-y)) ≤ᵐ[volume]
      (fun y => κ y * f (x-y)) := by
    filter_upwards [hpoint] with y hy
    exact mul_le_mul_of_nonneg_left hy
      (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r y)
  calc
    (∫ y, κ y * g (x-y)) ≤ ∫ y, κ y * f (x-y) :=
      integral_mono_ae hrightInt hleftInt hmul
    _ = PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator (v : PParabolic.Space n → ℝ)) x := by
      simp [κ, f, PParabolic.Analysis.Internal.SpatialLpMollification.smooth,
        convolution_def]

end PParabolic.Analysis
