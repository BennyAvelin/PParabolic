/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.Analysis.SmoothApproximation.RangePreservingMollifier
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data

public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution
open ContinuousLinearMap

namespace Wiener.Resolutivity.Data

/-- Spatial mollification preserves each essential translation bound pointwise
and converges to the original profile in L² as the positive radius tends to
zero. The translation exceptional set may depend on the shift. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.mollifier_translation_bounds {n : ℕ} (u : PParabolic.Space n → ℝ)
    (hu : MemLp u 2 volume) (L : ℝ) (_hL : 0 ≤ L)
    (hshift : ∀ y : PParabolic.Space n, ∀ᵐ x ∂volume,
      |u (x+y)-u x| ≤ L*PParabolic.spatialLength y) :
    (∀ r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius, ∀ y x : PParabolic.Space n,
      |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u (x+y) -
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u x| ≤ L*PParabolic.spatialLength y) ∧
    Tendsto (fun r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u x-u x) 2 volume)
      (Filter.comap (fun r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => r.val)
        (nhdsWithin (0:ℝ) (Set.Ioi 0))) (𝓝 0) := by
  let p₂ : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hu₂ : MemLp u p₂.q volume := by
    simpa [p₂, PParabolic.Exponent.q] using hu
  have hbound (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (y x : PParabolic.Space n) :
      |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (fun z : PParabolic.Space n => u (z+y)-u z) x| ≤ L*PParabolic.spatialLength y := by
    have hd : MemLp (fun z : PParabolic.Space n => u (z+y)-u z) p₂.q volume := by
      have hy : MemLp (fun z : PParabolic.Space n => u (z+y)) p₂.q volume := by
        simpa only [sub_neg_eq_add] using
          (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_translate p₂ hu₂ (-y))
      exact hy.sub hu₂
    exact PParabolic.Analysis.Internal.spatial_mollification_preserves_ae_abs_bound p₂ hd (hshift y) r x
  have hidentity (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (y x : PParabolic.Space n) :
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (fun z : PParabolic.Space n => u (z+y)-u z) x =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u (x+y) -
          PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u x := by
    let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
    have hκcont : Continuous κ := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r |>.continuous
    have hκsupp : HasCompactSupport κ :=
      PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
    have hy : MemLp (fun z : PParabolic.Space n => u (z+y)) p₂.q volume := by
      simpa only [sub_neg_eq_add] using
        (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_translate p₂ hu₂ (-y))
    have hd : MemLp (fun z : PParabolic.Space n => u (z+y)-u z) p₂.q volume := hy.sub hu₂
    have hconv0 := PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p₂ hu₂
      hκcont hκsupp
    have hconvy := PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p₂ hy
      hκcont hκsupp
    have hconvd := PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p₂ hd
      hκcont hκsupp
    have hI1 : Integrable (fun z : PParabolic.Space n => κ z * u ((x+y)-z)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        hconv0 (x+y)
    have hI2 : Integrable (fun z : PParabolic.Space n => κ z * u (x-z)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        hconv0 x
    change (∫ z, κ z * (u (x-z+y)-u (x-z))) =
      (∫ z, κ z * u ((x+y)-z)) - (∫ z, κ z * u (x-z))
    have hpoint : (fun z : PParabolic.Space n => κ z * (u (x-z+y)-u (x-z))) =
        fun z => κ z * u ((x+y)-z) - κ z * u (x-z) := by
      funext z
      have hz : x-z+y = (x+y)-z := by abel
      rw [hz]
      ring
    rw [hpoint, integral_sub hI1 hI2]
  have hpoint (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (y x : PParabolic.Space n) :
      |PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u (x+y) -
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u x| ≤ L*PParabolic.spatialLength y := by
    rw [← hidentity r y x]
    exact hbound r y x
  let positiveRadiusFilter := Filter.comap
    (fun r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => r.val)
    (nhdsWithin (0:ℝ) (Set.Ioi 0))
  have hradius : Tendsto (fun r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => r.val)
      positiveRadiusFilter (𝓝 0) := by
    have hval : Tendsto (fun r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius => r.val)
        positiveRadiusFilter (nhdsWithin (0:ℝ) (Set.Ioi 0)) := Filter.map_comap_le
    exact hval.mono_right nhdsWithin_le_nhds
  have hconv : Tendsto (fun r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius =>
      eLpNorm (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u x-u x)
        p₂.q volume) positiveRadiusFilter (𝓝 0) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub
      (ι := PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (l := positiveRadiusFilter) p₂ hu₂
      (fun r => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous)
      (fun r => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
      (fun r => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r)
      (fun r => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r) hradius
      (fun r _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hx)
  refine ⟨?_, ?_⟩
  · intro r y x
    exact hpoint r y x
  · simpa [p₂, PParabolic.Exponent.q, positiveRadiusFilter] using hconv

end Wiener.Resolutivity.Data
