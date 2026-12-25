/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Analysis.SpatialLpMollification
import PParabolic.Equation.Weak.Density.Coordinates
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology Convolution
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c29_sourceGeometry_measure_eq_volume_restrict {n : ℕ}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    g.μ = volume.restrict g.Q := by
  change (volume.restrict g.D).prod (volume.restrict (Set.Ioo 0 g.T)) =
    volume.restrict (g.D ×ˢ Set.Ioo 0 g.T)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private def c29AmbientExtension {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) : PParabolic.Space (n+1) → PParabolic.HilbertVec n :=
  fun y => (g.Q.indicator (fun z => a z))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)

private theorem c29AmbientExtension_memLp {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    MemLp (c29AmbientExtension p g a) p.q volume := by
  let μ := volume.restrict g.Q
  have hμ : g.μ = μ := by
    simpa only [μ] using c29_sourceGeometry_measure_eq_volume_restrict g
  have hQopen : IsOpen g.Q := by
    dsimp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.Q]
    exact (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius).prod isOpen_Ioo
  have hQmeas : MeasurableSet g.Q := hQopen.measurableSet
  have ha : MemLp (fun y => a y) p.q μ := by
    simpa only [← hμ] using (Lp.memLp a)
  have hprod : MemLp (g.Q.indicator (fun z => a z)) p.q volume :=
    (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 ha
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hprod

private def c29SmoothBackgroundAt {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (k : ℕ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g := by
  let f := c29AmbientExtension p g a
  let r := PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k
  have hf : MemLp f p.q volume := c29AmbientExtension_memLp p g a
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hf r).comp
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.contDiff
  have hFM : MemLp F p.q (volume.restrict g.Q) := by
    have hGlobal := PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hf r
    have hProd := hGlobal.comp_measurePreserving
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
    exact hProd.mono_measure (Measure.restrict_le_self (s := g.Q))
  have hμ : g.μ = volume.restrict g.Q :=
    c29_sourceGeometry_measure_eq_volume_restrict g
  exact
    { neighborhood := Set.univ
      isOpen_neighborhood := isOpen_univ
      field := F
      smooth := hF.contDiffOn
      covers := Set.subset_univ _
      memLp := hμ.symm ▸ hFM }

private theorem c29SmoothBackground_field_eq {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (k : ℕ)
    (z : PParabolic.Space n × ℝ) :
    (c29SmoothBackgroundAt p g a k).field z =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (c29AmbientExtension p g a)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) := rfl

private theorem c29SmoothBackground_ae_Q {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (_a : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    ∀ᵐ z ∂g.μ, z ∈ g.Q := by
  rw [c29_sourceGeometry_measure_eq_volume_restrict]
  exact self_mem_ae_restrict (by
    have hQopen : IsOpen g.Q := by
      dsimp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.Q]
      exact (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius).prod isOpen_Ioo
    exact hQopen.measurableSet)

private theorem c29SmoothBackground_error_le {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (k : ℕ) :
    eLpNorm (fun z => (c29SmoothBackgroundAt p g a k).field z - a z) p.q g.μ ≤
      eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (c29AmbientExtension p g a) y - c29AmbientExtension p g a y) p.q volume := by
  let F := c29SmoothBackgroundAt p g a k
  let f := c29AmbientExtension p g a
  have hQae := c29SmoothBackground_ae_Q p g a
  have hμle : g.μ ≤ volume := by
    rw [c29_sourceGeometry_measure_eq_volume_restrict]
    exact Measure.restrict_le_self
  have hlocalEq : (fun z => F.field z - a z) =ᵐ[g.μ]
      (fun z => F.field z - (g.Q.indicator (fun y => a y)) z) := by
    filter_upwards [hQae] with z hz
    simp [hz]
  have hmono : eLpNorm (fun z => F.field z - (g.Q.indicator (fun y => a y)) z)
      p.q g.μ ≤
      eLpNorm (fun z => F.field z - (g.Q.indicator (fun y => a y)) z) p.q volume :=
    eLpNorm_mono_measure _ hμle
  have hpull : (fun z => F.field z - (g.Q.indicator (fun y => a y)) z) = fun z =>
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f - f)
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) := by
    funext z
    rw [c29SmoothBackground_field_eq]
    simp [f, c29AmbientExtension]
  calc
    eLpNorm (fun z => F.field z - a z) p.q g.μ =
        eLpNorm (fun z => F.field z - (g.Q.indicator (fun y => a y)) z) p.q g.μ :=
      eLpNorm_congr_ae hlocalEq
    _ ≤ eLpNorm (fun z => F.field z - (g.Q.indicator (fun y => a y)) z) p.q volume := hmono
    _ = eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f y - f y) p.q volume := by
      rw [hpull]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
        (q := p.q)
        ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p
          (c29AmbientExtension_memLp p g a)
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).sub
            (c29AmbientExtension_memLp p g a)).aestronglyMeasurable

private theorem c29SmoothBackground_norm_eq_eLpNorm {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (k : ℕ) :
    ‖(c29SmoothBackgroundAt p g a k).coefficient - a‖ =
      (eLpNorm (fun z => (c29SmoothBackgroundAt p g a k).field z - a z)
        p.q g.μ).toReal := by
  rw [Lp.norm_def]
  have hcoeff := (c29SmoothBackgroundAt p g a k).memLp.coeFn_toLp
  have hsub := Lp.coeFn_sub (c29SmoothBackgroundAt p g a k).coefficient a
  have hdiff : (fun z => ((c29SmoothBackgroundAt p g a k).coefficient - a) z) =ᵐ[g.μ]
      (fun z => (c29SmoothBackgroundAt p g a k).field z - a z) := by
    filter_upwards [hcoeff, hsub] with z hz hsubz
    calc
      ((c29SmoothBackgroundAt p g a k).coefficient - a) z =
          (c29SmoothBackgroundAt p g a k).coefficient z - a z := hsubz
      _ = (c29SmoothBackgroundAt p g a k).field z - a z := by
        have hz' : (c29SmoothBackgroundAt p g a k).coefficient z =
            (c29SmoothBackgroundAt p g a k).field z := by
          simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground.coefficient] using hz
        exact congrArg (fun x : PParabolic.HilbertVec n => x - a z) hz'
  rw [eLpNorm_congr_ae hdiff]

private theorem c29SourceApprox_tendsto {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    Tendsto (fun k => (c29SmoothBackgroundAt p g a k).coefficient) atTop (𝓝 a) := by
  have hambient : MemLp (c29AmbientExtension p g a) p.q volume :=
    c29AmbientExtension_memLp p g a
  have hconv := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hambient
  have hconvReal : Tendsto (fun k =>
      (eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (c29AmbientExtension p g a) y - c29AmbientExtension p g a y) p.q volume).toReal)
      atTop (𝓝 0) := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  have hnorm : Tendsto (fun k =>
      ‖(c29SmoothBackgroundAt p g a k).coefficient - a‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => norm_nonneg _)
      (fun k => ?_) hconvReal
    have hsm : MemLp
        (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (c29AmbientExtension p g a)) p.q volume :=
      PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p
        (c29AmbientExtension_memLp p g a)
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
    have hdiff : MemLp
        (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (c29AmbientExtension p g a) y - c29AmbientExtension p g a y)
        p.q volume := hsm.sub (c29AmbientExtension_memLp p g a)
    have h := ENNReal.toReal_mono hdiff.eLpNorm_ne_top
      (c29SmoothBackground_error_le p g a k)
    rw [c29SmoothBackground_norm_eq_eLpNorm]
    exact h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

private theorem c29_source_smooth_approximation {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) : Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) := by
  exact ⟨⟨fun k => c29SmoothBackgroundAt p g a k,
    c29SourceApprox_tendsto p g a⟩⟩

/-- The two smooth source approximations can be fixed together for a pair of data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_smooth_approximation_pair {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a b : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a × PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b) := by
  obtain ⟨aseq⟩ := Wiener.Resolutivity.Obstacle.c29_source_smooth_approximation p g a
  obtain ⟨bseq⟩ := Wiener.Resolutivity.Obstacle.c29_source_smooth_approximation p g b
  exact ⟨(aseq, bseq)⟩

end Wiener.Resolutivity.Obstacle
end
