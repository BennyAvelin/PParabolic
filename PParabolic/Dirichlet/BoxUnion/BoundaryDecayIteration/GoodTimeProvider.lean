/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.TraceScalar
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_good_DRPOS_times {n : ℕ} (p : PParabolic.Exponent)
    {Q : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v)
    (hLeb : ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Icc a' b' ⊆ Q →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s'-h) (s'+h),
          ∫ y in Metric.closedBall x' r', |v (y,t)-v (y,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (x : PParabolic.Space n) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b)))
    (hinside : closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b) ⊆ Q) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a b),
      Integrable (fun y : PParabolic.Space n => v (y,s)) (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
      (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
        (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) < e*h) := by
  let K : Set (PParabolic.Space n) := Metric.closedBall x r
  let B : Set (PParabolic.Space n) := Metric.ball x (2*r)
  let μ : Measure (PParabolic.Space n) := volume.restrict K
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  have hKsub : K ⊆ B := by
    intro y hy
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
  have hcsub : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ⊆ K := by
    intro y hy
    have hh : dist y x < r := by
      apply (dist_pi_lt_iff hr).2
      intro i
      simpa only [Real.dist_eq] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y r).1 hy i
    exact Metric.mem_closedBall.mpr hh.le
  have hKinQ : K ×ˢ Icc a b ⊆ Q := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    apply hinside
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo (ne_of_lt hab)]
    exact ⟨subset_closure (hKsub hy),ht⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_closedBall.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmu : μ.prod ν = volume.restrict (K ×ˢ Ioo a b) := by
    dsimp [μ,ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hLp : MemLp v p.q (μ.prod ν) := by
    rw [hmu]
    apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_bochner_productLp p v hLocal x (by linarith : 0 < 2*r) hab hcompact hinside).mono_measure
    apply Measure.restrict_mono _ le_rfl
    exact Set.prod_mono hKsub (Set.Subset.rfl)
  have hvInt : Integrable v (μ.prod ν) :=
    memLp_one_iff_integrable.mp (hLp.mono_exponent (Fact.out : (1:ℝ≥0∞) ≤ p.q))
  have hslice := hvInt.prod_left_ae
  have hlebesgue := hLeb x r a b hr hab hKinQ
  have hcvol : volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ≠ ⊤ := by rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.volume_cube x hr]; exact ENNReal.ofReal_ne_top
  let μc : Measure (PParabolic.Space n) := volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)
  let : IsFiniteMeasure μc := isFiniteMeasure_restrict.mpr hcvol
  have hμle : μc ≤ μ := Measure.restrict_mono hcsub le_rfl
  filter_upwards [hslice,hlebesgue, ae_restrict_mem measurableSet_Ioo] with s hsint hcenter hsI
  have hsCube : Integrable (fun y : PParabolic.Space n => v (y,s)) μc := hsint.mono_measure hμle
  refine ⟨hsCube,?_⟩
  let g : PParabolic.Space n × ℝ → ℝ := fun z => |v z-v (z.1,s)|
  have hg : Integrable g (μ.prod ν) := (hvInt.sub (hsint.comp_fst ν)).abs
  have hgCube : Integrable g (μc.prod ν) := hg.mono_measure (Measure.prod_mono hμle le_rfl)
  have hfK : Integrable (fun t : ℝ => ∫ y, g (y,t) ∂μ) ν := hg.integral_prod_right
  have hfC : Integrable (fun t : ℝ => ∫ y, g (y,t) ∂μc) ν := hgCube.integral_prod_right
  have hgSlices := hg.prod_left_ae
  let f : ℝ → ℝ := fun t => ∫ y, g (y,t) ∂μ
  have hfNonneg : ∀ t, 0 ≤ f t := fun t => integral_nonneg (fun _ => abs_nonneg _)
  let d₀ : ℝ := min (s-a) (b-s) / 2
  have hd₀ : 0 < d₀ := by
    dsimp [d₀]
    exact div_pos (lt_min (sub_pos.mpr hsI.1) (sub_pos.mpr hsI.2)) (by norm_num)
  have hdsub : Ioo (s-d₀) (s+d₀) ⊆ Ioo a b := by
    intro t ht
    have hda : d₀ ≤ (s-a)/2 := by dsimp [d₀]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hdb : d₀ ≤ (b-s)/2 := by dsimp [d₀]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    constructor <;> linarith [ht.1,ht.2]
  have hfLocal : IntegrableOn f (Ioo (s-d₀) (s+d₀)) := hfK.mono_measure (Measure.restrict_mono hdsub le_rfl)
  have hfLim : Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s-h) (s+h), f t)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := hcenter
  intro e he
  obtain ⟨d,hd,ht⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_centered_to_right s f hfNonneg d₀ hd₀ hfLocal hfLim (e/2) (by linarith)
  refine ⟨min d d₀,lt_min hd hd₀,?_⟩
  intro h hh hsmall
  have hhD : h < d := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hh0 : h < d₀ := lt_of_lt_of_le hsmall (min_le_right _ _)
  have htime : Ioo s (s+h) ⊆ Ioo a b := by
    intro t ht'
    have hda : d₀ ≤ (s-a)/2 := by dsimp [d₀]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hdb : d₀ ≤ (b-s)/2 := by dsimp [d₀]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    constructor <;> linarith [ht'.1,ht'.2]
  have hcmp : ∀ᵐ t ∂ν, (∫ y, g (y,t) ∂μc) ≤ ∫ y, g (y,t) ∂μ := by
    filter_upwards [hgSlices] with t hgi
    exact integral_mono_measure hμle (Eventually.of_forall (fun y => abs_nonneg _)) hgi
  have hcomp : (∫ t in Ioo s (s+h), ∫ y, g (y,t) ∂μc) ≤
      ∫ t in Ioo s (s+h), f t := by
    apply integral_mono_ae (hfC.mono_measure (Measure.restrict_mono htime le_rfl)) (hfK.mono_measure (Measure.restrict_mono htime le_rfl))
    exact ae_mono (Measure.restrict_mono htime le_rfl) hcmp
  have hrgt := ht h hh hhD
  have : (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) ≤
      ∫ t in Ioo s (s+h), f t := hcomp
  nlinarith
end Wiener.Resolutivity.Dirichlet
