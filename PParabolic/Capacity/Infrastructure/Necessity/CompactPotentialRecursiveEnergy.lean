/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRecursiveCutoffs
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalEnergy
import PParabolic.Regularity.Continuity.LocalSourceBounds
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
/-- The recursive canonical cutoff family has uniform source mass and the
exact displayed energy bound on every finite horizon. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_recursive_energy_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j) ∧ HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ S ∧ d.compactSet ⊆ interior {z | h j z = 1} ∧
        ∀ z, 0 ≤ h j z ∧ h j z ≤ 1) ∧
      (∀ z, Antitone (fun j => h j z)) ∧
      (∀ j, tsupport (h (j+1)) ⊆ interior {z | h j z = 1} ∧
        tsupport (h (j+1)) ⊆ PParabolic.Capacity.continuation d ∩
          Metric.thickening (1 / ((j : ℝ) + 2)) d.compactSet) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      (∀ j, ContinuousOn (U j) (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) (U j) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ U j z ∧ U j z ≤ d.height ∧
          d.height * h j z ≤ U j z) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d) (fun z => (U j z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z),
          ∀ z ∈ PParabolic.Capacity.continuation d, (U j z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z) z = (U j z : EReal))) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z ≤
          (U j z : EReal)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∃ μ : Measure (PParabolic.Capacity.continuation d),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) (U j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            (∫ y in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val y) =
              ∫ y : PParabolic.Capacity.continuation d, φ.val y.val ∂μ) ∧
        (∀ ν : Measure (PParabolic.Capacity.continuation d), IsLocallyFiniteMeasure ν → Measure.Regular ν →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) (U j) G ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              (∫ y in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val y) =
                ∫ y : PParabolic.Capacity.continuation d, φ.val y.val ∂ν) → ν = μ) ∧
        μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal B ∧
        (∀ T : ℝ, d.bottom < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T) (U j) H ∧
          Integrable (fun y => ‖H y‖ ^ p.val)
            (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)) ∧
          (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H y‖ ^ p.val) ≤
            d.height * (μ (Subtype.val ⁻¹' S)).toReal ∧
          (∫ t in Ioo d.bottom T, ∫ x in PParabolic.euclideanBall d.radius, ‖H (x,t)‖ ^ p.val) =
            (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H y‖ ^ p.val) ∧
          (∫ t in Ioo d.bottom T, ∫ x in PParabolic.euclideanBall d.radius, ‖H (x,t)‖ ^ p.val) ≤
            d.height * (μ (Subtype.val ⁻¹' S)).toReal)) := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hrec,hevent,hdata,hmono,hrawle⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_recursive_cutoff_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨B,hB,hMass⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
    (p := p) hΩ d.height hS hSΩ
  refine ⟨h,S,U,hS,hSΩ,hh,hanti,hrec,hevent,hdata,hmono,hrawle,B,hB,?_⟩
  intro j
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => d.height * h j y
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.mul (hh j).1
  have hψS : tsupport ψ ⊆ S :=
    fun y hy => (hh j).2.2.1 (tsupport_mul_subset_right hy)
  have hcψ : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    exact fun y hy => hψS (subset_tsupport (f := ψ) hy)
  have hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ d.height := by
    intro y
    exact ⟨mul_nonneg d.height_pos.le ((hh j).2.2.2.2 y).1,
      (mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 y).2 d.height_pos.le).trans_eq (mul_one _)⟩
  obtain ⟨_hweak,μ,hμ,_huniqEnergy⟩ := PParabolic.Capacity.Internal.Necessity.smooth_continuation_potential_energy hn p hp
    d.radius d.bottom d.height d.radius_pos d.height_pos.le ψ hψ hcψ
    (hψS.trans hSΩ) hbψ S hS hSΩ hψS (U j) (hdata j).2.2.2.2.2
  obtain ⟨G,hRaw⟩ := (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hdata j).2.1
  have h0 : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ U j y := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact ((hdata j).2.2.1 y hy).1
  have hA : ∀ᵐ y ∂volume.restrict Ω, U j y ≤ d.height := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact ((hdata j).2.2.1 y hy).2.1
  obtain ⟨μ₀,hμ₀loc,hμ₀reg,hrep₀,hbound⟩ := hMass hRaw h0 hA
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ (U j) (hdata j).2.1
  have hμbasic := And.intro hμ.1 (And.intro hμ.2.1 hμ.2.2.1)
  have hμ₀basic : IsLocallyFiniteMeasure μ₀ ∧ Measure.Regular μ₀ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (U j) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val) (volume.restrict Ω) ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val y) = ∫ y : Ω, φ.val y.val ∂μ₀ :=
    ⟨hμ₀loc,hμ₀reg,G,hRaw.1.hasCoherentSpatialGradient,fun φ =>
      ⟨((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hΩ)).1 φ,hrep₀ φ⟩⟩
  have heq : μ₀ = μ := (huniq μ₀ hμ₀basic).trans (huniq μ hμbasic).symm
  refine ⟨μ,hμ.1,hμ.2.1,hμ.2.2.1,?_,?_,?_⟩
  · intro ν hνloc hνreg hνrep
    exact (huniq ν ⟨hνloc,hνreg,hνrep⟩).trans (huniq μ hμbasic).symm
  · rw [← heq]
    exact hbound
  · intro T hT
    obtain ⟨H,hH,hi,hE⟩ := hμ.2.2.2.2 T hT
    have hi' : Integrable (fun y : PParabolic.Space n × ℝ => ‖H y‖ ^ p.val)
        ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioo d.bottom T))) := by
      rwa [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
    have he : (∫ t in Ioo d.bottom T, ∫ x in PParabolic.euclideanBall d.radius, ‖H (x,t)‖ ^ p.val) =
        (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H y‖ ^ p.val) := by
      rw [Measure.volume_eq_prod,← Measure.prod_restrict]
      exact (integral_prod_symm _ hi').symm
    exact ⟨H,hH,hi,hE,he,he.trans_le hE⟩

end Wiener.Necessity
end
