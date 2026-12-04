/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Capacity

private theorem finite_measure_map_eq_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (μ : Measure (PParabolic.Capacity.continuation d))
    (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (hμrep : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ)
    (hsupport : μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet}) :
    Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d) =
      Measure.map (Subtype.val : PParabolic.Capacity.continuation d → PParabolic.Space n × ℝ) μ := by
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  have hKΩ : d.compactSet ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    have h := d.subset hz
    exact ⟨h.1,h.2.1⟩
  let f : d.compactSet → PParabolic.Capacity.continuation d := fun z => ⟨z.val,hKΩ z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : Set.range f = (Subtype.val ⁻¹' d.compactSet : Set (PParabolic.Capacity.continuation d)) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hKcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set (PParabolic.Capacity.continuation d)) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet (PParabolic.Capacity.continuation d) inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  have hfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hKcompact.measure_lt_top
  have hc := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d
  have heq := (hc.2.1 μ).mp ⟨hμloc,hμreg,hμrep,hfinite⟩
  have hmap := hc.2.2.2.1
  rw [← heq] at hmap
  have hQae : ∀ᵐ z ∂μ, z.val ∈ PParabolic.Capacity.cylinder d := by
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact d.subset (hsupport hz)
  have hmapped : ∀ᵐ z ∂Measure.map (Subtype.val : PParabolic.Capacity.continuation d → PParabolic.Space n × ℝ) μ,
      z ∈ PParabolic.Capacity.cylinder d := by
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo).measurableSet).mpr hQae
  rw [Measure.restrict_eq_self_of_ae_mem hmapped] at hmap
  exact hmap


/-- The mapped finite-cylinder Riesz measure is a finite regular measure on
space-time, supported on the original compact source. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_finite_riesz_global_measure {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let μ := Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
    IsFiniteMeasure μ ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ d.compactSetᶜ = 0 ∧ μ d.compactSet < ⊤ ∧
      μ d.compactSet =
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) := by
  classical
  dsimp only
  let Q := PParabolic.Capacity.cylinder d
  let U := PParabolic.Capacity.continuation d
  let μglobal : Measure (PParabolic.Space n × ℝ) := Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ)
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
  obtain ⟨_hweak,_hbound,⟨μ,hμloc,hμreg,hμrep,hsupport⟩,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  have hmap : μglobal = Measure.map (Subtype.val : U → PParabolic.Space n × ℝ) μ :=
    Wiener.Capacity.finite_measure_map_eq_source hn p hp d μ hμloc hμreg hμrep hsupport
  have hsourceAE : ∀ᵐ z ∂μ, z.val ∈ d.compactSet := by
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact hsupport hz
  have hglobalAE : ∀ᵐ z ∂μglobal, z ∈ d.compactSet := by
    rw [hmap]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable d.isCompact.isClosed.measurableSet).mpr hsourceAE
  have hzero : μglobal d.compactSetᶜ = 0 := by
    change μglobal {z | z ∉ d.compactSet} = 0
    exact ae_iff.mp hglobalAE
  have hKmass : μglobal d.compactSet =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) := by
    exact Measure.map_apply measurable_subtype_coe d.isCompact.isClosed.measurableSet
  have hKfinite : μglobal d.compactSet < ⊤ := by
    rw [hKmass]
    exact (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d).2.2.2.2.1
  have htotal : μglobal Set.univ = μglobal d.compactSet := by
    apply measure_congr
    filter_upwards [hglobalAE] with z hz
    apply propext
    exact ⟨fun _ => hz,fun _ => Set.mem_univ z⟩
  have htotalFinite : μglobal Set.univ < ⊤ := htotal ▸ hKfinite
  let hfin : IsFiniteMeasure μglobal := ⟨htotalFinite⟩
  let : IsFiniteMeasure μglobal := hfin
  have hlocal : IsLocallyFiniteMeasure μglobal := inferInstance
  let : IsLocallyFiniteMeasure μglobal := hlocal
  have hregular : Measure.Regular μglobal := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μglobal
  exact ⟨hfin,hlocal,hregular,hzero,hKfinite,hKmass⟩

end Wiener.Capacity
