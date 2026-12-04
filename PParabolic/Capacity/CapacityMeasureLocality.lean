/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.Capacity.IntrinsicScaling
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

/-- Equal compact potentials on an open neighborhood of the source have equal
source masses in their respective reference cylinders. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_capacity_measure_locality {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d₁ d₂ : PParabolic.CapacityDatum n) (hK : d₁.compactSet = d₂.compactSet)
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (hO₁ : O ⊆ PParabolic.Capacity.continuation d₁) (hO₂ : O ⊆ PParabolic.Capacity.continuation d₂)
    (hKO : d₁.compactSet ⊆ O)
    (hEq : (fun z => (PParabolic.balayage p d₁.radius d₁.bottom (PParabolic.Capacity.obstacle d₁) z).toReal) =ᵐ[volume.restrict O]
      (fun z => (PParabolic.balayage p d₂.radius d₂.bottom (PParabolic.Capacity.obstacle d₂) z).toReal)) :
    Measure.map (Subtype.val : PParabolic.Capacity.cylinder d₁ → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁) =
      Measure.map (Subtype.val : PParabolic.Capacity.cylinder d₂ → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₂) := by
  classical
  let U₁ := PParabolic.Capacity.continuation d₁
  let U₂ := PParabolic.Capacity.continuation d₂
  let P₁ : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d₁.radius d₁.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
  let P₂ : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d₂.radius d₂.bottom (PParabolic.Capacity.obstacle d₂) z).toReal
  have hU₁ : IsOpen U₁ := (PParabolic.Analysis.isOpen_euclideanBall d₁.radius).prod isOpen_Ioi
  have hU₂ : IsOpen U₂ := (PParabolic.Analysis.isOpen_euclideanBall d₂.radius).prod isOpen_Ioi
  obtain ⟨hP₁,_hb₁,⟨μ₁,hμ₁loc,hμ₁reg,⟨G₁,hG₁,hμ₁rep⟩,_hs₁⟩,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d₁
  obtain ⟨hP₂,_hb₂,⟨μ₂,hμ₂loc,hμ₂reg,⟨G₂,hG₂,hμ₂rep⟩,_hs₂⟩,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d₂
  let : IsLocallyFiniteMeasure μ₁ := hμ₁loc
  let : IsLocallyFiniteMeasure μ₂ := hμ₂loc
  have hP₁O := PParabolic.IsWeakSupersolution.restrict_open p U₁ O hU₁ hO hO₁ P₁ hP₁
  obtain ⟨μO,hμO,_huniq⟩ := PParabolic.existsUnique_rieszMeasure p O hO P₁ hP₁O
  obtain ⟨hμOloc,hμOreg,GO,hGO,hμOrep⟩ := hμO
  have hGO₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p O P₂ GO := by
    refine ⟨hGO.1, ?_⟩
    intro D hD a c hac hc hsub
    have hC : PParabolic.spaceTimeCylinder D a c ⊆ O := fun z hz => hsub (subset_closure hz)
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict O := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono hC le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hGO.2 D hD a c hac hc hsub)) (ae_mono hmeasure hEq) EventuallyEq.rfl)
  have hμOrep₂ (φ : PParabolic.Analysis.smoothTestSubmodule O) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₂ GO φ) (volume.restrict O) ∧
      (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₂ GO φ z) = ∫ z : O, φ.val z.val ∂μO := by
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₁ GO φ =ᵐ[volume.restrict O] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₂ GO φ := by
      filter_upwards [hEq] with z hz
      change P₁ z = P₂ z at hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    exact ⟨(hμOrep φ).1.congr he, (integral_congr_ae he.symm).trans (hμOrep φ).2⟩
  have hlink₁ := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U₁ O hU₁ hO hO₁ P₁ hP₁
    G₁ hG₁ μ₁ (fun φ => (hμ₁rep φ).2) μO hμOloc hμOreg GO hGO hμOrep
  have hlink₂ := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U₂ O hU₂ hO hO₂ P₂ hP₂
    G₂ hG₂ μ₂ (fun φ => (hμ₂rep φ).2) μO hμOloc hμOreg GO hGO₂ hμOrep₂
  have hmap₁ := Wiener.Capacity.finite_measure_map_eq_source hn p hp d₁ μ₁ hμ₁loc hμ₁reg ⟨G₁,hG₁,hμ₁rep⟩ _hs₁
  have hmap₂ := Wiener.Capacity.finite_measure_map_eq_source hn p hp d₂ μ₂ hμ₂loc hμ₂reg ⟨G₂,hG₂,hμ₂rep⟩ _hs₂
  rw [hmap₁,hmap₂]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_subtype_coe hA, Measure.map_apply measurable_subtype_coe hA]
  let : Measure.Regular μ₁ := hμ₁reg
  let : Measure.Regular μ₂ := hμ₂reg
  have hAE₁ : ∀ᵐ z ∂μ₁, z.val ∈ O := by
    filter_upwards [μ₁.support_mem_ae_of_regular] with z hz
    exact hKO (_hs₁ hz)
  have hAE₂ : ∀ᵐ z ∂μ₂, z.val ∈ O := by
    filter_upwards [μ₂.support_mem_ae_of_regular] with z hz
    exact hKO (by rw [hK]; exact _hs₂ hz)
  have hrestrict₁ : μ₁ (Subtype.val ⁻¹' A) = μ₁ (Subtype.val ⁻¹' (A ∩ O)) := by
    apply measure_congr
    filter_upwards [hAE₁] with z hz
    apply propext
    change (z.val ∈ A ↔ z.val ∈ A ∧ z.val ∈ O)
    exact ⟨fun h => ⟨h,hz⟩,And.left⟩
  have hrestrict₂ : μ₂ (Subtype.val ⁻¹' A) = μ₂ (Subtype.val ⁻¹' (A ∩ O)) := by
    apply measure_congr
    filter_upwards [hAE₂] with z hz
    apply propext
    change (z.val ∈ A ↔ z.val ∈ A ∧ z.val ∈ O)
    exact ⟨fun h => ⟨h,hz⟩,And.left⟩
  calc
    _ = μ₁ (Subtype.val ⁻¹' (A ∩ O)) := hrestrict₁
    _ = μO (Subtype.val ⁻¹' (A ∩ O)) := (hlink₁ (A ∩ O) inter_subset_right).symm
    _ = μ₂ (Subtype.val ⁻¹' (A ∩ O)) := hlink₂ (A ∩ O) inter_subset_right
    _ = _ := hrestrict₂.symm

end Wiener.Capacity
