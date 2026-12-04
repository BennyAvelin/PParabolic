/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Capacity.Infrastructure.Necessity.CompactContinuityCapacityUse
public import PParabolic.Capacity.Infrastructure.Necessity.CompactContinuityIdentification
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Capacity
open Wiener.Comparison

private theorem real_coe_inf_range {ι : Type*} [Nonempty ι]
    (f : ι → ℝ) (hb : BddBelow (Set.range f)) :
    ((sInf (Set.range f) : ℝ) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨i, rfl⟩)
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : c ≤ sInf (Set.range f) := by
      apply le_csInf (Set.range_nonempty f)
      rintro y ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ i))
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)


theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_potential_decreasing_mass_and_weak_tests {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ds : ℕ → PParabolic.CapacityDatum n) (d : PParabolic.CapacityDatum n)
    (hR : ∀ j, (ds j).radius = d.radius)
    (hb : ∀ j, (ds j).bottom = d.bottom)
    (hdec : Antitone (fun j => (ds j).compactSet))
    (hK : (⋂ j, (ds j).compactSet) = d.compactSet) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom
    let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (PParabolic.balayage p d.radius d.bottom
        (((ds j).compactSet).indicator (fun _ => d.height)) z).toReal
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ (μ : Measure Ω) (ν : ℕ → Measure Ω),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
            ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) =
              ∫ z : Ω, φ.val z.val ∂ν j) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ (ds j).compactSet}) ∧
      (∀ j, (ν j) univ < ⊤) ∧ μ univ < ⊤ ∧
      (∀ j, (ν j) (Subtype.val ⁻¹' (ds j).compactSet) = (ν j) univ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) = μ univ ∧
      Tendsto (fun j => (ν j) (Subtype.val ⁻¹' (ds j).compactSet)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' d.compactSet))) ∧
      (∀ j, PParabolic.IsWeakSupersolution p Ω (Pj j) ∧
        ∀ z ∈ Ω, 0 ≤ Pj j z ∧ Pj j z ≤ d.height) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom
  let Kj : ℕ → Set (PParabolic.Space n × ℝ) := fun j => (ds j).compactSet
  let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    (PParabolic.balayage p d.radius d.bottom
      ((Kj j).indicator (fun _ => d.height)) z).toReal
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKjΩ (j : ℕ) : Kj j ⊆ Ω := by
    intro z hz
    have hzq := (ds j).subset hz
    change z.1 ∈ PParabolic.euclideanBall (ds j).radius ∧ z.2 ∈ Ioo (ds j).bottom (ds j).top at hzq
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    rw [← hR j, ← hb j]
    exact ⟨hzq.1, hzq.2.1⟩
  have hseq := PParabolic.Capacity.Internal.Necessity.compactPotentialSequence_bounded_limit_use
    hn p hp d.radius d.bottom d.height d.radius_pos d.height_pos Kj
    (fun j => (ds j).isCompact) hdec hKjΩ
  obtain ⟨_hAE, hWeakSeq, H, μ, ν, _hraw, hWeak, _hbound,
    hμloc, hμreg, hμrep, hνrep, hTest⟩ := hseq
  have hμWeak : PParabolic.IsWeakSupersolution p Ω P := by
    simpa only [P, Kj, hK, PParabolic.Capacity.obstacle] using hWeak
  have hμbase : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
            ∫ z : Ω, φ.val z.val ∂μ := by
    obtain ⟨G, hG, hrep⟩ := hμrep
    refine ⟨hμloc, hμreg, G, ?_, ?_⟩
    · simpa only [P, Kj, hK, PParabolic.Capacity.obstacle] using hG
    · intro φ
      have hh := hrep φ
      simpa only [P, Kj, hK, PParabolic.Capacity.obstacle] using And.intro hh.1 hh.2.2
  have hνbase (j : ℕ) : IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
      ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) =
            ∫ z : Ω, φ.val z.val ∂ν j := by
    obtain ⟨hloc, hreg, G, hG, hrep⟩ := hνrep j
    refine ⟨hloc, hreg, G, hG, ?_⟩
    intro φ
    exact ⟨(hrep φ).1, (hrep φ).2.2⟩
  have hνsupport (j : ℕ) : (ν j).support ⊆ {z : Ω | z.val ∈ Kj j} := by
    let dj : PParabolic.CapacityDatum n :=
      { radius := d.radius
        bottom := d.bottom
        top := (ds j).top
        height := d.height
        compactSet := (ds j).compactSet
        radius_pos := d.radius_pos
        bottom_lt_top := by simpa only [hb j] using (ds j).bottom_lt_top
        height_pos := d.height_pos
        isCompact := (ds j).isCompact
        subset := by simpa only [hR j, hb j] using (ds j).subset }
    have hs := PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_supported_source hn p hp dj
    dsimp only [dj, PParabolic.Capacity.obstacle] at hs
    obtain ⟨σ, hσ, _hσuniq⟩ := hs
    have hσbase : IsLocallyFiniteMeasure σ ∧ Measure.Regular σ ∧
        ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) =
              ∫ z : Ω, φ.val z.val ∂σ := by
      exact ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩
    obtain ⟨m, _hm, hmuniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ (Pj j) (hWeakSeq j).1
    have heq : ν j = σ :=
      (hmuniq (ν j) (hνbase j)).trans (hmuniq σ hσbase).symm
    rw [heq]
    exact hσ.2.2.2
  have hμsupport : μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} := by
    have hs := PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_supported_source hn p hp d
    obtain ⟨σ, hσ, _hσuniq⟩ := hs
    have hσbase : IsLocallyFiniteMeasure σ ∧ Measure.Regular σ ∧
        ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
              ∫ z : Ω, φ.val z.val ∂σ := by
      exact ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩
    obtain ⟨m, _hm, hmuniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ P hμWeak
    have heq : μ = σ := (hmuniq μ hμbase).trans (hmuniq σ hσbase).symm
    rw [heq]
    exact hσ.2.2.2
  let S : Set Ω := {z : Ω | z.val ∈ Kj 0}
  let f : Kj 0 → Ω := fun z => ⟨z.val, hKjΩ 0 z.property⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = S := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hS : IsCompact S := by
    rw [← hrange]
    exact @isCompact_range (Kj 0) Ω inferInstance inferInstance
      (isCompact_iff_compactSpace.mp (ds 0).isCompact) f hf
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνbase j).1
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνbase j).2.1
  have hνS (j : ℕ) : (ν j).support ⊆ S := by
    intro z hz
    exact hdec (Nat.zero_le j) (hνsupport j hz)
  obtain ⟨_hμS, _hμzero, hνfinite, hμfinite, hmassLimit, _χ, _hχ,
    _hνχ, _hμχ⟩ := PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
      Ω hΩ ν μ S hS hνS hTest
  have hνmass (j : ℕ) : (ν j) (Subtype.val ⁻¹' Kj j) = (ν j) univ := by
    have hae : ∀ᵐ z ∂ν j, z ∈ (ν j).support := (ν j).support_mem_ae_of_regular
    apply measure_congr
    filter_upwards [hae] with z hz
    exact propext (iff_of_true (hνsupport j hz) (mem_univ z))
  have hμmass : μ (Subtype.val ⁻¹' d.compactSet) = μ univ := by
    have hae : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae_of_regular
    apply measure_congr
    filter_upwards [hae] with z hz
    exact propext (iff_of_true (hμsupport hz) (mem_univ z))
  refine ⟨μ, ν, hμloc, hμreg, hμbase.2.2, hμsupport, ?_, hνfinite,
    hμfinite, ?_, hμmass, ?_, hWeakSeq, hTest⟩
  · intro j
    exact ⟨(hνbase j).1, (hνbase j).2.1, (hνbase j).2.2, hνsupport j⟩
  · exact hνmass
  · change Tendsto (fun j => (ν j) (Subtype.val ⁻¹' Kj j)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' d.compactSet)))
    have heq : (fun j => (ν j) (Subtype.val ⁻¹' Kj j)) =
        (fun j => (ν j) univ) := funext hνmass
    rw [heq, hμmass]
    exact hmassLimit


/-- Decreasing compact-potential measures, the common cutoff, and their
actual capacity masses, all for the original source sets. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_continuity_measure_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hKjS : ∀ j, Kj j ⊆ S) (hdec : Antitone Kj) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let K := ⋂ j, Kj j
    let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p R b (K.indicator (fun _ => a)) z).toReal
    (∀ᵐ z ∂volume.restrict Ω,
      (⨅ j, PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z) =
        PParabolic.balayage p R b (K.indicator (fun _ => a)) z) ∧
    ∃ (T : ℝ) (hT : b < T) (hSQ : S ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
    let dS : PParabolic.CapacityDatum n := ⟨R,b,T,a,S,hR,hT,ha,hS,hSQ⟩
    let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
      { dS with compactSet := Kj j, isCompact := hKj j, subset := (hKjS j).trans hSQ }
    let dK : PParabolic.CapacityDatum n := { dS with
      compactSet := K
      isCompact := (hKj 0).of_isClosed_subset (isClosed_iInter (fun j => (hKj j).isClosed))
        (iInter_subset Kj 0)
      subset := (iInter_subset Kj 0).trans ((hKjS 0).trans hSQ) }
    ∃ (μ : Measure Ω) (ν : ℕ → Measure Ω) (χ : PParabolic.Analysis.smoothTestSubmodule Ω),
      (∀ᶠ z in 𝓝ˢ S, χ.val z = 1) ∧
      (∀ j, PParabolic.IsWeakSupersolution p Ω (Pj j) ∧
        ∀ z ∈ Ω, 0 ≤ Pj j z ∧ Pj j z ≤ a) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ K} ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ Kj j}) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
      (∀ j, ENNReal.ofReal (∫ z : Ω, χ.val z.val ∂ν j) = (ν j) Set.univ) ∧
      ENNReal.ofReal (∫ z : Ω, χ.val z.val ∂μ) = μ Set.univ ∧
      (∀ j, ((ν j) Set.univ).toReal = ∫ z : Ω, χ.val z.val ∂ν j) ∧
      (μ Set.univ).toReal = ∫ z : Ω, χ.val z.val ∂μ ∧
      Tendsto (fun j => ∫ z : Ω, χ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Ω, χ.val z.val ∂μ)) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ j, (ν j) Set.univ < ⊤) ∧ μ Set.univ < ⊤ ∧
      (∀ j, (ν j) Set.univ = (ν j) (Subtype.val ⁻¹' Kj j) ∧
        (ν j) (Subtype.val ⁻¹' Kj j) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) ∧
      μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
      μ Set.univ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK ∧
      (∀ i j, i ≤ j → PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj i)) ∧
      Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK)) ∧
      (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F → F ⊆ Ω →
        ∃ (v : ℕ → Lp ℝ p.q (volume.restrict F)) (u : Lp ℝ p.q (volume.restrict F)),
          (∀ j, (v j : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict F] Pj j) ∧
          (u : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict F] P ∧
          ∀ L : Lp ℝ p.q (volume.restrict F) →L[ℝ] ℝ,
            Tendsto (fun j => L (v j)) atTop (𝓝 (L u))) := by
  classical
  dsimp only
  constructor
  · exact (PParabolic.Capacity.Internal.Necessity.compact_continuity_identification_source hn p hp R b a hR ha Kj hKj hdec
      (fun j => (hKjS j).trans hSΩ)).2.2.1
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let K := ⋂ j, Kj j
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hsite := PParabolic.Capacity.Internal.Necessity.compact_continuity_capacity_use_source hn p hp R b a hR ha S hS hSΩ Kj hKj hKjS hdec
  obtain ⟨⟨T,hT,hSQ⟩,hsite⟩ := hsite
  let dS : PParabolic.CapacityDatum n := ⟨R,b,T,a,S,hR,hT,ha,hS,hSQ⟩
  let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
    { dS with compactSet := Kj j, isCompact := hKj j, subset := (hKjS j).trans hSQ }
  let dK : PParabolic.CapacityDatum n := { dS with
    compactSet := K
    isCompact := (hKj 0).of_isClosed_subset (isClosed_iInter (fun j => (hKj j).isClosed)) (iInter_subset Kj 0)
    subset := (iInter_subset Kj 0).trans ((hKjS 0).trans hSQ) }
  have hm := PParabolic.Capacity.Internal.Capacity.compact_potential_decreasing_mass_and_weak_tests hn p hp dj dK
    (fun _ => rfl) (fun _ => rfl) hdec rfl
  dsimp only at hm
  obtain ⟨μ,ν,hμloc,hμreg,hμrep,hμsupp,hνdata,hνfin,hμfin,hνmass,hμmass,hlim,hweak,htest⟩ := hm
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνdata j).1
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνdata j).2.1
  obtain ⟨χ,hχ01,hχnear⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hΩ hS hSΩ
  have hχS (z : PParabolic.Space n × ℝ) (hz : z ∈ S) : χ.val z = 1 :=
    subset_of_mem_nhdsSet hχnear hz
  have hχmassν (j : ℕ) : ENNReal.ofReal (∫ z : Ω, χ.val z.val ∂ν j) = (ν j) Set.univ := by
    have he : (fun z : Ω => χ.val z.val) =ᵐ[ν j] fun _ => (1 : ℝ) := by
      filter_upwards [(ν j).support_mem_ae_of_regular] with z hz
      exact hχS z.val (hKjS j ((hνdata j).2.2.2 hz))
    rw [integral_congr_ae he]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, ENNReal.ofReal_toReal (ne_of_lt (hνfin j))]
  have hχmassμ : ENNReal.ofReal (∫ z : Ω, χ.val z.val ∂μ) = μ Set.univ := by
    have he : (fun z : Ω => χ.val z.val) =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [μ.support_mem_ae_of_regular] with z hz
      exact hχS z.val (hKjS 0 (iInter_subset Kj 0 (hμsupp hz)))
    rw [integral_congr_ae he]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, ENNReal.ofReal_toReal (ne_of_lt hμfin)]
  have hμcap : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK = μ (Subtype.val ⁻¹' K) := by
    exact PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp dK μ hμloc hμreg (by simpa [dK,dS,PParabolic.Capacity.continuation,PParabolic.Capacity.obstacle] using hμrep)
  have hνcap (j : ℕ) : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j) = (ν j) (Subtype.val ⁻¹' Kj j) := by
    exact PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp (dj j) (ν j) (hνdata j).1 (hνdata j).2.1
      (by simpa [dj,dS,PParabolic.Capacity.continuation,PParabolic.Capacity.obstacle] using (hνdata j).2.2.1)
  have hmono := (hsite T hT hSQ).1
  have hcaplim : Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK)) := by
    have he : (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) =
        (fun j => (ν j) (Subtype.val ⁻¹' Kj j)) := funext hνcap
    rw [he,hμcap]
    exact hlim
  have hrealν (j : ℕ) : ((ν j) Set.univ).toReal = ∫ z : Ω, χ.val z.val ∂ν j := by
    rw [← hχmassν j, ENNReal.toReal_ofReal (integral_nonneg (fun (z : Ω) => (hχ01 z.val).1))]
  have hrealμ : (μ Set.univ).toReal = ∫ z : Ω, χ.val z.val ∂μ := by
    rw [← hχmassμ, ENNReal.toReal_ofReal (integral_nonneg (fun (z : Ω) => (hχ01 z.val).1))]
  have hmasslim : Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) := by
    simpa only [hνmass,hμmass] using hlim
  have hAE := (PParabolic.Capacity.Internal.Necessity.compact_continuity_identification_source hn p hp R b a hR ha Kj hKj hdec
    (fun j => (hKjS j).trans hSΩ)).2.2.1
  let PjE := fun j z => PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z
  let PE := PParabolic.balayage p R b (K.indicator (fun _ => a))
  let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (PjE j z).toReal
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PE z).toReal
  have hPjCast (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : ((Pj j z : ℝ) : EReal) = PjE j z := by
    have hbnd := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p (dj j)).2.2.2.1 ⟨z,hz⟩
    have htop : PjE j z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (by simpa [PjE,dj,dS,PParabolic.Capacity.reducedContinuation,PParabolic.Capacity.obstacle] using hbnd.2) (EReal.coe_lt_top a))
    have hbot : PjE j z ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa [PjE,dj,dS,PParabolic.Capacity.reducedContinuation,PParabolic.Capacity.obstacle] using hbnd.1))
    exact EReal.coe_toReal htop hbot
  have hPCast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : ((P z : ℝ) : EReal) = PE z := by
    have hbnd := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p dK).2.2.2.1 ⟨z,hz⟩
    have htop : PE z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (by simpa [PE,dK,dS,PParabolic.Capacity.reducedContinuation,PParabolic.Capacity.obstacle] using hbnd.2) (EReal.coe_lt_top a))
    have hbot : PE z ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa [PE,dK,dS,PParabolic.Capacity.reducedContinuation,PParabolic.Capacity.obstacle] using hbnd.1))
    exact EReal.coe_toReal htop hbot
  have hantiE := (PParabolic.Capacity.Internal.Necessity.compactPotentialSequence_source_order p R b a ha Kj hdec).1
  have hanti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => Pj j z) := by
    apply antitone_nat_of_succ_le
    intro j
    apply EReal.coe_le_coe_iff.mp
    rw [hPjCast (j+1) z hz,hPjCast j z hz]
    exact hantiE j z
  have hbdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : BddBelow (Set.range (fun j => Pj j z)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (hweak j).2 z hz |>.1
  have hlimAE : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => Pj j z) atTop (𝓝 (P z)) := by
    filter_upwards [hAE,ae_restrict_mem hΩ.measurableSet] with z hzlim hz
    have hh := tendsto_atTop_ciInf (hanti z hz) (hbdd z hz)
    have hcast : ((sInf (Set.range fun j => Pj j z) : ℝ) : EReal) = ((P z : ℝ) : EReal) := by
      rw [Wiener.Capacity.real_coe_inf_range (fun j => Pj j z) (hbdd z hz), hPCast z hz]
      calc
        (⨅ j, (Pj j z : EReal)) = ⨅ j, PjE j z := by
          apply iInf_congr
          intro j
          exact hPjCast j z hz
        _ = PE z := by simpa only [PjE,PE,K,Ω] using hzlim
    have hreal : (⨅ j, Pj j z) = P z := by
      change sInf (Set.range fun j => Pj j z) = P z
      exact_mod_cast hcast
    simpa only [hreal] using hh
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose
    ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (Pj j)).mp (hweak j).1)
  have hraw (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (Pj j) (G j) :=
    Classical.choose_spec ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (Pj j)).mp (hweak j).1)
  have hmeas (j : ℕ) : AEStronglyMeasurable (Pj j) (volume.restrict Ω) := (hraw j).1.1
  have hbnd (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ Pj j z ∧ Pj j z ≤ a := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact (hweak j).2 z hz
  have hweakLimit (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFΩ : F ⊆ Ω) :
      ∃ (v : ℕ → Lp ℝ p.q (volume.restrict F)) (u : Lp ℝ p.q (volume.restrict F)),
        (∀ j, (v j : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict F] Pj j) ∧
        (u : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict F] P ∧
        ∀ L : Lp ℝ p.q (volume.restrict F) →L[ℝ] ℝ,
          Tendsto (fun j => L (v j)) atTop (𝓝 (L u)) := by
    let : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr hF.measure_lt_top.ne
    have hcomp : volume.restrict F ≤ volume.restrict Ω := Measure.restrict_mono hFΩ le_rfl
    have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => a) p.q (volume.restrict F) := memLp_const a
    have hv (j : ℕ) : MemLp (Pj j) p.q (volume.restrict F) := by
      have hbf : ∀ᵐ z ∂volume.restrict F, 0 ≤ Pj j z ∧ Pj j z ≤ a := ae_mono hcomp (hbnd j)
      apply hconst.mono' ((hmeas j).mono_measure hcomp)
      filter_upwards [hbf] with z hz
      simpa [Real.norm_eq_abs,abs_of_nonneg hz.1,abs_of_pos ha] using hz.2
    obtain ⟨hu,hstrong⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm p Ω a Pj P hmeas hbnd hlimAE F hF hFΩ
    let v := fun j => (hv j).toLp (Pj j)
    let u := hu.toLp P
    have hvlim : Tendsto v atTop (𝓝 u) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hnorm (j : ℕ) : ‖v j-u‖ = (eLpNorm (fun z => Pj j z-P z) p.q (volume.restrict F)).toReal := by
        dsimp [v,u]
        rw [← MemLp.toLp_sub, Lp.norm_toLp]
        rfl
      have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong
      change Tendsto (fun j => (eLpNorm (fun z => Pj j z-P z) p.q (volume.restrict F)).toReal) atTop (𝓝 0) at hh
      simpa only [← hnorm] using hh
    refine ⟨v,u,fun j => (hv j).coeFn_toLp,hu.coeFn_toLp,?_⟩
    intro L
    exact L.continuous.continuousAt.tendsto.comp hvlim
  refine ⟨T,hT,hSQ,μ,ν,χ,hχnear,hweak,hμloc,hμreg,?_,hμsupp,?_,htest,hχmassν,hχmassμ,
    hrealν,hrealμ,htest χ,hmasslim,hνfin,hμfin,?_,?_,?_,?_,hcaplim,hweakLimit⟩
  · simpa [dK,dS,PParabolic.Capacity.obstacle] using hμrep
  · simpa [dj,dS] using hνdata
  · intro j
    exact ⟨(hνmass j).symm,(hνcap j).symm⟩
  · exact hμmass.symm
  · exact hμmass.symm.trans hμcap.symm
  · simpa [dj,dS] using hmono

end Wiener.Capacity
