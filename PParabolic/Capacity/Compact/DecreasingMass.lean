/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Capacity.UnitHeightDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.GeneralReference.Balayage
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.IsPotentialRieszMeasure
import PParabolic.Capacity.Compact.DecreasingPotential
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Capacity.RieszMeasure.VagueLimit
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization

/-! Compact capacitary-mass convergence along decreasing compact sets. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- For every
antitone compact sequence in one reference cylinder, the fixed unit-height
capacitary potentials and measures have one coherent limit; common compact
support gives convergence of total masses and the actual finite capacities. -/
theorem tendsto_capacitaryMeasure_mass_of_antitone {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (Q : GeneralReference.ReferenceCylinder n)
    (Kj : ℕ → Set (Space n × ℝ))
    (hKcompact : ∀ j, IsCompact (Kj j))
    (hKanti : Antitone Kj)
    (hK0subset : Kj 0 ⊆ GeneralReference.cylinder Q) :
    let U := GeneralReference.continuation Q.domain Q.bottom
    let K := ⋂ j, Kj j
    let dseq : ℕ → GeneralReference.CapacityDatum n := fun j =>
      PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q (Kj j) (hKcompact j)
        ((hKanti (Nat.zero_le j)).trans hK0subset)
    let dlim : GeneralReference.CapacityDatum n :=
      PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q K
        ((hKcompact 0).of_isClosed_subset
          (isClosed_iInter fun j => (hKcompact j).isClosed)
          (iInter_subset Kj 0))
        ((iInter_subset Kj 0).trans hK0subset)
    let μseq : ℕ → Measure U := fun j =>
      GeneralReference.continuationMeasure hn p hp (dseq j)
    let μlim : Measure U := GeneralReference.continuationMeasure hn p hp dlim
    ∃ (u : ℕ → Space n × ℝ → ℝ) (uLim : Space n × ℝ → ℝ)
      (G : ℕ → Space n × ℝ → HilbertVec n)
      (H : Space n × ℝ → HilbertVec n)
      (χ : Analysis.smoothTestSubmodule U),
      (∀ j, IsWeakSupersolutionWith p U (u j) (G j)) ∧
      (∀ j z, z ∈ U → 0 ≤ u j z ∧ u j z ≤ 1) ∧
      (∀ z : U, 0 ≤ uLim z.val ∧ uLim z.val ≤ 1) ∧
      (∀ᵐ z ∂volume.restrict U,
        Tendsto (fun j => u j z) atTop (𝓝 (uLim z))) ∧
      (∀ j,
        (∀ z : GeneralReference.cylinder (dseq j).toReferenceCylinder,
          GeneralReference.capacitaryPotential hn p hp (dseq j) z =
            GeneralReference.continuationPotential hn p hp (dseq j)
              ⟨z.val, z.property.1, z.property.2.1⟩) ∧
        (∀ z : U, u j z.val =
          GeneralReference.continuationPotential hn p hp (dseq j) z)) ∧
      (∀ j,
        Measure.map Subtype.val (GeneralReference.capacitaryMeasure hn p hp (dseq j)) =
          (Measure.map Subtype.val (μseq j)).restrict
            (GeneralReference.cylinder (dseq j).toReferenceCylinder) ∧
        (μseq j).support ⊆ Subtype.val ⁻¹' (dseq j).compactSet ∧
        (μseq j) univ = (GeneralReference.capacitaryMeasure hn p hp (dseq j))
          (Subtype.val ⁻¹' (dseq j).compactSet) ∧
        GeneralReference.parabolicCapacity hn p hp (dseq j) =
          (μseq j) (Subtype.val ⁻¹' (dseq j).compactSet) ∧
        GeneralReference.parabolicCapacity hn p hp (dseq j) < ⊤) ∧
      ((∀ z : GeneralReference.cylinder dlim.toReferenceCylinder,
          GeneralReference.capacitaryPotential hn p hp dlim z =
            GeneralReference.continuationPotential hn p hp dlim
              ⟨z.val, z.property.1, z.property.2.1⟩) ∧
        (∀ z : U, uLim z.val =
          GeneralReference.continuationPotential hn p hp dlim z)) ∧
      (Measure.map Subtype.val (GeneralReference.capacitaryMeasure hn p hp dlim) =
          (Measure.map Subtype.val μlim).restrict
            (GeneralReference.cylinder dlim.toReferenceCylinder) ∧
        μlim.support ⊆ Subtype.val ⁻¹' dlim.compactSet ∧
        μlim univ = (GeneralReference.capacitaryMeasure hn p hp dlim)
          (Subtype.val ⁻¹' dlim.compactSet) ∧
        GeneralReference.parabolicCapacity hn p hp dlim =
          μlim (Subtype.val ⁻¹' dlim.compactSet) ∧
        GeneralReference.parabolicCapacity hn p hp dlim < ⊤) ∧
      (∀ j, IsRieszMeasure p U (u j) (μseq j)) ∧
      IsRieszMeasure p U uLim μlim ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U uLim H ∧
      (∀ j, ∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ)
          (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) (μseq j) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
          ∫ z : U, φ.val z.val ∂(μseq j)) ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p uLim H φ)
          (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μlim ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p uLim H φ z) =
          ∫ z : U, φ.val z.val ∂μlim) ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z in U,
          Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z)
          atTop (𝓝 (∫ z in U,
            Equation.LocalEnergy.Weak.weakIntegrand p uLim H φ z)) ∧
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂(μseq j)) atTop
          (𝓝 (∫ z : U, φ.val z.val ∂μlim))) ∧
      (∀ L : Set U, IsCompact L →
        ∃ ψ : Analysis.smoothTestSubmodule U,
          (∀ z, 0 ≤ ψ.val z) ∧
          (∀ᶠ x in 𝓝ˢ (Subtype.val '' L), ψ.val x = 1) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (μseq j).real L ≤ C) ∧
      (∀ f : C_c(U, ℝ),
        Tendsto (fun j => ∫ z : U, f z ∂(μseq j)) atTop
          (𝓝 (∫ z : U, f z ∂μlim))) ∧
      μlim.support ⊆ Subtype.val ⁻¹' (Kj 0) ∧
      μlim ((Subtype.val ⁻¹' (Kj 0))ᶜ) = 0 ∧
      (∀ j, (μseq j) univ < ⊤) ∧ μlim univ < ⊤ ∧
      Tendsto (fun j => (μseq j) univ) atTop (𝓝 (μlim univ)) ∧
      (∀ z : U, z.val ∈ Kj 0 → χ.val z.val = 1) ∧
      (∀ j, ENNReal.ofReal (∫ z : U, χ.val z.val ∂(μseq j)) =
        (μseq j) univ) ∧
      ENNReal.ofReal (∫ z : U, χ.val z.val ∂μlim) = μlim univ ∧
      (∀ j, GeneralReference.parabolicCapacity hn p hp (dseq j) =
        (μseq j) univ) ∧
      GeneralReference.parabolicCapacity hn p hp dlim = μlim univ ∧
      (∀ j, GeneralReference.parabolicCapacity hn p hp (dseq j) < ⊤) ∧
      GeneralReference.parabolicCapacity hn p hp dlim < ⊤ ∧
      Tendsto (fun j => GeneralReference.parabolicCapacity hn p hp (dseq j))
        atTop (𝓝 (GeneralReference.parabolicCapacity hn p hp dlim)) ∧
      Tendsto
        (fun j => (GeneralReference.parabolicCapacity hn p hp (dseq j)).toReal)
        atTop (𝓝 (GeneralReference.parabolicCapacity hn p hp dlim).toReal) := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation Q.domain Q.bottom
  let K : Set (Space n × ℝ) := ⋂ j, Kj j
  let dseq : ℕ → GeneralReference.CapacityDatum n := fun j =>
    PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q (Kj j) (hKcompact j)
      ((hKanti (Nat.zero_le j)).trans hK0subset)
  let dlim : GeneralReference.CapacityDatum n :=
    PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q K
      ((hKcompact 0).of_isClosed_subset
        (isClosed_iInter fun j => (hKcompact j).isClosed)
        (iInter_subset Kj 0))
      ((iInter_subset Kj 0).trans hK0subset)
  let μseq : ℕ → Measure U := fun j =>
    GeneralReference.continuationMeasure hn p hp (dseq j)
  let μlim : Measure U := GeneralReference.continuationMeasure hn p hp dlim
  have hU : IsOpen U := by
    change IsOpen (Q.domain.carrier ×ˢ Ioi Q.bottom)
    exact Q.domain.geometry.1.prod isOpen_Ioi
  have hK0U : Kj 0 ⊆ U := by
    intro z hz
    rcases hK0subset hz with ⟨hspace, htime, _⟩
    exact ⟨hspace, htime⟩

  have hRealization (j : ℕ) := PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp
    Q.domain Q.bottom (GeneralReference.compactObstacle (dseq j))
  choose u hu _hsuper hweak hnonneg hupper using hRealization
  obtain ⟨uLim, huLim, _hsuperLim, hweakLim, hnonnegLim, hupperLim⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp Q.domain Q.bottom
      (GeneralReference.compactObstacle dlim)

  have hupperObstacle (j : ℕ) :
      ∀ z : Space n × ℝ,
        (GeneralReference.compactObstacle (dseq j)).function z ≤ 1 := by
    intro z
    by_cases hz : z ∈ Kj j <;>
      simp [GeneralReference.compactObstacle, dseq, PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight, hz]
  have hupperObstacleLim :
      ∀ z : Space n × ℝ,
        (GeneralReference.compactObstacle dlim).function z ≤ 1 := by
    intro z
    by_cases hz : z ∈ K <;>
      simp [GeneralReference.compactObstacle, dlim, PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight, hz]
  have hvalue (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ u j z ∧ u j z ≤ 1 := by
    exact ⟨hnonneg j ⟨z, hz⟩,
      hupper j 1 (hupperObstacle j) ⟨z, hz⟩⟩
  have hvalueLim (z : U) : 0 ≤ uLim z.val ∧ uLim z.val ≤ 1 := by
    exact ⟨hnonnegLim z, hupperLim 1 hupperObstacleLim z⟩

  have hrealizationEq (j : ℕ) (z : U) :
      (u j z.val : EReal) =
        GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle (dseq j)) z := hu j z
  have hrealizationEqLim (z : U) :
      (uLim z.val : EReal) =
        GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle dlim) z := huLim z
  have hcontEq (j : ℕ) (z : U) :
      (GeneralReference.continuationPotential hn p hp (dseq j) z : EReal) =
        GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle (dseq j)) z := by
    exact (continuationPotential_characterization hn p hp (dseq j)
      (GeneralReference.continuationPotential hn p hp (dseq j))).mpr rfl z
  have hcontEqLim (z : U) :
      (GeneralReference.continuationPotential hn p hp dlim z : EReal) =
        GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle dlim) z := by
    exact (continuationPotential_characterization hn p hp dlim
      (GeneralReference.continuationPotential hn p hp dlim)).mpr rfl z
  have huEq (j : ℕ) (z : U) :
      u j z.val = GeneralReference.continuationPotential hn p hp (dseq j) z := by
    apply EReal.coe_injective
    exact (hrealizationEq j z).trans (hcontEq j z).symm
  have huEqLim (z : U) :
      uLim z.val = GeneralReference.continuationPotential hn p hp dlim z := by
    apply EReal.coe_injective
    exact (hrealizationEqLim z).trans (hcontEqLim z).symm

  have hCanonical := PParabolic.GeneralReference.continuationPotential_iInter_of_antitone hn p hp
    Q Kj hKcompact hKanti hK0subset
  have hlimitE : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => (u j z : EReal)) atTop (𝓝 (uLim z : EReal)) := by
    filter_upwards [hCanonical, ae_restrict_mem hU.measurableSet] with z hz hzU
    have hseq : (fun j => (u j z : EReal)) = fun j =>
        (GeneralReference.continuationPotential hn p hp (dseq j)
          ⟨z, hzU⟩ : EReal) := by
      funext j
      exact congrArg (fun x : ℝ => (x : EReal)) (huEq j ⟨z, hzU⟩)
    have hlimEq : (uLim z : EReal) =
        (GeneralReference.continuationPotential hn p hp dlim ⟨z, hzU⟩ : EReal) :=
      congrArg (fun x : ℝ => (x : EReal)) (huEqLim ⟨z, hzU⟩)
    simpa only [hseq, hlimEq] using hz hzU
  have hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => u j z) atTop (𝓝 (uLim z)) := by
    filter_upwards [hlimitE] with z hz
    exact (EReal.tendsto_coe).mp hz

  have hweakWithExists (j : ℕ) :
      ∃ G : Space n × ℝ → HilbertVec n,
        IsWeakSupersolutionWith p U (u j) G :=
    Equation.Internal.Comparison.openSupersolution_exists_raw (hweak j)
  choose G hweakWith using hweakWithExists

  have hμPotential (j : ℕ) :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle (dseq j))) (μseq j) := by
    exact (continuationMeasure_characterization hn p hp (dseq j) (μseq j)).mpr rfl
  have hμPotentialLim :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle dlim)) μlim := by
    exact (continuationMeasure_characterization hn p hp dlim μlim).mpr rfl
  have hRiesz (j : ℕ) : IsRieszMeasure p U (u j) (μseq j) := by
    obtain ⟨_, v, hv, hRieszV⟩ := hμPotential j
    have heq : EqOn v (u j) U := by
      intro z hz
      apply EReal.coe_injective
      calc
        (v z : EReal) =
            GeneralReference.balayage p Q.domain Q.bottom
              (GeneralReference.compactObstacle (dseq j)) ⟨z, hz⟩ := hv ⟨z, hz⟩
        _ = (u j z : EReal) := (hrealizationEq j ⟨z, hz⟩).symm
    exact PParabolic.IsRieszMeasure.congr_on p U hU v (u j) heq
      (μseq j) hRieszV
  have hRieszLim : IsRieszMeasure p U uLim μlim := by
    obtain ⟨_, v, hv, hRieszV⟩ := hμPotentialLim
    have heq : EqOn v uLim U := by
      intro z hz
      apply EReal.coe_injective
      calc
        (v z : EReal) =
            GeneralReference.balayage p Q.domain Q.bottom
              (GeneralReference.compactObstacle dlim) ⟨z, hz⟩ := hv ⟨z, hz⟩
        _ = (uLim z : EReal) := (hrealizationEqLim ⟨z, hz⟩).symm
    exact PParabolic.IsRieszMeasure.congr_on p U hU v uLim heq μlim hRieszV

  have hbound : ∀ C : Set (Space n × ℝ), IsCompact C → C ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict C,
        lower ≤ u j z ∧ u j z ≤ upper := by
    intro C hC hCU
    refine ⟨0, 1, ?_⟩
    intro j
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact hvalue j z (hCU hz)

  obtain ⟨H, hH, hSeqId, hLimId, hTestConv, hLocal, hVague⟩ :=
    PParabolic.Capacity.Internal.tendsto_vaguely_of_local_ae_limit hn hp U hU u G uLim hweakWith hbound hlim
      μlim μseq hRieszLim hRiesz

  let S : Set U := Subtype.val ⁻¹' (Kj 0)
  have hScompact : IsCompact S := by
    dsimp [S]
    exact (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage'
      (hKcompact 0) (by
        simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hK0U)
  have hSeqSupport (j : ℕ) : (μseq j).support ⊆ S := by
    intro z hz
    change z.val ∈ Kj 0
    exact hKanti (Nat.zero_le j) ((capacitaryMeasure_continuation hn p hp
      (dseq j)).2.1 hz)
  let _ : ∀ j, (μseq j).Regular := fun j => (hRiesz j).2.1
  let _ : μlim.Regular := hRieszLim.2.1
  let _ : ∀ j, IsLocallyFiniteMeasure (μseq j) := fun j => (hRiesz j).1
  let _ : IsLocallyFiniteMeasure μlim := hRieszLim.1
  have hSmoothConv : ∀ φ : Analysis.smoothTestSubmodule U,
      Tendsto (fun j => ∫ z : U, φ.val z.val ∂(μseq j)) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μlim)) := fun φ => (hTestConv φ).2
  obtain ⟨hLimSupport, hNullOutside, hFiniteSeq, hFiniteLim, hMassConv,
      χ, hχone, hχSeqMass, hχLimMass⟩ :=
    @Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
      n U hU μseq μlim (fun j => (hRiesz j).2.1) hRieszLim.2.1
      (fun j => (hRiesz j).1) hRieszLim.1 S hScompact hSeqSupport hSmoothConv

  have hR11 (j : ℕ) := capacitaryMeasure_continuation hn p hp (dseq j)
  have hR11Lim := capacitaryMeasure_continuation hn p hp dlim
  have hcapMass (j : ℕ) :
      GeneralReference.parabolicCapacity hn p hp (dseq j) = (μseq j) univ := by
    calc
      GeneralReference.parabolicCapacity hn p hp (dseq j) =
          (GeneralReference.capacitaryMeasure hn p hp (dseq j))
            (Subtype.val ⁻¹' (dseq j).compactSet) := rfl
      _ = (μseq j) univ := (hR11 j).2.2.1.symm
  have hcapMassLim :
      GeneralReference.parabolicCapacity hn p hp dlim = μlim univ := by
    calc
      GeneralReference.parabolicCapacity hn p hp dlim =
          (GeneralReference.capacitaryMeasure hn p hp dlim)
            (Subtype.val ⁻¹' dlim.compactSet) := rfl
      _ = μlim univ := hR11Lim.2.2.1.symm
  have hcapFinite (j : ℕ) :
      GeneralReference.parabolicCapacity hn p hp (dseq j) < ⊤ := (hR11 j).2.2.2.2
  have hcapFiniteLim :
      GeneralReference.parabolicCapacity hn p hp dlim < ⊤ := hR11Lim.2.2.2.2
  have hcapConv : Tendsto
      (fun j => GeneralReference.parabolicCapacity hn p hp (dseq j)) atTop
      (𝓝 (GeneralReference.parabolicCapacity hn p hp dlim)) := by
    have hcapConvMass : Tendsto
        (fun j => GeneralReference.parabolicCapacity hn p hp (dseq j)) atTop
        (𝓝 (μlim univ)) :=
      hMassConv.congr' (Filter.Eventually.of_forall (fun j => (hcapMass j).symm))
    simpa only [hcapMassLim] using hcapConvMass
  have hcapToRealConv : Tendsto
      (fun j => (GeneralReference.parabolicCapacity hn p hp (dseq j)).toReal)
        atTop (𝓝 (GeneralReference.parabolicCapacity hn p hp dlim).toReal) := by
    exact (ENNReal.tendsto_toReal (ne_of_lt hcapFiniteLim)).comp hcapConv

  have hR10 (j : ℕ) := capacitaryPotential_restriction_and_continuation hn p hp (dseq j)
  have hR10Lim := capacitaryPotential_restriction_and_continuation hn p hp dlim
  refine ⟨u, uLim, G, H, χ, hweakWith, ?_, ?_, hlim, ?_, ?_, ?_, ?_,
    hRiesz, hRieszLim,
    hH, hSeqId, hLimId, hTestConv, hLocal, hVague, ?_, hNullOutside,
    hFiniteSeq, hFiniteLim, hMassConv, ?_, hχSeqMass, hχLimMass,
    ?_, ?_, ?_, ?_, hcapConv, hcapToRealConv⟩
  · exact fun j z hz => hvalue j z hz
  · exact hvalueLim
  · intro j
    refine ⟨(hR10 j).1, ?_⟩
    intro z
    exact huEq j z
  · exact fun j => hR11 j
  · refine ⟨hR10Lim.1, ?_⟩
    intro z
    exact huEqLim z
  · exact hR11Lim
  · exact hLimSupport
  · intro z hz
    exact hχone z hz
  · exact hcapMass
  · exact hcapMassLim
  · exact hcapFinite
  · exact hcapFiniteLim

end PParabolic.GeneralReference
