/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleMeasure

import PParabolic.GeneralReference.IsPotentialRieszMeasure
import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Obstacle.Reduction.CompactSupport
import PParabolic.Obstacle.Reduction.OffSupportReplacement

/-! Finite mass and support properties of the canonical obstacle measure. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- (, (manuscript, `subsec:capacity-foundations`; `def:parabolic-capacity`)): for the fixed
obstacle measure selected by `obstacleMeasure`, the canonical real balayage has zero source
pairing off the obstacle support, and that same measure is supported on the obstacle support. -/
theorem obstacleMeasure_support_subset_tsupport {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U : Set (Space n × ℝ) := GeneralReference.continuation D b
    let u : Space n × ℝ → ℝ := fun z =>
      @dite ℝ (z ∈ U) (Classical.propDecidable (z ∈ U))
        (fun hz => (GeneralReference.balayage p D b ψ ⟨z, hz⟩).toReal)
        (fun _ => 0)
    let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
    (∃ G : Space n × ℝ → HilbertVec n,
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        ∀ φ : Analysis.smoothTestSubmodule U,
          tsupport φ.val ⊆ U \ tsupport ψ.function →
            (∫ y in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0) ∧
      μ.support ⊆ {z : U | z.val ∈ tsupport ψ.function} := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let u : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then
      (GeneralReference.balayage p D b ψ ⟨z, hz⟩).toReal
    else 0
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Set.Ioi b)
    exact D.geometry.1.prod isOpen_Ioi

  have hProvider := GeneralReference.existsUnique_obstacleMeasure hn p hp D b ψ
  have hPotential :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p D b ψ) μ := by
    change GeneralReference.IsPotentialRieszMeasure p U
      (GeneralReference.balayage p D b ψ)
      (Classical.choose hProvider.exists)
    exact Classical.choose_spec hProvider.exists
  rcases hPotential with ⟨_hOpen, v, hv, hRieszV⟩

  have hvu : EqOn v u U := by
    intro z hz
    have h := congrArg EReal.toReal (hv ⟨z, hz⟩)
    dsimp [u]
    rw [dif_pos hz]
    simpa only [EReal.toReal_coe] using h

  have hRiesz :=
    PParabolic.IsRieszMeasure.congr_on p U hU v u hvu μ hRieszV
  rcases hRiesz with ⟨hμloc, hμreg, G, hG, hRepresentationData⟩
  have hrepresentation (φ : Analysis.smoothTestSubmodule U) :
      (∫ y in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μ :=
    (hRepresentationData φ).2

  have hCanonical :
      IsPParabolic p (U \ tsupport ψ.function) u := by
    simpa only [U, u] using
      (PParabolic.GeneralReference.isPParabolic_balayage_off_support hn p hp D b ψ)
  have hV : IsOpen (U \ tsupport ψ.function) :=
    hU.sdiff (isClosed_tsupport ψ.function)
  rcases hCanonical with ⟨_hcont, hweakV⟩
  rcases hweakV with ⟨hLocalV, Goff, hGoff, hEqOff⟩

  have hGV :
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (U \ tsupport ψ.function) u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl), ?_⟩
    intro E hE a c hac hcompact hsubset
    exact hG.2 E hE a c hac hcompact (hsubset.trans Set.sdiff_subset)

  have hoff :
      ∀ φ : Analysis.smoothTestSubmodule U,
        tsupport φ.val ⊆ U \ tsupport ψ.function →
          (∫ y in U,
            Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
    intro φ hφ
    let φV : Analysis.smoothTestSubmodule (U \ tsupport ψ.function) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
    have hpair :=
      PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
        p (U \ tsupport ψ.function) hV u hLocalV G Goff hGV hGoff φV
    have hzeroU (z : Space n × ℝ) (hz : z ∉ U) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hm => hz (hφ hm).1)
    have hzeroV (z : Space n × ℝ) (hz : z ∉ U \ tsupport ψ.function) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hm => hz (hφ hm))
    calc
      (∫ y in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
          ∫ y in U \ tsupport ψ.function,
            Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
        calc
          _ = ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume :=
            setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU
          _ = _ :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
      _ = ∫ y in U \ tsupport ψ.function,
            Equation.LocalEnergy.Weak.weakIntegrand p u Goff φV.val y := hpair
      _ = 0 := hEqOff φV

  have hsupport :=
    @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation
      n p hn U hU u G μ hμloc hμreg hrepresentation (tsupport ψ.function)
      (isClosed_tsupport ψ.function) hoff
  exact ⟨⟨G, hG, hoff⟩, hsupport⟩

/-- (manuscript, `def:parabolic-capacity`): the fixed obstacle measure is concentrated on the
compact obstacle support, so its total mass is the mass of that compact set and is finite. -/
theorem obstacleMeasure_mass_eq_tsupport_mass_and_lt_top {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U : Set (Space n × ℝ) := GeneralReference.continuation D b
    let K : Set (Space n × ℝ) := tsupport ψ.function
    let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
    μ Set.univ = μ (Subtype.val ⁻¹' K) ∧ μ (Subtype.val ⁻¹' K) < ⊤ := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let K : Set (Space n × ℝ) := tsupport ψ.function
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ

  have hgeometry := PParabolic.GeneralReference.ObstacleDatum.exists_compact_obstacle_support_buffers D b ψ
  have hKcompact : IsCompact K := hgeometry.1
  have hKU : K ⊆ U := hgeometry.2.1

  let Ksub : Set U := Subtype.val ⁻¹' K
  have hsource := obstacleMeasure_support_subset_tsupport hn p hp D b ψ
  have hsupport : μ.support ⊆ Ksub := by
    change μ.support ⊆ {z : U | z.val ∈ K}
    exact hsource.2

  have hprovider := GeneralReference.existsUnique_obstacleMeasure hn p hp D b ψ
  have hpotential :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p D b ψ) μ := by
    change GeneralReference.IsPotentialRieszMeasure p U
      (GeneralReference.balayage p D b ψ)
      (Classical.choose hprovider.exists)
    exact Classical.choose_spec hprovider.exists
  rcases hpotential with ⟨_hopen, _v, _hv, hRiesz⟩
  let : IsLocallyFiniteMeasure μ := hRiesz.1
  let : Measure.Regular μ := hRiesz.2.1

  let f : K → U := fun z => ⟨z.val, hKU z.property⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Ksub := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      refine ⟨⟨z.val, hz⟩, ?_⟩
      exact Subtype.ext rfl
  have hKsubCompact : IsCompact Ksub := by
    rw [← hrange]
    exact @isCompact_range K U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp hKcompact) f hf

  have hcompl : μ Ksubᶜ = 0 := by
    have hsubset : Ksubᶜ ⊆ μ.supportᶜ := by
      intro z hz hmem
      exact hz (hsupport hmem)
    apply le_antisymm
    · calc
        μ Ksubᶜ ≤ μ μ.supportᶜ := measure_mono hsubset
        _ = 0 := by simp
    · exact bot_le
  have hmass_eq : μ Ksub = μ (Set.univ : Set U) := by
    exact measure_eq_measure_of_null_sdiff (Set.subset_univ Ksub) (by
      have hsets : (Set.univ : Set U) \ Ksub = Ksubᶜ := by
        ext z
        simp
      rw [hsets]
      exact hcompl)
  exact ⟨hmass_eq.symm, hKsubCompact.measure_lt_top⟩
end PParabolic.GeneralReference
