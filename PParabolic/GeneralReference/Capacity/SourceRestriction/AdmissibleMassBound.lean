/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.GeneralReference.Capacity.SourceRestriction.HomogeneousTail
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.Proof
import PParabolic.Capacity.SourceRestriction.BoundedDensity

/-! Proof-specific mass bound for source restriction. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierC.SourceRestriction

/-- (manuscript, `s:source-restriction`): the
coefficient-one density measure is an admissible source at height `d.height`,
so its mass on the compact set is bounded by the fixed parabolic capacity. -/
theorem admissible_mass_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict
      (PParabolic.GeneralReference.cylinder A)))
    (hf0 : ∀ᵐ z ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ f z)
    (hub : ∀ᵐ z ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A),
      0 ≤ u z ∧ u z ≤ d.height)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ z in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      ∫ z in PParabolic.GeneralReference.cylinder A, f z * φ.val z) :
    (∫ z in d.compactSet, f z) ≤
      (PParabolic.GeneralReference.parabolicCapacity hn p hp d).toReal := by
  classical
  let K := d.compactSet
  let Ω := PParabolic.GeneralReference.continuation d.domain d.bottom
  let g := PParabolic.Capacity.sourceDensityVersion A K f hf
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun z => ENNReal.ofReal
      (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g z)))

  have hsource := PParabolic.Capacity.sourceDensityVersion_spec hn p hp A d hsub u f G hu hf hf0 hub heq
  rcases hsource with
    ⟨_, _, _, _, _, _, _, _, _, _, hνuniv, hνcompact, _⟩

  have hprofile :=
    PParabolic.Internal.TierC.SourceRestriction.homogeneous_tail_profile
      hn p hp A d hsub u f G hu hf hf0 hub heq
  rcases hprofile with
    ⟨_, _, hνsupport, _, ⟨v, H, _, hbound, hlocal, hgradient, hzero, hpotential⟩⟩

  rcases hpotential with ⟨hΩ, w, hwEReal, hRiesz⟩
  have hwOn : EqOn w v Ω := by
    intro z hz
    apply EReal.coe_injective
    simpa using hwEReal ⟨z, hz⟩

  have hwAE : w =ᵐ[volume.restrict Ω] v := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hwOn hz

  have hRieszV : PParabolic.IsRieszMeasure p Ω v ν := by
    rcases hRiesz with ⟨hνloc, hνregular, H', hH', hidentity⟩
    have hH'coherent :
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v H' := by
      refine ⟨hH'.1, ?_⟩
      intro D hD b c hbc hc hsubΩ
      have hE := hH'.2 D hD b c hbc hc hsubΩ
      have hmeasure :
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c =
            (volume : Measure (PParabolic.Space n × ℝ)).restrict
              (PParabolic.spaceTimeCylinder D b c) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        rfl
      have hwv : w =ᵐ[
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c] v := by
        rw [hmeasure]
        filter_upwards [ae_restrict_mem ((hD.prod isOpen_Ioo).measurableSet)] with z hz
        exact hwOn (hsubΩ (subset_closure hz))
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
        hE hwv Filter.EventuallyEq.rfl
    refine ⟨hνloc, hνregular, H', hH'coherent, ?_⟩
    intro φ
    rcases hidentity φ with ⟨hint, heqφ⟩
    have hIntegrand :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H' φ.val =ᵐ[
          volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H' φ.val := by
      filter_upwards [hwAE] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    refine ⟨hint.congr hIntegrand.symm, ?_⟩
    rw [integral_congr_ae hIntegrand]
    exact heqφ

  have hweak : PParabolic.IsWeakSupersolution p Ω v := by
    rcases hRieszV with ⟨_, _, H', hH', hidentity⟩
    refine ⟨hlocal, H', hH', ?_⟩
    intro φ hφ
    rw [(hidentity φ).2]
    exact integral_nonneg fun z => hφ z.val

  have hadmissible : ν ∈ PParabolic.GeneralReference.admissibleSources p d := by
    change ν.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        (∀ z ∈ PParabolic.GeneralReference.continuation d.domain d.bottom,
          0 ≤ v z ∧ v z ≤ d.height) ∧
        PParabolic.IsWeakSupersolution p
          (PParabolic.GeneralReference.continuation d.domain d.bottom) v ∧
        PParabolic.IsRieszMeasure p
          (PParabolic.GeneralReference.continuation d.domain d.bottom) v ν ∧
        PParabolic.GeneralReference.HasZeroReferenceValues p d.domain d.bottom v
    refine ⟨?_, ⟨v, hbound, hweak, hRieszV, hzero⟩⟩
    simpa [K] using hνsupport

  have hmax :=
    (PParabolic.Internal.TierC.parabolicCapacity_eq_sup hn p hp d).2.1
  have hmass_le : ν (Subtype.val ⁻¹' K) ≤
      PParabolic.GeneralReference.parabolicCapacity hn p hp d :=
    hmax ν hadmissible
  have hmass_le' : ENNReal.ofReal (∫ z in K, f z) ≤
      PParabolic.GeneralReference.parabolicCapacity hn p hp d := by
    rw [← hνcompact]
    exact hmass_le

  have hcap_finite :=
    (PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p hp d).2.2.2.2
  have hKsubA : K ⊆ PParabolic.GeneralReference.cylinder A := d.subset.trans hsub
  have hf0K : ∀ᵐ z ∂volume.restrict K, 0 ≤ f z :=
    hf0.filter_mono (ae_mono (Measure.restrict_mono hKsubA le_rfl))
  have hint_nonneg : 0 ≤ ∫ z in K, f z := integral_nonneg_of_ae hf0K
  have hreal := ENNReal.toReal_mono hcap_finite.ne hmass_le'
  rw [ENNReal.toReal_ofReal hint_nonneg] at hreal
  simpa [K] using hreal

end PParabolic.Internal.TierC.SourceRestriction

end
