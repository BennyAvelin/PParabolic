/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightMassComparison
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
import PParabolic.Capacity.Compact.OuterObstacleMass
import PParabolic.Capacity.Capacity.CompactContinuation
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization.Proof
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.Regularity.Moser.Cutoff.Measures

/-! The arbitrary-source upper bound and the canonical continuation-measure
admission steps in the `ParabolicCapacityEqSup` proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup

/-- Every admissible source mass on the compact set is bounded by the height-`d.height` parabolic capacity. Convert its profile to the finite comparison class, compare it with each member of one fixed smooth outer-obstacle family, and pass those same obstacle masses to their compact measure limit. (manuscript, `subsec:capacity-foundations`) -/
theorem height_arbitrary_source_maximality {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    ∀ (ν : Measure (GeneralReference.continuation d.domain d.bottom)),
      ν ∈ GeneralReference.admissibleSources p d →
        ν (Subtype.val ⁻¹' d.compactSet) ≤
          GeneralReference.parabolicCapacity hn p hp d := by
  intro ν hν
  have hνmem := hν
  change ν.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
    ∃ u : Space n × ℝ → ℝ,
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        0 ≤ u z ∧ u z ≤ d.height) ∧
      IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) u ∧
      IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) u ν ∧
      GeneralReference.HasZeroReferenceValues p d.domain d.bottom u at hν
  rcases hν with ⟨_hνsupport, ⟨u, hbound, hweak, hriesz, hzero⟩⟩
  have hprofile : (ν, u) ∈ PParabolic.Internal.TierC.ParabolicCapacityEqSup.sourceFiniteProfileClass p d :=
    PParabolic.Internal.TierC.ParabolicCapacityEqSup.mem_sourceFiniteProfileClass_of_admissible_source hn p hp d ν hνmem u
      hbound hweak hriesz hzero

  obtain ⟨ψ, N, T₀, hFamily, hMembers⟩ :=
    PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_mass_comparison_test hn p hp d
  rcases hFamily with
    ⟨hN, hNU, _hNT, hprops, hKsupport, hanti, _hnested, hnear,
      _hpointwiseLimit, _hrealizes⟩
  obtain ⟨_χ, _hsupport, _hsupportN, _hχone, _hχmassSeq, _hχmassLimit,
      _hfiniteSeq, _hfiniteLimit, hmassTendsto, hcapacityTotal⟩ :=
    PParabolic.GeneralReference.tendsto_obstacleMeasure_mass_of_outer_approximation hn p hp d ψ N hN hNU hprops
      hKsupport hanti hnear

  have hsourceMass (j : ℕ) :
      ν (Subtype.val ⁻¹' d.compactSet) ≤
        (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) univ := by
    obtain ⟨v, _hmember, hcompare⟩ := hMembers j
    exact hcompare ν u hprofile
  calc
    ν (Subtype.val ⁻¹' d.compactSet) ≤
        (GeneralReference.continuationMeasure hn p hp d) univ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hmassTendsto
        (Filter.Eventually.of_forall hsourceMass)
    _ = GeneralReference.parabolicCapacity hn p hp d := hcapacityTotal.symm


/-- A precompact spacetime cylinder contained in an open carrier. -/
private structure HeightAdmissionCylinder {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) where
  D : Set (PParabolic.Space n)
  b : ℝ
  T : ℝ
  hD : IsOpen D
  hbT : b < T
  compact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))
  subset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U

/-- Every point of an open spacetime set lies in a precompact open cylinder. -/
private theorem height_point_precompact_cylinder {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ U) :
    ∃ (D : Set (PParabolic.Space n)) (b T : ℝ), IsOpen D ∧ b < T ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) ∧
      closure (PParabolic.spaceTimeCylinder D b T) ⊆ U ∧
      y ∈ PParabolic.spaceTimeCylinder D b T := by
  obtain ⟨V, W, hV, hyV, hW, hyW, hVW⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hy)
  obtain ⟨D, hD, hxD, hDV, hcD⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({y.1} : Set (PParabolic.Space n))) hV
    (singleton_subset_iff.mpr hyV)
  obtain ⟨a, c, ⟨hac, htc⟩, hacW⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hyW)
  let b := (a + y.2) / 2
  let T := (y.2 + c) / 2
  have hb : b < y.2 := by dsimp [b]; linarith only [hac]
  have hT : y.2 < T := by dsimp [T]; linarith only [htc]
  have hclosed :
      closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo (hb.trans hT).ne]
  refine ⟨D, b, T, hD, hb.trans hT, ?_, ?_, ?_⟩
  · rw [hclosed]
    exact hcD.prod isCompact_Icc
  · rw [hclosed]
    intro z hz
    apply hVW
    refine ⟨hDV hz.1, hacW ?_⟩
    dsimp [b, T] at hz
    exact ⟨by linarith only [hac, hz.2.1], by linarith only [htc, hz.2.2]⟩
  · exact ⟨hxD (mem_singleton _), hb, hT⟩

private theorem height_localBochner_of_coherentGradient {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
  classical
  let C (r : HeightAdmissionCylinder U) :=
    PParabolic.spaceTimeCylinder r.D r.b r.T
  have hCop (r : HeightAdmissionCylinder U) : IsOpen (C r) := r.hD.prod isOpen_Ioo
  have hCsub (r : HeightAdmissionCylinder U) : C r ⊆ U :=
    subset_closure.trans r.subset
  have hwhole : U ⊆ ⋃ r : HeightAdmissionCylinder U, C r := by
    intro y hy
    obtain ⟨D, b, T, hD, hbT, hc, hs, hym⟩ :=
      height_point_precompact_cylinder hU hy
    exact mem_iUnion.mpr ⟨⟨D, b, T, hD, hbT, hc, hs⟩, hym⟩
  obtain ⟨s, hs, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover C hCop hwhole
  let I := s
  let _ : Countable I := hs.to_subtype
  have hcover : U = ⋃ i : I, C i.val := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨r, hr⟩ := mem_iUnion.mp (hsub hy)
      obtain ⟨hrs, hyr⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨⟨r, hrs⟩, hyr⟩
    · exact iUnion_subset (fun i => hCsub i.val)
  have hlocalAEM (i : I) :
      AEStronglyMeasurable u (volume.restrict (C i.val)) := by
    let r := i.val
    have hE := hG.2 r.D r.hD r.b r.T r.hbT r.compact r.subset
    rw [← PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact hE.value_memLp.aestronglyMeasurable
  have huAEM : AEStronglyMeasurable u (volume.restrict U) := by
    rw [hcover, aestronglyMeasurable_iUnion_iff]
    exact hlocalAEM
  refine ⟨huAEM, ?_⟩
  intro D hD a b hab hc hsub
  have hclosed :
      closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hDc : IsCompact (closure D) := by
    have hh := hc.image continuous_fst
    rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hab.le)] at hh
    exact hh
  have hDbounded : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  have hE := hG.2 D hD a b hab hc hsub
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD hDbounded a b u hE.value_memLp.aestronglyMeasurable).mpr ⟨G, hE⟩

/-- The positive measure identity in a Riesz realization supplies the weak
supersolution sign; local cylinder energies supply its Bochner data. -/
private theorem height_weakSupersolution_of_rieszMeasure {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (μ : Measure U)
    (hμ : PParabolic.IsRieszMeasure p U u μ) :
    PParabolic.IsWeakSupersolution p U u := by
  obtain ⟨_, _, G, hG, hrep⟩ := hμ
  refine ⟨height_localBochner_of_coherentGradient p U hU u G hG, G, hG, ?_⟩
  intro φ hφ
  rw [(hrep φ).2]
  exact integral_nonneg (fun z => hφ z.val)

/-- The fixed  continuation measure is an
admissible height-`d.height` , and its compact mass is the  capacity.
The  ambient potential witness is used throughout to align its  Riesz
realization, zero-reference data, and all-time height bounds. -/
theorem height_potential_admission {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    PParabolic.GeneralReference.continuationMeasure hn p hp d ∈
        PParabolic.GeneralReference.admissibleSources p d ∧
      PParabolic.GeneralReference.parabolicCapacity hn p hp d =
        (PParabolic.GeneralReference.continuationMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) := by
  let U := PParabolic.GeneralReference.continuation d.domain d.bottom
  let μ : Measure U := PParabolic.GeneralReference.continuationMeasure hn p hp d
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hsupport := PParabolic.GeneralReference.continuationMeasure_support_subset hn p hp d
  obtain ⟨_, u, hu, hzero, hbound, _, _⟩ :=
    PParabolic.Internal.TierC.capacitaryPotential_restriction_and_continuation hn p hp d
  have hpotential :
      PParabolic.GeneralReference.IsPotentialRieszMeasure p U
        (PParabolic.GeneralReference.balayage p d.domain d.bottom
          (PParabolic.GeneralReference.compactObstacle d)) μ := by
    exact (PParabolic.Internal.TierC.continuationMeasure_characterization
      hn p hp d μ).2 rfl
  obtain ⟨_, v, hv, hRieszV⟩ := hpotential
  have hformula : ∀ z : U,
      ((PParabolic.GeneralReference.continuationPotential hn p hp d z : ℝ) : EReal) =
        PParabolic.GeneralReference.balayage p d.domain d.bottom
          (PParabolic.GeneralReference.compactObstacle d) z :=
    (PParabolic.GeneralReference.continuationPotential_characterization hn p hp d
      (PParabolic.GeneralReference.continuationPotential hn p hp d)).2 rfl
  have huBalayage : ∀ z : U,
      (u z.val : EReal) =
        PParabolic.GeneralReference.balayage p d.domain d.bottom
          (PParabolic.GeneralReference.compactObstacle d) z := by
    intro z
    rw [hu z]
    exact hformula z
  have hvu : EqOn v u U := by
    intro z hz
    apply EReal.coe_injective
    calc
      (v z : EReal) =
          PParabolic.GeneralReference.balayage p d.domain d.bottom
            (PParabolic.GeneralReference.compactObstacle d) ⟨z, hz⟩ := hv ⟨z, hz⟩
      _ = (u z : EReal) := (huBalayage ⟨z, hz⟩).symm
  have hRieszU := PParabolic.IsRieszMeasure.congr_on
    p U hU v u hvu μ hRieszV
  have hweak := height_weakSupersolution_of_rieszMeasure p U hU u μ hRieszU
  have hadmissible :
      PParabolic.GeneralReference.continuationMeasure hn p hp d ∈
        PParabolic.GeneralReference.admissibleSources p d := by
    change μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
      ∃ w : PParabolic.Space n × ℝ → ℝ,
        (∀ z ∈ PParabolic.GeneralReference.continuation d.domain d.bottom,
          0 ≤ w z ∧ w z ≤ d.height) ∧
        PParabolic.IsWeakSupersolution p
          (PParabolic.GeneralReference.continuation d.domain d.bottom) w ∧
        PParabolic.IsRieszMeasure p
          (PParabolic.GeneralReference.continuation d.domain d.bottom) w μ ∧
        PParabolic.GeneralReference.HasZeroReferenceValues p d.domain d.bottom w
    refine ⟨hsupport, u, ?_, hweak, hRieszU, hzero⟩
    intro z hz
    exact hbound z hz
  refine ⟨hadmissible, ?_⟩
  exact (PParabolic.GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p hp d).2.2.2.1

end PParabolic.Internal.TierC.ParabolicCapacityEqSup

end
