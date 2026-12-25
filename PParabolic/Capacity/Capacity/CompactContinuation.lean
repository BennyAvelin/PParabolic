/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Capacity.IntrinsicScaling
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Regularity.Moser.Cutoff.Measures
import PParabolic.Supersolutions.RieszMeasure.SourceSupport
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization

/-! Compact support, restriction, and finite mass for continuation measures. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

private structure MeasureRestrictionCylinder {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) where
  D : Set (PParabolic.Space n)
  b : ℝ
  T : ℝ
  hD : IsOpen D
  hbT : b < T
  compact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))
  subset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U

private theorem measure_restriction_precompact_cylinder {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {y : PParabolic.Space n × ℝ} (hy : y ∈ U) :
    ∃ (D : Set (PParabolic.Space n)) (b T : ℝ), IsOpen D ∧ b < T ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) ∧
      closure (PParabolic.spaceTimeCylinder D b T) ⊆ U ∧
      y ∈ PParabolic.spaceTimeCylinder D b T := by
  obtain ⟨V, W, hV, hyV, hW, hyW, hVW⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hy)
  obtain ⟨D, hD, hxD, hDV, hcD⟩ :=
    exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact ({y.1} : Set (PParabolic.Space n))) hV
      (singleton_subset_iff.mpr hyV)
  obtain ⟨a, c, ⟨hac, htc⟩, hacW⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hyW)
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

private theorem measure_restriction_localBochner_of_coherentGradient {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
  classical
  let C (r : MeasureRestrictionCylinder U) :=
    PParabolic.spaceTimeCylinder r.D r.b r.T
  have hCop (r : MeasureRestrictionCylinder U) : IsOpen (C r) :=
    r.hD.prod isOpen_Ioo
  have hCsub (r : MeasureRestrictionCylinder U) : C r ⊆ U :=
    subset_closure.trans r.subset
  have hwhole : U ⊆ ⋃ r : MeasureRestrictionCylinder U, C r := by
    intro y hy
    obtain ⟨D, b, T, hD, hbT, hc, hs, hym⟩ :=
      measure_restriction_precompact_cylinder hU hy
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
  have hDbounded : Bornology.IsBounded D :=
    hDc.isBounded.subset subset_closure
  have hE := hG.2 D hD a b hab hc hsub
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD hDbounded a b u hE.value_memLp.aestronglyMeasurable).mpr ⟨G, hE⟩

private theorem measure_restriction_weak_of_rieszMeasure {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (μ : Measure U)
    (hμ : PParabolic.IsRieszMeasure p U u μ) :
    PParabolic.IsWeakSupersolution p U u := by
  obtain ⟨_, _, G, hG, hrep⟩ := hμ
  refine ⟨measure_restriction_localBochner_of_coherentGradient p U hU u G hG,
    G, hG, ?_⟩
  intro φ hφ
  rw [(hrep φ).2]
  exact integral_nonneg fun z => hφ z.val

/-- The fixed continuation measure is supported on the compact obstacle set.
The continuation representative is aligned with the Riesz
representation before the off-source support theorem is applied. -/
theorem continuationMeasure_support_subset {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    (GeneralReference.continuationMeasure hn p hp d).support ⊆
      Subtype.val ⁻¹' d.compactSet := by
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let μ : Measure U := GeneralReference.continuationMeasure hn p hp d
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi

  obtain ⟨_, u, hu, _, _, hoffP, _⟩ :=
    capacitaryPotential_restriction_and_continuation hn p hp d
  have huBalayage : ∀ z : U,
      (u z.val : EReal) =
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z := by
    apply (PParabolic.GeneralReference.continuationPotential_characterization
      hn p hp d (fun z => u z.val)).mpr
    funext z
    exact hu z

  have hPotential :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d)) μ := by
    exact (PParabolic.GeneralReference.continuationMeasure_characterization
      hn p hp d μ).mpr rfl
  obtain ⟨_, v, hv, hRieszV⟩ := hPotential
  have hvu : EqOn v u U := by
    intro z hz
    apply EReal.coe_injective
    exact (hv ⟨z, hz⟩).trans (huBalayage ⟨z, hz⟩).symm

  have hRieszU : IsRieszMeasure p U u μ :=
    PParabolic.IsRieszMeasure.congr_on p U hU v u hvu μ hRieszV
  obtain ⟨hμloc, hμreg, G, hG, hRepresentationData⟩ := hRieszU
  have hrepresentation (φ : Analysis.smoothTestSubmodule U) :
      (∫ y in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μ :=
    (hRepresentationData φ).2

  let V : Set (Space n × ℝ) := U \ d.compactSet
  have hV : IsOpen V := hU.sdiff d.isCompact.isClosed
  rcases hoffP with ⟨_hcont, hweakV⟩
  rcases hweakV with ⟨hLocalV, Goff, hGoff, hEqOff⟩
  have hGV : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl), ?_⟩
    intro E hE a c hac hcompact hsubset
    exact hG.2 E hE a c hac hcompact (hsubset.trans Set.sdiff_subset)

  have hoff : ∀ φ : Analysis.smoothTestSubmodule U,
      tsupport φ.val ⊆ U \ d.compactSet →
        (∫ y in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
    intro φ hφ
    let φV : Analysis.smoothTestSubmodule V :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
    have hpair :=
      PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
        p V hV u hLocalV G Goff hGV hGoff φV
    have hzeroU (z : Space n × ℝ) (hz : z ∉ U) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hm => hz (hφ hm).1)
    have hzeroV (z : Space n × ℝ) (hz : z ∉ V) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hm => hz (hφ hm))
    calc
      (∫ y in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
          ∫ y in V, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
        calc
          _ = ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume :=
            setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU
          _ = _ :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
      _ = ∫ y in V, Equation.LocalEnergy.Weak.weakIntegrand p u Goff φV.val y := hpair
      _ = 0 := hEqOff φV

  have hsupport :=
    @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation
      n p hn U hU u G μ hμloc hμreg hrepresentation d.compactSet
      d.isCompact.isClosed hoff
  exact hsupport

/-- The
fixed finite capacitary Riesz measure, pushed to ambient spacetime, is the
restriction to its reference cylinder of the fixed continuation Riesz measure.
The finite and full witnesses are aligned on the literal balayage formula,
then the arbitrary-open Riesz restriction theorem gives equality on the actual
subtype carriers. -/
theorem map_capacitaryMeasure_eq_restrict_map_continuationMeasure {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    Measure.map (Subtype.val : PParabolic.GeneralReference.cylinder d.toReferenceCylinder →
      PParabolic.Space n × ℝ)
        (PParabolic.GeneralReference.capacitaryMeasure hn p hp d) =
      (Measure.map (Subtype.val : PParabolic.GeneralReference.continuation d.domain d.bottom →
        PParabolic.Space n × ℝ)
          (PParabolic.GeneralReference.continuationMeasure hn p hp d)).restrict
        (PParabolic.GeneralReference.cylinder d.toReferenceCylinder) := by
  let U := PParabolic.GeneralReference.continuation d.domain d.bottom
  let Q := PParabolic.GeneralReference.cylinder d.toReferenceCylinder
  let μU := PParabolic.GeneralReference.continuationMeasure hn p hp d
  let μQ := PParabolic.GeneralReference.capacitaryMeasure hn p hp d
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hQ : IsOpen Q := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hQU : Q ⊆ U := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioi d.bottom
    exact ⟨hz.1, hz.2.1⟩
  have hMU : PParabolic.GeneralReference.IsPotentialRieszMeasure p U
      (PParabolic.GeneralReference.balayage p d.domain d.bottom
        (PParabolic.GeneralReference.compactObstacle d)) μU := by
    have hchar := PParabolic.GeneralReference.continuationMeasure_characterization
      hn p hp d μU
    exact hchar.mpr (by rfl)
  obtain ⟨_, f, hf, hRieszU⟩ := hMU
  have hMQ : PParabolic.GeneralReference.IsPotentialRieszMeasure p Q
      (fun z : Q => PParabolic.GeneralReference.balayage p d.domain d.bottom
        (PParabolic.GeneralReference.compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩) μQ := by
    have hchar := PParabolic.GeneralReference.capacitaryMeasure_characterization
      hn p hp d μQ
    exact hchar.mpr (by rfl)
  obtain ⟨_, g, hg, hRieszQ⟩ := hMQ
  have hgf : EqOn g f Q := by
    intro z hz
    let zQ : Q := ⟨z, hz⟩
    have hgz := hg zQ
    have hfz := hf ⟨z, hQU hz⟩
    apply EReal.coe_injective
    exact hgz.trans hfz.symm
  have hRieszQf : PParabolic.IsRieszMeasure p Q f μQ :=
    PParabolic.IsRieszMeasure.congr_on
      p Q hQ g f hgf μQ hRieszQ
  have hu : PParabolic.IsWeakSupersolution p U f :=
    measure_restriction_weak_of_rieszMeasure p U hU f μU hRieszU
  obtain ⟨hμUloc, _, GU, hGU, hrepU⟩ := hRieszU
  obtain ⟨hμQloc, hμQreg, GQ, hGQ, hrepQ⟩ := hRieszQf
  have hset :=
    @PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source n p U Q
      hU hQ hQU f hu GU hGU μU hμUloc (fun φ => (hrepU φ).2)
      μQ hμQloc hμQreg GQ hGQ hrepQ
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.restrict_apply' hQ.measurableSet,
    Measure.map_apply measurable_subtype_coe (hs.inter hQ.measurableSet)]
  have hpre : (Subtype.val : Q → PParabolic.Space n × ℝ) ⁻¹' s =
      (Subtype.val : Q → PParabolic.Space n × ℝ) ⁻¹' (s ∩ Q) := by
    ext z
    simp [Q]
  rw [hpre]
  exact hset (s ∩ Q) Set.inter_subset_right

/-- Compact support and the Radon property make the fixed continuation mass
finite; restriction to the finite cylinder identifies that same mass with
 capacity. -/
theorem continuationMeasure_univ_eq_capacity_and_lt_top {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    (PParabolic.GeneralReference.continuationMeasure hn p hp d) univ =
        (PParabolic.GeneralReference.continuationMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) ∧
      (PParabolic.GeneralReference.continuationMeasure hn p hp d) univ < ⊤ ∧
      (PParabolic.GeneralReference.continuationMeasure hn p hp d) univ =
        (PParabolic.GeneralReference.capacitaryMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) ∧
      PParabolic.GeneralReference.parabolicCapacity hn p hp d =
        (PParabolic.GeneralReference.continuationMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) ∧
      PParabolic.GeneralReference.parabolicCapacity hn p hp d < ⊤ := by
  let U := PParabolic.GeneralReference.continuation d.domain d.bottom
  let Q := PParabolic.GeneralReference.cylinder d.toReferenceCylinder
  let μU := PParabolic.GeneralReference.continuationMeasure hn p hp d
  let μQ := PParabolic.GeneralReference.capacitaryMeasure hn p hp d
  let A : Set U := Subtype.val ⁻¹' d.compactSet
  let B : Set Q := Subtype.val ⁻¹' d.compactSet

  have hKU : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  let f : d.compactSet → U := fun z => ⟨z.val, hKU z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : Set.range f = A := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hAcompact : IsCompact A := by
    rw [← hrange]
    exact @isCompact_range _ _ inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf

  have hchar := PParabolic.GeneralReference.continuationMeasure_characterization
    hn p hp d μU
  obtain ⟨_, _, _, hRiesz⟩ := hchar.mpr rfl
  have hμloc : IsLocallyFiniteMeasure μU := hRiesz.1
  let _ : IsLocallyFiniteMeasure μU := hμloc
  let _ : Measure.Regular μU := hRiesz.2.1

  have hsupport := PParabolic.GeneralReference.continuationMeasure_support_subset
    hn p hp d
  have hAcompl : Aᶜ ⊆ μU.supportᶜ := by
    intro z hz hsupp
    exact hz (hsupport hsupp)
  have hnull : μU Aᶜ = 0 := by
    exact measure_mono_null hAcompl (by simp)

  have hAfinite : μU A < ⊤ := by
    have hμcompact : IsFiniteMeasureOnCompacts μU :=
      @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ μU hμloc
    exact @IsCompact.measure_lt_top _ _ _ μU hμcompact A hAcompact
  have htotal_eq : μU univ = μU A := by
    calc
      μU univ = μU (A ∪ Aᶜ) := by rw [union_compl_self]
      _ = μU A + μU Aᶜ := measure_union disjoint_compl_right hAcompact.measurableSet.compl
      _ = μU A := by rw [hnull, add_zero]
  have htotal_finite : μU univ < ⊤ := by rw [htotal_eq]; exact hAfinite

  have hQopen : IsOpen Q := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hfiniteMass : μQ B = μU A := by
    have hres := PParabolic.GeneralReference.map_capacitaryMeasure_eq_restrict_map_continuationMeasure hn p hp d
    have hEval := congrArg (fun m : Measure (PParabolic.Space n × ℝ) => m d.compactSet) hres
    rw [Measure.map_apply measurable_subtype_coe d.isCompact.measurableSet,
      Measure.restrict_apply' hQopen.measurableSet,
      Measure.map_apply measurable_subtype_coe
        (d.isCompact.measurableSet.inter hQopen.measurableSet)] at hEval
    rw [Set.inter_eq_left.mpr d.subset] at hEval
    change μQ B = μU A
    exact hEval

  have hcapacity : PParabolic.GeneralReference.parabolicCapacity hn p hp d = μU A := by
    change μQ B = μU A
    exact hfiniteMass
  refine ⟨htotal_eq, htotal_finite, ?_, hcapacity, ?_⟩
  · calc
      μU univ = μU A := htotal_eq
      _ = μQ B := hfiniteMass.symm
  · rw [hcapacity]
    exact hAfinite

end PParabolic.GeneralReference

end
