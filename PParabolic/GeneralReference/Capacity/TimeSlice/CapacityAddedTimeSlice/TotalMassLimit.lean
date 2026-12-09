/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterPotentialLimit
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.RieszVagueLimit
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Analysis.TestFunctions.SmoothTest
import PParabolic.Analysis.TestFunctions.TestCarrier
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.Capacity.Capacity.CompactContinuation
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Capacity.ParabolicCapacityTopIndependent.Proof

/-! Proof-specific total-mass limits for capacity added-time slices. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal CompactlySupported

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice


/-- The common-support mass conclusion retains the actual cutoff, finite masses, and total-mass limit for one fixed sequence. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
structure CommonSupportMassLimit {n : ℕ}
    {U : Set (Space n × ℝ)} (μi : ℕ → Measure U) (μ : Measure U)
    (S : Set U) where
  cutoff : Analysis.smoothTestSubmodule U
  cutoff_one : ∀ z : U, z ∈ S → cutoff.val z.val = 1
  cutoff_sequence_mass : ∀ i,
    ENNReal.ofReal (∫ z : U, cutoff.val z.val ∂μi i) = (μi i) Set.univ
  cutoff_limit_mass :
    ENNReal.ofReal (∫ z : U, cutoff.val z.val ∂μ) = μ Set.univ
  sequence_finite : ∀ i, (μi i) Set.univ < ⊤
  limit_finite : μ Set.univ < ⊤
  mass_tendsto : Tendsto (fun i => (μi i) Set.univ) atTop (𝓝 (μ Set.univ))

private noncomputable def commonSupportMassLimitOfVague {n : ℕ}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    (μi : ℕ → Measure U) (μ : Measure U)
    [∀ i, Measure.Regular (μi i)] [Measure.Regular μ]
    [∀ i, IsLocallyFiniteMeasure (μi i)] [IsLocallyFiniteMeasure μ]
    (S : Set U) (hS : IsCompact S)
    (hsupp : ∀ i, (μi i).support ⊆ S)
    (hvague : ∀ f : C_c(U, ℝ),
      Tendsto (fun i => ∫ z : U, f z ∂μi i) atTop
        (𝓝 (∫ z : U, f z ∂μ))) :
    CommonSupportMassLimit μi μ S := by
  classical
  have hlim (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun i => ∫ z : U, φ.val z.val ∂μi i) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ)) := by
    simpa only [Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using
      hvague (Analysis.Internal.PotentialTheory.restrictSmoothTest φ)
  have hmass := Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
    U hU μi μ S hS hsupp hlim
  let χ := Classical.choose hmass.2.2.2.2.2
  have hχ := Classical.choose_spec hmass.2.2.2.2.2
  exact ⟨χ, hχ.1, hχ.2.1, hχ.2.2, hmass.2.2.1,
    hmass.2.2.2.1, hmass.2.2.2.2.1⟩

private theorem transport_measure_univ {n : ℕ}
    {s t : Set (Space n × ℝ)} (h : s = t) (μ : Measure s) :
    (transportMeasure h μ) Set.univ = μ Set.univ := by
  cases h
  rfl

/-- The fixed source sequences, their common-support cutoffs and total-mass limits, and the compact-collar capacity limits refer to the same `rieszVague` witness. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
structure TotalMassLimitData {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (F V : Set (Space n × ℝ)) (hF : IsCompact F)
    (hV : IsOpen V) (hVQ : V ⊆ GeneralReference.cylinder d.toReferenceCylinder)
    (hKV : d.compactSet ⊆ V) (hFV : F ⊆ V)
    (A : OuterObstacleData d.domain d.bottom d.compactSet V d.height)
    (B : OuterObstacleData d.domain d.bottom F V d.height) where
  rieszVague : RieszVagueData hn p hp d F V A B
  outerMass : ∀ c : OuterPotentialFamily,
    CommonSupportMassLimit
      (fun m => rieszVague.outerMeasure c m) (rieszVague.limitMeasure c)
      {z : GeneralReference.continuation d.domain d.bottom |
        z.val ∈ rieszVague.commonSupport}
  collarMass : ∀ c : OuterPotentialFamily,
    CommonSupportMassLimit
      (fun m => rieszVague.collarMeasure c m) (rieszVague.limitMeasure c)
      {z : GeneralReference.continuation d.domain d.bottom |
        z.val ∈ rieszVague.commonSupport}
  collarCapacity_eq_mass : ∀ c m,
    GeneralReference.parabolicCapacity hn p hp (rieszVague.collarDatum c m) =
      (rieszVague.collarMeasure c m) Set.univ
  limitCapacity_eq_mass : ∀ c,
    GeneralReference.parabolicCapacity hn p hp (rieszVague.limitDatum c) =
      (rieszVague.limitMeasure c) Set.univ
  collarCapacity_finite : ∀ c m,
    GeneralReference.parabolicCapacity hn p hp (rieszVague.collarDatum c m) < ⊤
  limitCapacity_finite : ∀ c,
    GeneralReference.parabolicCapacity hn p hp (rieszVague.limitDatum c) < ⊤
  collarCapacity_tendsto : ∀ c,
    Tendsto
      (fun m => GeneralReference.parabolicCapacity hn p hp (rieszVague.collarDatum c m))
      atTop (𝓝 (GeneralReference.parabolicCapacity hn p hp (rieszVague.limitDatum c)))
  collarCapacity_toReal_tendsto : ∀ c,
    Tendsto
      (fun m => (GeneralReference.parabolicCapacity hn p hp
        (rieszVague.collarDatum c m)).toReal)
      atTop
      (𝓝 ((GeneralReference.parabolicCapacity hn p hp
        (rieszVague.limitDatum c)).toReal))
  collarCapacity_topIndependent : ∀ c m (t : ℝ)
    (hbt : (rieszVague.collarDatum c m).bottom < t)
    (hK : (rieszVague.collarDatum c m).compactSet ⊆
      spaceTimeCylinder (rieszVague.collarDatum c m).domain.carrier
        (rieszVague.collarDatum c m).bottom t),
    GeneralReference.parabolicCapacity hn p hp
      {rieszVague.collarDatum c m with top := t, bottom_lt_top := hbt, subset := hK} =
    GeneralReference.parabolicCapacity hn p hp (rieszVague.collarDatum c m)
  limitCapacity_topIndependent : ∀ c (t : ℝ)
    (hbt : (rieszVague.limitDatum c).bottom < t)
    (hK : (rieszVague.limitDatum c).compactSet ⊆
      spaceTimeCylinder (rieszVague.limitDatum c).domain.carrier
        (rieszVague.limitDatum c).bottom t),
    GeneralReference.parabolicCapacity hn p hp
      {rieszVague.limitDatum c with top := t, bottom_lt_top := hbt, subset := hK} =
    GeneralReference.parabolicCapacity hn p hp (rieszVague.limitDatum c)

/-- (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`): for the same source-generated outer and compact-collar sequences
as, pass their common-support vague limits through a
single compact cutoff. The compact-collar recipe masses are exactly their
parabolic capacities, which also converge after taking `toReal`. -/
theorem total_mass_limit {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (F V : Set (Space n × ℝ)) (hF : IsCompact F)
    (hV : IsOpen V) (hVQ : V ⊆ GeneralReference.cylinder d.toReferenceCylinder)
    (hKV : d.compactSet ⊆ V) (hFV : F ⊆ V)
    (A : OuterObstacleData d.domain d.bottom d.compactSet V d.height)
    (B : OuterObstacleData d.domain d.bottom F V d.height) :
    Nonempty (TotalMassLimitData hn p hp d F V hF hV hVQ hKV hFV A B) := by
  classical
  obtain ⟨R⟩ := PParabolic.Internal.TierC.CapacityAddedTimeSlice.riesz_vague hn p hp d F V hF hV hVQ hKV hFV A B
  let U := GeneralReference.continuation d.domain d.bottom
  let S : Set U := {z | z.val ∈ R.commonSupport}
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hS : IsCompact S := by
    let f : R.commonSupport → U := fun z =>
      ⟨z.val, R.commonSupport_continuation z.property⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hrange : Set.range f = S := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact x.property
      · intro hz
        exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
    rw [← hrange]
    exact @isCompact_range _ _ inferInstance inferInstance
      (isCompact_iff_compactSpace.mp R.commonSupport_compact) f hf
  have houter (c : OuterPotentialFamily) :
      CommonSupportMassLimit
        (fun m => R.outerMeasure c m) (R.limitMeasure c) S := by
    let _ : ∀ m, Measure.Regular (R.outerMeasure c m) :=
      fun m => (R.outerRiesz c m).2.1
    let _ : Measure.Regular (R.limitMeasure c) := (R.limitRiesz c).2.1
    let _ : ∀ m, IsLocallyFiniteMeasure (R.outerMeasure c m) :=
      fun m => (R.outerRiesz c m).1
    let _ : IsLocallyFiniteMeasure (R.limitMeasure c) := (R.limitRiesz c).1
    exact commonSupportMassLimitOfVague hU
      (fun m => R.outerMeasure c m) (R.limitMeasure c) S hS
      (R.outerSupport c) (R.outerVague c)
  have hcollar (c : OuterPotentialFamily) :
      CommonSupportMassLimit
        (fun m => R.collarMeasure c m) (R.limitMeasure c) S := by
    let _ : ∀ m, Measure.Regular (R.collarMeasure c m) :=
      fun m => (R.collarRiesz c m).2.1
    let _ : Measure.Regular (R.limitMeasure c) := (R.limitRiesz c).2.1
    let _ : ∀ m, IsLocallyFiniteMeasure (R.collarMeasure c m) :=
      fun m => (R.collarRiesz c m).1
    let _ : IsLocallyFiniteMeasure (R.limitMeasure c) := (R.limitRiesz c).1
    exact commonSupportMassLimitOfVague hU
      (fun m => R.collarMeasure c m) (R.limitMeasure c) S hS
      (R.collarSupport c) (R.collarVague c)
  have hcapCollar (c : OuterPotentialFamily) (m : ℕ) :
      GeneralReference.parabolicCapacity hn p hp (R.collarDatum c m) =
        (R.collarMeasure c m) Set.univ := by
    have hmass := capacitaryMeasure_continuation hn p hp (R.collarDatum c m)
    have htotal := PParabolic.GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p hp (R.collarDatum c m)
    calc
      GeneralReference.parabolicCapacity hn p hp (R.collarDatum c m) =
          GeneralReference.continuationMeasure hn p hp (R.collarDatum c m)
            (Subtype.val ⁻¹' (R.collarDatum c m).compactSet) := hmass.2.2.2.1
      _ = GeneralReference.continuationMeasure hn p hp (R.collarDatum c m) Set.univ :=
        htotal.1.symm
      _ = (R.collarMeasure c m) Set.univ := by
        rw [R.collarMeasureRecipe c m]
        exact (transport_measure_univ (R.collarCarrierEq c m)
          (GeneralReference.continuationMeasure hn p hp (R.collarDatum c m))).symm
  have hcapLimit (c : OuterPotentialFamily) :
      GeneralReference.parabolicCapacity hn p hp (R.limitDatum c) =
        (R.limitMeasure c) Set.univ := by
    have hmass := capacitaryMeasure_continuation hn p hp (R.limitDatum c)
    have htotal := PParabolic.GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p hp (R.limitDatum c)
    calc
      GeneralReference.parabolicCapacity hn p hp (R.limitDatum c) =
          GeneralReference.continuationMeasure hn p hp (R.limitDatum c)
            (Subtype.val ⁻¹' (R.limitDatum c).compactSet) := hmass.2.2.2.1
      _ = GeneralReference.continuationMeasure hn p hp (R.limitDatum c) Set.univ :=
        htotal.1.symm
      _ = (R.limitMeasure c) Set.univ := by
        rw [R.limitMeasureRecipe c]
        exact (transport_measure_univ (R.limitCarrierEq c)
          (GeneralReference.continuationMeasure hn p hp (R.limitDatum c))).symm
  have hcapConv (c : OuterPotentialFamily) :
      Tendsto
        (fun m => GeneralReference.parabolicCapacity hn p hp (R.collarDatum c m))
        atTop (𝓝 (GeneralReference.parabolicCapacity hn p hp (R.limitDatum c))) := by
    simpa only [hcapCollar c, hcapLimit c] using (hcollar c).mass_tendsto
  have hcapFinite (c : OuterPotentialFamily) (m : ℕ) :
      GeneralReference.parabolicCapacity hn p hp (R.collarDatum c m) < ⊤ :=
    (capacitaryMeasure_continuation hn p hp (R.collarDatum c m)).2.2.2.2
  have hcapLimitFinite (c : OuterPotentialFamily) :
      GeneralReference.parabolicCapacity hn p hp (R.limitDatum c) < ⊤ :=
    (capacitaryMeasure_continuation hn p hp (R.limitDatum c)).2.2.2.2
  have hcapRealConv (c : OuterPotentialFamily) :
      Tendsto
        (fun m => (GeneralReference.parabolicCapacity hn p hp
          (R.collarDatum c m)).toReal)
        atTop (𝓝 ((GeneralReference.parabolicCapacity hn p hp
          (R.limitDatum c)).toReal)) :=
    (ENNReal.tendsto_toReal (ne_of_lt (hcapLimitFinite c))).comp (hcapConv c)
  refine ⟨{
    rieszVague := R
    outerMass := ?_
    collarMass := ?_
    collarCapacity_eq_mass := hcapCollar
    limitCapacity_eq_mass := hcapLimit
    collarCapacity_finite := hcapFinite
    limitCapacity_finite := hcapLimitFinite
    collarCapacity_tendsto := hcapConv
    collarCapacity_toReal_tendsto := hcapRealConv
    collarCapacity_topIndependent := ?_
    limitCapacity_topIndependent := ?_ }⟩
  · intro c
    simpa only [U, S] using houter c
  · intro c
    simpa only [U, S] using hcollar c
  · intro c m t hbt hK
    exact parabolicCapacity_top_independent hn p hp (R.collarDatum c m) t hbt hK
  · intro c t hbt hK
    exact parabolicCapacity_top_independent hn p hp (R.limitDatum c) t hbt hK


end PParabolic.Internal.TierC.CapacityAddedTimeSlice
