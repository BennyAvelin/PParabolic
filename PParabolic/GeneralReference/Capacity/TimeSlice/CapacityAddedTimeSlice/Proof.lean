/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.Proof
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.MixedMassLimit
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterPotentialLimit
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.ParabolicCapacity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set MeasureTheory Filter
open PParabolic.GeneralReference
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

private theorem cAddedSliceCapacityDatum_ext {n : ℕ}
    {e d : GeneralReference.CapacityDatum n}
    (hD : e.domain = d.domain) (hb : e.bottom = d.bottom)
    (ht : e.top = d.top) (ha : e.height = d.height)
    (hK : e.compactSet = d.compactSet) : e = d := by
  cases e with
  | mk ec ea eK ehp ehc ehs =>
    cases ec with
    | mk eD eb et ebt =>
      cases d with
      | mk dc da dK dhp dhc dhs =>
        cases dc with
        | mk dD db dt dbt =>
          dsimp at hD hb ht ha hK
          cases hD
          cases hb
          cases ht
          cases ha
          cases hK
          rfl

/-- The mixed mass jump gives the exact added-slice capacity identity. (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem capacity_added_time_slice {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (d : GeneralReference.CapacityDatum n)
    (T : ℝ) (hT : T ∈ Ioo d.bottom d.top)
    (hbefore : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom T)
    (x0 : PParabolic.Space n) (ρ : ℝ)
    (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆
      d.domain.carrier) :
    let F := (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ)
    let S := F ×ˢ ({T} : Set ℝ)
    let e : GeneralReference.CapacityDatum n :=
      { d with
        compactSet := d.compactSet ∪ S
        isCompact := d.isCompact.union (((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton)
        subset := union_subset d.subset (by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩) }
    (GeneralReference.parabolicCapacity hn p hp e).toReal -
      (GeneralReference.parabolicCapacity hn p hp d).toReal =
      ∫ x : F, (d.height - GeneralReference.capacitaryPotential hn p hp d
        ⟨(x.val,T), hF x.property, hT⟩)
        ∂Measure.comap (Subtype.val : F → PParabolic.Space n) (volume.restrict F) := by
  classical
  dsimp only
  let F : Set (PParabolic.Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
  let S : Set (PParabolic.Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
  let e : GeneralReference.CapacityDatum n :=
    { d with
      compactSet := d.compactSet ∪ S
      isCompact := d.isCompact.union (((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
          (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton)
      subset := union_subset d.subset (by
        rintro ⟨x,t⟩ ⟨hx,ht⟩
        have ht' : t = T := ht
        subst t
        exact ⟨hF hx, hT⟩) }
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  have hFmeas : MeasurableSet F := hFcompact.measurableSet
  have hScompact : IsCompact S := by
    dsimp [S]
    exact hFcompact.prod isCompact_singleton
  have hKbefore : ∀ z ∈ d.compactSet, z.2 < T := by
    intro z hz
    have hz' := hbefore hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom T at hz'
    exact hz'.2.2
  obtain ⟨M⟩ := PParabolic.Internal.TierC.CapacityAddedTimeSlice.mixed_mass_limit hn p hp d T hT hKbefore x0 ρ (by
    simpa [F] using hF)

  have hScontinuation : S ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    rcases hz with ⟨hzF, hzT⟩
    have htime : z.2 = T := by simpa using hzT
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    rw [htime]
    exact ⟨hF hzF, hT.1⟩
  have hSfree : S ⊆ GeneralReference.continuation d.domain d.bottom \ M.A.support := by
    intro z hz
    refine ⟨hScontinuation hz, ?_⟩
    intro hzsupport
    have htime : z.2 = T := by rcases hz with ⟨_, ht⟩; simpa using ht
    have hbefore' : z.2 < T := M.oldSupportBefore hzsupport
    rw [htime] at hbefore'
    exact (lt_irrefl T hbefore').elim
  have hUniformF : TendstoUniformlyOn
      (fun m (x : F) => M.oldValue m (x.val,T))
      (fun x : F => M.oldLimitValue (x.val,T)) atTop Set.univ := by
    have h := M.oldUniform S hScompact hSfree
    have hcomp := h.comp (fun x : F => (x.val,T))
    have hpre : (fun x : F => (x.val,T)) ⁻¹' S = Set.univ := by
      ext x
      simp [S]
    rw [hpre] at hcomp
    exact hcomp

  have hOldValueContinuous : ∀ m,
      ContinuousOn (M.oldValue m) (GeneralReference.continuation d.domain d.bottom) := by
    intro m
    have hdatumFunction :
        (M.total.rieszVague.outerDatum .retained m).function = M.A.obstacle m := by
      rw [M.total.rieszVague.outerDatum_function .retained m]
      simp [PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialFunction]
    have hrep (z : GeneralReference.continuation d.domain d.bottom) :
        (M.oldValue m z.val : EReal) =
          GeneralReference.balayage p d.domain d.bottom
            (M.total.rieszVague.outerDatum .retained m) z := by
      rw [M.oldValue_eq m z]
      exact M.total.rieszVague.outerRep .retained m z
    obtain ⟨v, hvBal, hvcont⟩ :=
      balayage_continuousOn hn p hp d.domain d.bottom
        (M.total.rieszVague.outerDatum .retained m)
        (hdatumFunction.symm ▸ (M.A.properties m).1)
    have hEq : EqOn (M.oldValue m) v
        (GeneralReference.continuation d.domain d.bottom) := by
      intro z hz
      apply EReal.coe_injective
      exact (hrep ⟨z,hz⟩).trans (hvBal ⟨z,hz⟩).symm
    exact hvcont.congr hEq

  have hOldSeqContinuous : ∀ m, Continuous (fun x : F => M.oldValue m (x.val,T)) := by
    intro m
    apply continuousOn_univ.mp
    exact (hOldValueContinuous m).comp
      (continuous_subtype_val.prodMk continuous_const).continuousOn
      (fun x _ => ⟨hF x.property, hT.1⟩)
  have hOldLimitContinuous : Continuous (fun x : F => M.oldLimitValue (x.val,T)) :=
    continuousOn_univ.mp <|
      hUniformF.continuousOn
        (Frequently.of_forall fun m => (hOldSeqContinuous m).continuousOn)

  have hRetainedDatum : M.total.rieszVague.limitDatum .retained = d :=
    cAddedSliceCapacityDatum_ext
      (M.total.rieszVague.limitDomain .retained)
      (M.total.rieszVague.limitBottom .retained)
      (M.total.rieszVague.limitTop .retained)
      (M.total.rieszVague.limitHeight .retained)
      (by simpa [PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialSet] using
        M.total.rieszVague.limitCompactSet .retained)
  have hUnionDatum : M.total.rieszVague.limitDatum .union = e :=
    cAddedSliceCapacityDatum_ext
      (M.total.rieszVague.limitDomain .union)
      (M.total.rieszVague.limitBottom .union)
      (M.total.rieszVague.limitTop .union)
      (M.total.rieszVague.limitHeight .union) (by
      simpa [PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialSet, F, S, e] using
        M.total.rieszVague.limitCompactSet .union)

  have hRetainedRep : ∀ z : GeneralReference.continuation d.domain d.bottom,
      (M.total.rieszVague.limitValue .retained z.val : EReal) =
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z := by
    have hrep := M.total.rieszVague.limitRep .retained
    rw [hRetainedDatum] at hrep
    exact hrep
  have hRetainedCanonical : ∀ z : GeneralReference.continuation d.domain d.bottom,
      M.total.rieszVague.limitValue .retained z.val =
        GeneralReference.continuationPotential hn p hp d z := by
    have h := (GeneralReference.continuationPotential_characterization hn p hp d
      (fun z => M.total.rieszVague.limitValue .retained z.val)).mp hRetainedRep
    exact fun z => congrFun h z
  have hOldLimitRetained (z : GeneralReference.continuation d.domain d.bottom) :
      M.oldLimitValue z.val = M.total.rieszVague.limitValue .retained z.val :=
    M.oldLimitValue_eq z.property

  rcases GeneralReference.capacitaryPotential_restriction_and_continuation hn p hp d with
    ⟨hPotentialRestriction, u, huCanonical, huZero, huBounds, _, _⟩
  have hPotentialBounds (z : GeneralReference.cylinder d.toReferenceCylinder) :
      0 ≤ GeneralReference.capacitaryPotential hn p hp d z ∧
        GeneralReference.capacitaryPotential hn p hp d z ≤ d.height := by
    let zΩ : GeneralReference.continuation d.domain d.bottom :=
      ⟨z.val, ⟨z.property.1, z.property.2.1⟩⟩
    rw [hPotentialRestriction z]
    rw [← huCanonical zΩ]
    exact huBounds z.val zΩ.property

  let μD : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier
  let νbase : Measure F := Measure.comap (Subtype.val : F → PParabolic.Space n) μD
  let νtarget : Measure F := Measure.comap (Subtype.val : F → PParabolic.Space n)
    (volume.restrict F)
  let i : F → GeneralReference.continuation d.domain d.bottom := fun x =>
    ⟨(x.val,T), ⟨hF x.property, hT.1⟩⟩
  have hi : Continuous i :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hνbaseEq : νbase = νtarget := by
    have hpreD : (Subtype.val : F → PParabolic.Space n) ⁻¹' d.domain.carrier = Set.univ := by
      ext x
      simp [hF x.property]
    have hpreF : (Subtype.val : F → PParabolic.Space n) ⁻¹' F = Set.univ := by
      ext x
      simp
    dsimp [νbase, νtarget, μD]
    simp only [PParabolic.FunctionSpaces.spatialMeasure]
    rw [MeasurableEmbedding.comap_restrict
      (MeasurableEmbedding.subtype_coe hFmeas)]
    rw [MeasurableEmbedding.comap_restrict
      (MeasurableEmbedding.subtype_coe hFmeas)]
    simp [hpreD, hpreF]

  have hνbaseUniv : νbase Set.univ = μD F := by
    dsimp [νbase]
    rw [comap_subtype_coe_apply hFmeas μD Set.univ]
    simp
  have hνbaseFinite : νbase Set.univ < ⊤ := by
    letI cAddedSliceSpatialFinite : IsFiniteMeasure μD :=
      isFiniteMeasure_restrict.mpr d.domain.geometry.2.2.1.measure_lt_top.ne
    rw [hνbaseUniv]
    exact measure_lt_top μD F
  letI cAddedSliceBaseFinite : IsFiniteMeasure νbase := ⟨hνbaseFinite⟩
  letI cAddedSliceTargetFinite : IsFiniteMeasure νtarget := by
    rw [← hνbaseEq]
    exact cAddedSliceBaseFinite

  let targetIntegrand : F → ℝ := fun x =>
    d.height - GeneralReference.capacitaryPotential hn p hp d
      ⟨(x.val,T), hF x.property, hT⟩
  let targetIntegrandExtend : PParabolic.Space n → ℝ := fun x =>
    if hx : x ∈ F then targetIntegrand ⟨x,hx⟩ else 0
  have hTargetIntegrandExtend (x : F) :
      targetIntegrandExtend x.val = targetIntegrand x := by
    simp [targetIntegrandExtend]
  have hTargetIntegralComap :
      (∫ x : F, targetIntegrand x ∂νtarget) =
        ∫ x in F, targetIntegrandExtend x ∂volume.restrict F := by
    calc
      (∫ x : F, targetIntegrand x ∂νtarget) =
          ∫ x : F, targetIntegrandExtend x.val ∂νtarget := by
        apply integral_congr_ae
        filter_upwards with x
        exact (hTargetIntegrandExtend x).symm
      _ = ∫ x in F, targetIntegrandExtend x ∂volume.restrict F :=
        integral_subtype_comap hFmeas targetIntegrandExtend
  have hPotentialOldLimit (x : F) :
      GeneralReference.capacitaryPotential hn p hp d
        ⟨(x.val,T), hF x.property, hT⟩ = M.oldLimitValue (x.val,T) := by
    let zΩ : GeneralReference.continuation d.domain d.bottom :=
      ⟨(x.val,T), ⟨hF x.property,hT.1⟩⟩
    have hcan := hRetainedCanonical zΩ
    have hold := hOldLimitRetained zΩ
    exact (hPotentialRestriction ⟨(x.val,T), hF x.property, hT⟩).trans
      (hcan.symm.trans hold.symm)
  have hTargetIntegrandContinuous : Continuous targetIntegrand := by
    apply (continuous_const.sub hOldLimitContinuous).congr
    intro x
    dsimp [targetIntegrand]
    rw [hPotentialOldLimit x]
  have hTargetIntegrandBounds (x : F) :
      0 ≤ targetIntegrand x ∧ targetIntegrand x ≤ d.height := by
    have hp := hPotentialBounds ⟨(x.val,T), hF x.property, hT⟩
    dsimp [targetIntegrand]
    constructor <;> linarith
  have hTargetIntegrable : Integrable targetIntegrand νtarget := by
    have hconst : Integrable (fun _ : F => d.height) νtarget := integrable_const _
    apply hconst.mono' hTargetIntegrandContinuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hTargetIntegrandBounds x).1]
    exact (hTargetIntegrandBounds x).2

  let sliceMeasure : Measure (GeneralReference.continuation d.domain d.bottom) :=
    PParabolic.Internal.TierC.CapacityAddedTimeSlice.mixedSliceMeasure d.domain d.bottom T d.height hT.1 F hF
      (M.total.rieszVague.limitValue .retained)
  let sliceDensity : F → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (d.height - M.total.rieszVague.limitValue .retained (x.val,T))
  have hsliceMap : sliceMeasure = Measure.map i (νbase.withDensity sliceDensity) := by
    rfl
  have hsliceTotal : sliceMeasure Set.univ = ∫⁻ x : F, sliceDensity x ∂νbase := by
    calc
      sliceMeasure Set.univ = (Measure.map i (νbase.withDensity sliceDensity)) Set.univ :=
        congrArg (fun μ : Measure (GeneralReference.continuation d.domain d.bottom) => μ Set.univ)
          hsliceMap
      _ = (νbase.withDensity sliceDensity) (i ⁻¹' Set.univ) := by
        rw [Measure.map_apply hi.measurable MeasurableSet.univ]
      _ = ∫⁻ x : F, sliceDensity x ∂νbase := by simp [sliceDensity]
  have hsliceDensityMeasurable : AEMeasurable sliceDensity νbase := by
    have hvalue : Continuous (fun x : F =>
        M.total.rieszVague.limitValue .retained (x.val,T)) := by
      apply hOldLimitContinuous.congr
      intro x
      exact hOldLimitRetained ⟨(x.val,T), ⟨hF x.property,hT.1⟩⟩
    exact (ENNReal.continuous_ofReal.comp (continuous_const.sub hvalue)).measurable.aemeasurable
  have hsliceDensityFinite : ∀ᵐ x ∂νbase, sliceDensity x < ⊤ := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have hsliceToReal : (sliceMeasure Set.univ).toReal =
      ∫ x in F, targetIntegrandExtend x ∂volume.restrict F := by
    calc
      (sliceMeasure Set.univ).toReal =
          (∫⁻ x : F, sliceDensity x ∂νbase).toReal := congrArg ENNReal.toReal hsliceTotal
      _ = ∫ x : F, (sliceDensity x).toReal ∂νbase :=
        (integral_toReal hsliceDensityMeasurable hsliceDensityFinite).symm
      _ = ∫ x : F, d.height - M.total.rieszVague.limitValue .retained (x.val,T)
          ∂νbase := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [sliceDensity]
        have hold : M.oldLimitValue (x.val,T) =
            M.total.rieszVague.limitValue .retained (x.val,T) :=
          hOldLimitRetained ⟨(x.val,T), ⟨hF x.property,hT.1⟩⟩
        have hcap : GeneralReference.capacitaryPotential hn p hp d
            ⟨(x.val,T), hF x.property, hT⟩ =
            M.total.rieszVague.limitValue .retained (x.val,T) :=
          (hPotentialOldLimit x).trans hold
        have hnonneg : 0 ≤ d.height -
            M.total.rieszVague.limitValue .retained (x.val,T) := by
          rw [← hcap]
          exact sub_nonneg.mpr
            (hPotentialBounds ⟨(x.val,T), hF x.property, hT⟩).2
        rw [ENNReal.toReal_ofReal hnonneg]
      _ = ∫ x : F, targetIntegrand x ∂νbase := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [targetIntegrand]
        have hold : M.oldLimitValue (x.val,T) =
            M.total.rieszVague.limitValue .retained (x.val,T) :=
          hOldLimitRetained ⟨(x.val,T), ⟨hF x.property,hT.1⟩⟩
        have hcap : GeneralReference.capacitaryPotential hn p hp d
            ⟨(x.val,T), hF x.property, hT⟩ =
            M.total.rieszVague.limitValue .retained (x.val,T) :=
          (hPotentialOldLimit x).trans hold
        rw [← hcap, hPotentialOldLimit x]
      _ = ∫ x : F, targetIntegrand x ∂νtarget := by rw [hνbaseEq]
      _ = ∫ x in F, targetIntegrandExtend x ∂volume.restrict F :=
        hTargetIntegralComap

  have hUnionCapacity : GeneralReference.parabolicCapacity hn p hp e =
      (M.total.rieszVague.limitMeasure .union) Set.univ := by
    rw [← hUnionDatum]
    exact M.total.limitCapacity_eq_mass .union
  have hRetainedCapacity : GeneralReference.parabolicCapacity hn p hp d =
      (M.total.rieszVague.limitMeasure .retained) Set.univ := by
    simpa only [hRetainedDatum] using M.total.limitCapacity_eq_mass .retained
  have hUnionCapacityFinite : GeneralReference.parabolicCapacity hn p hp e < ⊤ := by
    simpa only [hUnionDatum] using M.total.limitCapacity_finite .union
  have hRetainedCapacityFinite : GeneralReference.parabolicCapacity hn p hp d < ⊤ := by
    simpa only [hRetainedDatum] using M.total.limitCapacity_finite .retained
  have hUnionMassFinite : (M.total.rieszVague.limitMeasure .union) Set.univ < ⊤ := by
    rw [← hUnionCapacity]
    exact hUnionCapacityFinite
  have hRetainedMassFinite :
      (M.total.rieszVague.limitMeasure .retained) Set.univ < ⊤ := by
    rw [← hRetainedCapacity]
    exact hRetainedCapacityFinite
  have hMassJump := M.mass_jump
  have hSliceMassFinite : (sliceMeasure Set.univ) < ⊤ := by
    calc
      sliceMeasure Set.univ ≤
          (M.total.rieszVague.limitMeasure .retained) Set.univ + sliceMeasure Set.univ := by
        simpa only [ENNReal.bot_eq_zero, zero_add] using add_le_add_left
          (bot_le : (0 : ℝ≥0∞) ≤ (M.total.rieszVague.limitMeasure .retained) Set.univ)
          (sliceMeasure Set.univ)
      _ = (M.total.rieszVague.limitMeasure .union) Set.univ := by
        symm
        exact hMassJump
      _ < ⊤ := hUnionMassFinite
  have hCapacityDifference :
      (GeneralReference.parabolicCapacity hn p hp e).toReal -
        (GeneralReference.parabolicCapacity hn p hp d).toReal =
        (sliceMeasure Set.univ).toReal := by
    rw [hUnionCapacity, hRetainedCapacity, hMassJump,
      ENNReal.toReal_add (ne_of_lt hRetainedMassFinite) (ne_of_lt hSliceMassFinite)]
    ring
  calc
    (GeneralReference.parabolicCapacity hn p hp e).toReal -
        (GeneralReference.parabolicCapacity hn p hp d).toReal =
        (sliceMeasure Set.univ).toReal := hCapacityDifference
    _ = ∫ x in F, targetIntegrandExtend x ∂volume.restrict F := hsliceToReal
    _ = ∫ x : F, targetIntegrand x ∂νtarget := hTargetIntegralComap.symm
    _ = ∫ x : F, (d.height - GeneralReference.capacitaryPotential hn p hp d
        ⟨(x.val,T), hF x.property, hT⟩)
        ∂Measure.comap (Subtype.val : F → PParabolic.Space n) (volume.restrict F) := by
      rfl

end PParabolic.Internal.TierC
