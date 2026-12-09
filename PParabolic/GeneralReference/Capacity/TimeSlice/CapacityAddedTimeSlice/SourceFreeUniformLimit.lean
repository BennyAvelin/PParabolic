/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterPotentialLimit
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.ContinuationPotential
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterObstacles
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.Proof
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import Mathlib.MeasureTheory.Measure.OpenPos
import PParabolic.GeneralReference.Capacity.DatumExtensionality
import PParabolic.Supersolutions.Comparison.Locality

/-! The source-free uniform limit for the capacity added-time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private def emptyOuterObstacleData {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (V : Set (Space n × ℝ)) (a : ℝ) (ha : 0 ≤ a) :
    OuterObstacleData D b ∅ V a := by
  refine
    { obstacle := fun _ _ => 0
      collars := fun _ => ∅
      support := ∅
      support_compact := isCompact_empty
      support_subset := empty_subset _
      support_continuation := empty_subset _
      properties := ?_
      nested := ?_
      intersection := ?_
      sandwich := ?_
      antitone := ?_
      eventually_subset_open := ?_
      pointwise_limit := ?_ }
  · intro m
    refine ⟨continuous_const, HasCompactSupport.zero, ?_, ?_, isCompact_empty, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro z
      exact ⟨le_rfl, ha⟩
  · intro m
    simp
  · apply Set.ext
    intro z
    simp
  · intro m z
    simp
  · intro z i j hij
    rfl
  · intro O hO hKO
    exact Filter.Eventually.of_forall (fun _ => empty_subset O)
  · intro z
    have hzero : a * (∅ : Set (Space n × ℝ)).indicator (fun _ => (1 : ℝ)) z = 0 := by
      simp [Set.indicator]
    rw [hzero]
    exact tendsto_const_nhds

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): from the
compact set strictly before T, construct one  outer-obstacle family and
prove that its canonical potentials converge locally uniformly to the
canonical compact potential on the fixed source-free neighborhood. -/
theorem source_free_uniform {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (T : ℝ)
    (hT : T ∈ Ioo d.bottom d.top)
    (hKbefore : ∀ z ∈ d.compactSet, z.2 < T)
    (F : Set (Space n)) (hF : IsCompact F)
    (hFD : F ⊆ d.domain.carrier) :
    ∃ (A : OuterObstacleData d.domain d.bottom d.compactSet
        (GeneralReference.cylinder d.toReferenceCylinder) d.height)
      (outerDatum : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
      (q : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ),
      A.support ⊆ {z | z.2 < T} ∧
      (∀ m, (outerDatum m).function = A.obstacle m) ∧
      (∀ m (z : GeneralReference.continuation d.domain d.bottom),
        q m z.val =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom (outerDatum m) z) ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        w z.val = GeneralReference.continuationPotential hn p hp d z) ∧
      IsOpen (GeneralReference.continuation d.domain d.bottom \ A.support) ∧
      (F ×ˢ ({T} : Set ℝ)) ⊆
        GeneralReference.continuation d.domain d.bottom \ A.support ∧
      IsCompact (F ×ˢ ({T} : Set ℝ)) ∧
      ∀ E : Set (Space n × ℝ), IsCompact E →
        E ⊆ GeneralReference.continuation d.domain d.bottom \ A.support →
        TendstoUniformlyOn q w atTop E := by
  classical
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let V : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  have hΩopen : IsOpen Ω := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hVopen : IsOpen V := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hVΩ : V ⊆ Ω := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hz.1, hz.2.1⟩

  obtain ⟨ψ, K_m, N, hNcompact, hNΩ, hNcont, hNbefore, hObstacleProps,
      hObstacleNested, hObstacleIntersection, hObstacleSandwich, hObstacleAntitone,
      hObstacleNear, hObstacleLimit⟩ :=
    outer_obstacles_before d.domain d.bottom T d.compactSet Ω
      d.isCompact (d.subset.trans hVΩ) hΩopen subset_rfl hKbefore
      d.height d.height_pos
  have hNcylinder : N ⊆ V := by
    intro z hz
    have hzΩ := hNΩ hz
    have hzT := hNbefore hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top
    exact ⟨hzΩ.1, ⟨hzΩ.2, lt_trans hzT hT.2⟩⟩
  let A : OuterObstacleData d.domain d.bottom d.compactSet V d.height :=
    { obstacle := ψ
      collars := K_m
      support := N
      support_compact := hNcompact
      support_subset := hNcylinder
      support_continuation := hNcont
      properties := hObstacleProps
      nested := hObstacleNested
      intersection := hObstacleIntersection
      sandwich := hObstacleSandwich
      antitone := hObstacleAntitone
      eventually_subset_open := hObstacleNear
      pointwise_limit := hObstacleLimit }
  have hAstrict : A.support ⊆ {z | z.2 < T} := hNbefore

  let U : Set (Space n × ℝ) := Ω \ A.support
  have hUΩ : U ⊆ Ω := sdiff_subset
  have hUopen : IsOpen U := hΩopen.sdiff A.support_compact.isClosed
  have hSliceU : F ×ˢ ({T} : Set ℝ) ⊆ U := by
    rintro ⟨x, t⟩ ⟨hxF, ht⟩
    have htT : t = T := by simpa using ht
    subst t
    refine ⟨?_, ?_⟩
    · change x ∈ d.domain.carrier ∧ d.bottom < T
      exact ⟨hFD hxF, hT.1⟩
    · intro hzA
      exact (lt_irrefl T) (hAstrict hzA)

  let B := emptyOuterObstacleData d.domain d.bottom V d.height
    d.height_pos.le
  have hC8 := outer_potential_limit hn p hp d (∅ : Set (Space n × ℝ)) V
    isCompact_empty hVopen subset_rfl d.subset (empty_subset V) A B
  obtain ⟨ξ, L_m, Npair, hNpair, hNpairCompact, hNpairV, hNpairΩ, hξ,
      hξprops, hξanti, hξlimit, hL, hLcompact, hLnested, hLintersection,
      hLnear, hLsandwich, hPotentialData⟩ := hC8
  obtain ⟨outerDatum, collarDatum, limitDatum, outerValue, outerGradient,
      collarValue, collarGradient, limitValue, limitGradient, hPotentialData⟩ :=
    hPotentialData
  rcases hPotentialData with
    ⟨hOuterDatumFunction, hOuterWeak, hOuterRep, hOuterCharacterization,
      hCollarDatum, hCollarWeak, hCollarRep, hCollarCharacterization,
      hLimitDatum, hLimitWeak, hLimitRep, hLimitCharacterization,
      hOuterAntitone, hCollarAntitone, hOuterRegularization,
      hCollarRegularization, hOuterAE, hCollarAE⟩

  have hOuterDatumFunction (m : ℕ) :
      (outerDatum .retained m).function = A.obstacle m := by
    simpa [outerPotentialFunction] using hOuterDatumFunction .retained m
  have hOuterCanonical (m : ℕ)
      (z : GeneralReference.continuation d.domain d.bottom) :
      outerValue .retained m z.val =
        GeneralReference.obstaclePotential hn p hp d.domain d.bottom
          (outerDatum .retained m) z :=
    congrFun (hOuterCharacterization .retained m) z

  have hDatumBound (m : ℕ) (z : Space n × ℝ) :
      (outerDatum .retained m).function z ≤ d.height := by
    rw [hOuterDatumFunction m]
    exact ((hObstacleProps m).2.2.2.2.2.2 z).2

  let q : ℕ → Space n × ℝ → ℝ := fun m =>
    Classical.choose
      (PParabolic.Internal.TierC.balayage_properties hn p hp d.domain d.bottom
        (outerDatum .retained m))
  have hqProperties (m : ℕ) := Classical.choose_spec
    (PParabolic.Internal.TierC.balayage_properties hn p hp d.domain d.bottom
      (outerDatum .retained m))
  have hqRecipe (m : ℕ) :
      (fun z : GeneralReference.continuation d.domain d.bottom => q m z.val) =
        GeneralReference.obstaclePotential hn p hp d.domain d.bottom
          (outerDatum .retained m) :=
    (GeneralReference.obstaclePotential_characterization hn p hp d.domain d.bottom
      (outerDatum .retained m) (fun z => q m z.val)).mp (hqProperties m).1
  have hqOuter (m : ℕ) (z : GeneralReference.continuation d.domain d.bottom) :
      q m z.val = outerValue .retained m z.val := by
    calc
      q m z.val = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
          (outerDatum .retained m) z := congrFun (hqRecipe m) z
      _ = outerValue .retained m z.val := (hOuterCanonical m z).symm

  have hSourceFree (m : ℕ) :
      U ⊆ Ω \ tsupport (outerDatum .retained m).function := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro hzs
    have hzsA : z ∈ A.support := by
      rw [hOuterDatumFunction m] at hzs
      exact (hObstacleProps m).2.2.1 hzs
    exact hz.2 hzsA
  have hSourceOpen (m : ℕ) :
      IsOpen (Ω \ tsupport (outerDatum .retained m).function) :=
    hΩopen.sdiff (isClosed_tsupport _)
  have hqOffU (m : ℕ) : IsPParabolic p U (q m) := by
    exact PParabolic.IsPParabolic.restrict_open
      (Ω \ tsupport (outerDatum .retained m).function) U
      (hSourceOpen m) hUopen (hSourceFree m) (q m) (hqProperties m).2.2.2.2.2.2.2
  have hqContinuousOn (m : ℕ) : ContinuousOn (q m) U := by
    have hψcontinuous (m : ℕ) : Continuous (outerDatum .retained m).function := by
      rw [hOuterDatumFunction m]
      exact (hObstacleProps m).1
    obtain ⟨u, huBal, huContinuous⟩ :=
      PParabolic.Internal.TierC.balayage_continuousOn hn p hp d.domain d.bottom
        (outerDatum .retained m) (hψcontinuous m)
    have huRecipe :
        (fun z : GeneralReference.continuation d.domain d.bottom => u z.val) =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (outerDatum .retained m) :=
      (GeneralReference.obstaclePotential_characterization hn p hp d.domain d.bottom
        (outerDatum .retained m) (fun z => u z.val)).mp huBal
    have huq (z : GeneralReference.continuation d.domain d.bottom) :
        u z.val = q m z.val := by
      calc
        u z.val = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (outerDatum .retained m) z := congrFun huRecipe z
        _ = q m z.val := (congrFun (hqRecipe m) z).symm
    exact (huContinuous.mono (fun z hz => hz.1)).congr
      (fun z hz => (huq ⟨z, hUΩ hz⟩).symm)

  have hOuterBounds (m : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      |q m z| ≤ d.height := by
    have hzΩ : z ∈ Ω := hz.1
    obtain ⟨_hBal, _hSuper, _hWeak, hNonneg, hBound, _hZero,
      _hStrip, _hOff⟩ := hqProperties m
    have hqUpper := hBound d.height (hDatumBound m) z hzΩ
    have hqLower := hNonneg z hzΩ
    exact abs_le.mpr ⟨(neg_nonpos.mpr d.height_pos.le).trans hqLower, hqUpper⟩

  have hKsubA : d.compactSet ⊆ A.support := by
    intro z hz
    have hzCollar : z ∈ A.collars 0 :=
      interior_subset ((hObstacleProps 0).2.2.2.2.2.1 hz)
    change z ∈ K_m 0 at hzCollar
    rw [(hObstacleProps 0).2.2.2.1] at hzCollar
    exact (hObstacleProps 0).2.2.1 hzCollar
  have hUcompK : U ⊆ Ω \ d.compactSet := by
    intro z hz
    exact ⟨hz.1, fun hzk => hz.2 (hKsubA hzk)⟩
  have hKopen : IsOpen (Ω \ d.compactSet) := hΩopen.sdiff d.isCompact.isClosed
  obtain ⟨w, hwBal, hwZero, hwBounds, hwP, hwTop⟩ :=
    (PParabolic.Internal.TierC.capacitaryPotential_restriction_and_continuation
      hn p hp d).2
  have hwParU := PParabolic.IsPParabolic.restrict_open
    (Ω \ d.compactSet) U hKopen hUopen hUcompK w hwP

  have hLimitDatumEq : limitDatum .retained = d := by
    have hFields := hLimitDatum .retained
    rcases hFields with ⟨hD, hb, ht, ha, hK⟩
    have hK' : (limitDatum .retained).compactSet = d.compactSet := by
      simpa [outerPotentialSet] using hK
    exact PParabolic.GeneralReference.CapacityDatum.ext_of_data hD hb ht ha hK'
  have hLimitRecipe :
      (fun z : GeneralReference.continuation d.domain d.bottom =>
        limitValue .retained z.val) =
        GeneralReference.continuationPotential hn p hp d := by
    have hRecipe := hLimitCharacterization .retained
    cases hLimitDatumEq
    exact hRecipe
  have hwLimit (z : GeneralReference.continuation d.domain d.bottom) :
      w z.val = limitValue .retained z.val := by
    calc
      w z.val = GeneralReference.continuationPotential hn p hp d z := hwBal z
      _ = limitValue .retained z.val := (congrFun hLimitRecipe z).symm

  have hWeakQ (m : ℕ) : IsWeakSolution p U (q m) := (hqOffU m).2
  have hBoundsForRegularity :
      ∀ E : Set (Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ∀ᵐ z ∂volume.restrict E, |q m z| ≤ M := by
    intro E hE hEU
    refine ⟨d.height, d.height_pos.le, ?_⟩
    intro m
    filter_upwards [ae_restrict_mem hE.measurableSet] with z hz
    exact hOuterBounds m z (hEU hz)

  have hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    (isWienerExponent_iff n p).mp hp
  obtain ⟨v, f, σ, hv, hσ, hf, hUniform⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity
      hn p hpRange).2.2.1 U hUopen q hWeakQ hBoundsForRegularity
  have hvQ (m : ℕ) : EqOn (v m) (q m) U :=
    Measure.eqOn_open_of_ae_eq (hv m).1 hUopen (hv m).2.1 (hqContinuousOn m)
  have hUniformQ (E : Set (Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
      TendstoUniformlyOn (fun j => q (σ j)) f atTop E :=
    (hUniform E hE hEU).congr
      (Filter.Eventually.of_forall fun j z hz => hvQ (σ j) (hEU hz))

  have hOuterLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun m => q m z) atTop (𝓝 (limitValue .retained z)) := by
    filter_upwards [hOuterAE .retained,
      ae_restrict_mem hΩopen.measurableSet] with z hz hzΩ
    have hreal := EReal.tendsto_coe.mp hz
    exact hreal.congr' (Filter.Eventually.of_forall fun m =>
      (hqOuter m ⟨z, hzΩ⟩).symm)
  have hOuterLimitU : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun m => q m z) atTop (𝓝 (limitValue .retained z)) :=
    ae_mono (Measure.restrict_mono hUΩ le_rfl) hOuterLimitAE
  have hfLimitAE : f =ᵐ[volume.restrict U] w := by
    filter_upwards [hOuterLimitU,
      ae_restrict_mem hUopen.measurableSet] with z hz hzU
    let zΩ : GeneralReference.continuation d.domain d.bottom := ⟨z, hUΩ hzU⟩
    have htoF : Tendsto (fun j => q (σ j) z) atTop (𝓝 (f z)) :=
      (hUniformQ {z} isCompact_singleton (by simpa using hzU)).tendsto_at (by simp)
    have htoW : Tendsto (fun j => q (σ j) z) atTop (𝓝 (w z)) := by
      have htoLimit := hz.comp hσ.tendsto_atTop
      rw [← hwLimit zΩ] at htoLimit
      exact htoLimit
    exact tendsto_nhds_unique htoF htoW
  have hfLimit : EqOn f w U :=
    Measure.eqOn_open_of_ae_eq hfLimitAE hUopen hf.1 hwParU.1

  refine ⟨A, outerDatum .retained, q, w, hAstrict, hOuterDatumFunction,
    ?_, ?_, hUopen, hSliceU, hF.prod isCompact_singleton, ?_⟩
  · intro m z
    exact congrFun (hqRecipe m) z
  · intro z
    exact hwBal z
  · intro E hE hEU
    have hSub : TendstoUniformlyOn (fun j => q (σ j)) w atTop E :=
      (hUniformQ E hE hEU).congr_right (fun z hz => hfLimit (hEU hz))
    have hAnti (z : Space n × ℝ) (hz : z ∈ E) : Antitone (fun m => q m z) := by
      intro i j hij
      let zΩ : GeneralReference.continuation d.domain d.bottom := ⟨z, hUΩ (hEU hz)⟩
      change q j zΩ.val ≤ q i zΩ.val
      rw [hqOuter j zΩ, hqOuter i zΩ]
      exact hOuterAntitone .retained z (hUΩ (hEU hz)) hij
    have hLower (m : ℕ) (z : Space n × ℝ) (hz : z ∈ E) : w z ≤ q m z :=
      le_of_tendsto (hSub.tendsto_at hz) <|
        ((tendsto_atTop.1 hσ.tendsto_atTop) m).mono fun j hj => hAnti z hz hj
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hSub ε hε).exists
    filter_upwards [eventually_ge_atTop (σ j)] with m hm z hz
    calc
      dist (w z) (q m z) = q m z - w z := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hLower m z hz))]
      _ ≤ q (σ j) z - w z := sub_le_sub_right (hAnti z hz hm) _
      _ = dist (w z) (q (σ j) z) := by
        rw [Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (hLower (σ j) z hz))]
      _ < ε := hj z hz

end PParabolic.Internal.TierC.CapacityAddedTimeSlice

end

