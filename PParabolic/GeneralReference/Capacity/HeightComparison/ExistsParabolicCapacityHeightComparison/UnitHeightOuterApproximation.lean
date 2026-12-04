/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.HasZeroReferenceValues

import PParabolic.Obstacle.Reduction.OuterCompactApproximation
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties

/-! Proof-specific unit-height outer approximation for the capacity comparison argument. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem compact_indicator_profile {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n) :
    ∃ profile : (Space n × ℝ → ℝ) × (Space n × ℝ → ℝ),
      (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
        (GeneralReference.capacitaryPotential hn p hp d z : EReal) =
          GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
            ⟨z.val, z.property.1, z.property.2.1⟩) ∧
      (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
        GeneralReference.capacitaryPotential hn p hp d z =
          GeneralReference.continuationPotential hn p hp d
            ⟨z.val, z.property.1, z.property.2.1⟩) ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        (profile.1 z.val : EReal) =
          GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d) z) ∧
      GeneralReference.HasZeroReferenceValues p d.domain d.bottom profile.1 ∧
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        0 ≤ profile.1 z ∧ profile.1 z ≤ d.height) ∧
      IsPParabolic p (GeneralReference.continuation d.domain d.bottom \ d.compactSet) profile.1 ∧
      IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) profile.1 ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        (profile.2 z.val : EReal) =
          GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d) z) ∧
      IsSuperparabolic p (GeneralReference.continuation d.domain d.bottom)
        (fun z => (profile.2 z : EReal)) ∧
      IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) profile.2 ∧
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom, 0 ≤ profile.2 z) ∧
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom, profile.2 z ≤ d.height) ∧
      GeneralReference.HasZeroReferenceValues p d.domain d.bottom profile.2 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ spaceTimeCylinder d.domain.carrier d.bottom (d.bottom + ε),
        profile.2 z = 0) ∧
      IsPParabolic p
        (GeneralReference.continuation d.domain d.bottom \ tsupport (GeneralReference.compactObstacle d).function)
        profile.2 ∧
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom, profile.2 z = profile.1 z) := by
  classical
  let profileData :=
    _root_.PParabolic.Internal.TierC.capacitaryPotential_restriction_and_continuation hn p hp d
  let v := Classical.choose profileData.2
  have hv := Classical.choose_spec profileData.2
  let balayageData :=
    _root_.PParabolic.Internal.TierC.balayage_properties hn p hp d.domain d.bottom
      (GeneralReference.compactObstacle d)
  let w := Classical.choose balayageData
  obtain ⟨hwBal, hwSuper, hwWeak, hwNonneg, hwBound, hwZero, hwStrip, hwOff⟩ :=
    Classical.choose_spec balayageData
  have hobstacleBound : ∀ z, (GeneralReference.compactObstacle d).function z ≤ d.height := by
    intro z
    by_cases hz : z ∈ d.compactSet
    · simp [GeneralReference.compactObstacle, hz]
    · simp [GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hWbound :
      ∀ z ∈ GeneralReference.continuation d.domain d.bottom, w z ≤ d.height :=
    hwBound d.height hobstacleBound
  have hpotentialBalayage :
      ∀ z : GeneralReference.continuation d.domain d.bottom,
        (GeneralReference.continuationPotential hn p hp d z : EReal) =
          GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d) z := by
    intro z
    exact (GeneralReference.continuationPotential_characterization hn p hp d
      (GeneralReference.continuationPotential hn p hp d)).2 rfl z
  have hvBal (z : GeneralReference.continuation d.domain d.bottom) :
      (v z.val : EReal) =
        GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d) z := by
    exact congrArg (fun a : ℝ => (a : EReal)) (hv.1 z) |>.trans (hpotentialBalayage z)
  have hwEq (z : GeneralReference.continuation d.domain d.bottom) : w z.val = v z.val := by
    apply EReal.coe_injective
    rw [hwBal z, hvBal z]
  have hfiniteBal :
      ∀ z : GeneralReference.cylinder d.toReferenceCylinder,
        (GeneralReference.capacitaryPotential hn p hp d z : EReal) =
          GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
            ⟨z.val, z.property.1, z.property.2.1⟩ :=
    (GeneralReference.capacitaryPotential_characterization hn p hp d
      (GeneralReference.capacitaryPotential hn p hp d)).2 rfl
  refine ⟨(v, w), hfiniteBal, profileData.1, hvBal, hv.2.1, hv.2.2.1, hv.2.2.2.1,
    hv.2.2.2.2, hwBal, hwSuper, hwWeak, hwNonneg, hWbound,
    hwZero, hwStrip, hwOff, ?_⟩
  intro z hz
  exact hwEq ⟨z, hz⟩

/-- (manuscript, `lem:height-capacity`) (manuscript, `lem:penalty`): use one nested finite-box outer cover, one common
cutoff, and the same fixed-height compact-indicator potentials, global zero-data
profiles, and supported finite source measures at heights one and `ell`. -/
theorem unit_outer_approximation {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (d : GeneralReference.CapacityDatum n)
    (ell : ℝ) (hell : 0 < ell) (_hellone : ell ≤ 1) :
    ∃ (L : Set (Space n × ℝ)) (_hL : IsCompact L)
      (_hLQ : L ⊆ GeneralReference.cylinder d.toReferenceCylinder)
      (N : ℕ → ℕ) (x0 : ∀ j, Fin (N j) → Space n)
      (ρ s T : ∀ j, Fin (N j) → ℝ)
      (Kj : ℕ → Set (Space n × ℝ))
      (_hρ : ∀ j i, 0 < ρ j i) (_hst : ∀ j i, s j i < T j i)
      (_hboxes : ∀ j, Kj j = ⋃ i : Fin (N j),
        (Set.pi Set.univ (fun k : Fin n => Icc (x0 j i k) (x0 j i k + ρ j i)) ×ˢ
          Icc (s j i) (T j i)))
      (hKj : ∀ j, IsCompact (Kj j))
      (_hKinterior : ∀ j, d.compactSet ⊆ interior (Kj j))
      (hKjQ : ∀ j, Kj j ⊆ GeneralReference.cylinder d.toReferenceCylinder)
      (_hanti : Antitone Kj) (_hInter : (⋂ j, Kj j) = d.compactSet)
      (_hKjL : ∀ j, Kj j ⊆ L)
      (_hKinteriorL : d.compactSet ⊆ interior L)
      (φ : Space n × ℝ → ℝ) (_hφsmooth : ContDiff ℝ ∞ φ)
      (_hφcompact : HasCompactSupport φ)
      (_hφQ : tsupport φ ⊆ GeneralReference.cylinder d.toReferenceCylinder)
      (_hφL : ∀ z ∈ L, φ z = 1),
      let dOne : ℕ → GeneralReference.CapacityDatum n := fun j =>
        { toReferenceCylinder := d.toReferenceCylinder
          height := 1
          compactSet := Kj j
          height_pos := by norm_num
          isCompact := hKj j
          subset := by simpa [GeneralReference.cylinder] using hKjQ j }
      let dEll : ℕ → GeneralReference.CapacityDatum n := fun j =>
        { toReferenceCylinder := d.toReferenceCylinder
          height := ell
          compactSet := Kj j
          height_pos := hell
          isCompact := hKj j
          subset := by simpa [GeneralReference.cylinder] using hKjQ j }
      let μOne : ℕ → Measure (GeneralReference.continuation d.domain d.bottom) :=
        fun j => GeneralReference.continuationMeasure hn p (Or.inr hp) (dOne j)
      let μEll : ℕ → Measure (GeneralReference.continuation d.domain d.bottom) :=
        fun j => GeneralReference.continuationMeasure hn p (Or.inr hp) (dEll j)
      let νOne : ℕ → Measure (GeneralReference.cylinder d.toReferenceCylinder) :=
        fun j => GeneralReference.capacitaryMeasure hn p (Or.inr hp) (dOne j)
      let νEll : ℕ → Measure (GeneralReference.cylinder d.toReferenceCylinder) :=
        fun j => GeneralReference.capacitaryMeasure hn p (Or.inr hp) (dEll j)
      ∃ (vOne vEll wOne wEll : ℕ → Space n × ℝ → ℝ),
        (∀ j,
          (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
            (GeneralReference.capacitaryPotential hn p (Or.inr hp) (dOne j) z : EReal) =
              GeneralReference.balayage p d.domain d.bottom
                (GeneralReference.compactObstacle (dOne j))
                ⟨z.val, z.property.1, z.property.2.1⟩) ∧
          (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
            GeneralReference.capacitaryPotential hn p (Or.inr hp) (dOne j) z =
              GeneralReference.continuationPotential hn p (Or.inr hp) (dOne j)
                ⟨z.val, z.property.1, z.property.2.1⟩) ∧
          (∀ z : GeneralReference.continuation d.domain d.bottom,
            (vOne j z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle (dOne j)) z) ∧
          GeneralReference.HasZeroReferenceValues p d.domain d.bottom (vOne j) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
            0 ≤ vOne j z ∧ vOne j z ≤ 1) ∧
          IsPParabolic p (GeneralReference.continuation d.domain d.bottom \ Kj j) (vOne j) ∧
          IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) (vOne j) ∧
          (∀ z : GeneralReference.continuation d.domain d.bottom,
            (wOne j z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle (dOne j)) z) ∧
          IsSuperparabolic p (GeneralReference.continuation d.domain d.bottom)
            (fun z => (wOne j z : EReal)) ∧
          IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) (wOne j) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom, 0 ≤ wOne j z) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom, wOne j z ≤ 1) ∧
          GeneralReference.HasZeroReferenceValues p d.domain d.bottom (wOne j) ∧
          (∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ spaceTimeCylinder d.domain.carrier d.bottom (d.bottom + ε),
            wOne j z = 0) ∧
          IsPParabolic p (GeneralReference.continuation d.domain d.bottom \
            tsupport (GeneralReference.compactObstacle (dOne j)).function) (wOne j) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom, wOne j z = vOne j z)) ∧
        (∀ j,
          (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
            (GeneralReference.capacitaryPotential hn p (Or.inr hp) (dEll j) z : EReal) =
              GeneralReference.balayage p d.domain d.bottom
                (GeneralReference.compactObstacle (dEll j))
                ⟨z.val, z.property.1, z.property.2.1⟩) ∧
          (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
            GeneralReference.capacitaryPotential hn p (Or.inr hp) (dEll j) z =
              GeneralReference.continuationPotential hn p (Or.inr hp) (dEll j)
                ⟨z.val, z.property.1, z.property.2.1⟩) ∧
          (∀ z : GeneralReference.continuation d.domain d.bottom,
            (vEll j z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle (dEll j)) z) ∧
          GeneralReference.HasZeroReferenceValues p d.domain d.bottom (vEll j) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
            0 ≤ vEll j z ∧ vEll j z ≤ ell) ∧
          IsPParabolic p (GeneralReference.continuation d.domain d.bottom \ Kj j) (vEll j) ∧
          IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) (vEll j) ∧
          (∀ z : GeneralReference.continuation d.domain d.bottom,
            (wEll j z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle (dEll j)) z) ∧
          IsSuperparabolic p (GeneralReference.continuation d.domain d.bottom)
            (fun z => (wEll j z : EReal)) ∧
          IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) (wEll j) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom, 0 ≤ wEll j z) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom, wEll j z ≤ ell) ∧
          GeneralReference.HasZeroReferenceValues p d.domain d.bottom (wEll j) ∧
          (∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ spaceTimeCylinder d.domain.carrier d.bottom (d.bottom + ε),
            wEll j z = 0) ∧
          IsPParabolic p (GeneralReference.continuation d.domain d.bottom \
            tsupport (GeneralReference.compactObstacle (dEll j)).function) (wEll j) ∧
          (∀ z ∈ GeneralReference.continuation d.domain d.bottom, wEll j z = vEll j z)) ∧
        (∀ j,
          GeneralReference.IsPotentialRieszMeasure p (GeneralReference.continuation d.domain d.bottom)
            (fun z => (vOne j z.val : EReal)) (μOne j) ∧
          GeneralReference.IsPotentialRieszMeasure p (GeneralReference.continuation d.domain d.bottom)
            (fun z => (vEll j z.val : EReal)) (μEll j) ∧
          (μOne j).support ⊆ Subtype.val ⁻¹' Kj j ∧
          (μEll j).support ⊆ Subtype.val ⁻¹' Kj j ∧
          (μOne j) Set.univ = GeneralReference.parabolicCapacity hn p (Or.inr hp) (dOne j) ∧
          (μEll j) Set.univ = GeneralReference.parabolicCapacity hn p (Or.inr hp) (dEll j) ∧
          GeneralReference.parabolicCapacity hn p (Or.inr hp) (dOne j) < ⊤ ∧
          GeneralReference.parabolicCapacity hn p (Or.inr hp) (dEll j) < ⊤ ∧
          GeneralReference.IsPotentialRieszMeasure p (GeneralReference.cylinder d.toReferenceCylinder)
            (fun z => GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle (dOne j))
              ⟨z.val, z.property.1, z.property.2.1⟩) (νOne j) ∧
          GeneralReference.IsPotentialRieszMeasure p (GeneralReference.cylinder d.toReferenceCylinder)
            (fun z => GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle (dEll j))
              ⟨z.val, z.property.1, z.property.2.1⟩) (νEll j) ∧
          Measure.map (Subtype.val : GeneralReference.cylinder d.toReferenceCylinder → Space n × ℝ)
              (νOne j) =
            (Measure.map (Subtype.val : GeneralReference.continuation d.domain d.bottom → Space n × ℝ)
              (μOne j)).restrict (GeneralReference.cylinder d.toReferenceCylinder) ∧
          Measure.map (Subtype.val : GeneralReference.cylinder d.toReferenceCylinder → Space n × ℝ)
              (νEll j) =
            (Measure.map (Subtype.val : GeneralReference.continuation d.domain d.bottom → Space n × ℝ)
              (μEll j)).restrict (GeneralReference.cylinder d.toReferenceCylinder))
  := by
  classical
  have hKQ : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom d.top := by
    intro z hz
    simpa [GeneralReference.cylinder] using d.subset hz
  obtain ⟨L, hL, hLQ, N, x0, ρ, s, T, Kj, φ,
      hρ, hst, hboxes, hKj, hKinterior, hKjQ, hanti, hInter, hKjL,
      hφsmooth, hφcompact, hφQ, hφL⟩ :=
    _root_.PParabolic.GeneralReference.exists_nested_box_cover_with_smooth_plateau
      d.domain.carrier d.bottom d.top d.domain.geometry.1 d.bottom_lt_top
      d.compactSet d.isCompact hKQ
  have hKinteriorL : d.compactSet ⊆ interior L := by
    intro z hz
    exact (interior_mono (hKjL 0)) (hKinterior 0 hz)
  have hLQ' : L ⊆ GeneralReference.cylinder d.toReferenceCylinder := by
    simpa [GeneralReference.cylinder] using hLQ
  have hKjQ' : ∀ j, Kj j ⊆ GeneralReference.cylinder d.toReferenceCylinder := by
    intro j
    simpa [GeneralReference.cylinder] using hKjQ j
  let dOne : ℕ → GeneralReference.CapacityDatum n := fun j =>
    { toReferenceCylinder := d.toReferenceCylinder
      height := 1
      compactSet := Kj j
      height_pos := by norm_num
      isCompact := hKj j
      subset := hKjQ' j }
  let dEll : ℕ → GeneralReference.CapacityDatum n := fun j =>
    { toReferenceCylinder := d.toReferenceCylinder
      height := ell
      compactSet := Kj j
      height_pos := hell
      isCompact := hKj j
      subset := hKjQ' j }
  let hpW : IsWienerExponent n p := Or.inr hp
  let POne : ℕ → (Space n × ℝ → ℝ) × (Space n × ℝ → ℝ) := fun j =>
    Classical.choose (compact_indicator_profile hn p hpW (dOne j))
  let PEll : ℕ → (Space n × ℝ → ℝ) × (Space n × ℝ → ℝ) := fun j =>
    Classical.choose (compact_indicator_profile hn p hpW (dEll j))
  let μOne : ℕ → Measure (GeneralReference.continuation d.domain d.bottom) :=
    fun j => GeneralReference.continuationMeasure hn p hpW (dOne j)
  let μEll : ℕ → Measure (GeneralReference.continuation d.domain d.bottom) :=
    fun j => GeneralReference.continuationMeasure hn p hpW (dEll j)
  let νOne : ℕ → Measure (GeneralReference.cylinder d.toReferenceCylinder) :=
    fun j => GeneralReference.capacitaryMeasure hn p hpW (dOne j)
  let νEll : ℕ → Measure (GeneralReference.cylinder d.toReferenceCylinder) :=
    fun j => GeneralReference.capacitaryMeasure hn p hpW (dEll j)
  refine ⟨L, hL, hLQ', N, x0, ρ, s, T, Kj, hρ, hst, hboxes, hKj, hKinterior,
    hKjQ', hanti, hInter, hKjL, hKinteriorL, φ, hφsmooth, hφcompact, hφQ, hφL,
    ?_⟩
  refine ⟨fun j => (POne j).1, fun j => (PEll j).1,
    fun j => (POne j).2, fun j => (PEll j).2, ?_, ?_, ?_⟩
  · intro j
    simpa only [POne] using
      (Classical.choose_spec (compact_indicator_profile hn p hpW (dOne j)))
  · intro j
    simpa only [PEll] using
      (Classical.choose_spec (compact_indicator_profile hn p hpW (dEll j)))
  · intro j
    have hOne := Classical.choose_spec
      (compact_indicator_profile hn p hpW (dOne j))
    have hEll := Classical.choose_spec
      (compact_indicator_profile hn p hpW (dEll j))
    have hMOne :=
      _root_.PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p hpW (dOne j)
    have hMEll :=
      _root_.PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p hpW (dEll j)
    have hRieszOne :=
      (GeneralReference.continuationMeasure_characterization hn p hpW (dOne j)
        (μOne j)).2 rfl
    have hRieszEll :=
      (GeneralReference.continuationMeasure_characterization hn p hpW (dEll j)
        (μEll j)).2 rfl
    have hRieszProfileOne : GeneralReference.IsPotentialRieszMeasure p
        (GeneralReference.continuation d.domain d.bottom)
        (fun z => ((POne j).1 z.val : EReal)) (μOne j) := by
      have hEq : (fun z : GeneralReference.continuation d.domain d.bottom =>
          ((POne j).1 z.val : EReal)) =
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle (dOne j)) := by
        funext z
        exact hOne.2.2.1 z
      rw [hEq]
      exact hRieszOne
    have hRieszProfileEll : GeneralReference.IsPotentialRieszMeasure p
        (GeneralReference.continuation d.domain d.bottom)
        (fun z => ((PEll j).1 z.val : EReal)) (μEll j) := by
      have hEq : (fun z : GeneralReference.continuation d.domain d.bottom =>
          ((PEll j).1 z.val : EReal)) =
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle (dEll j)) := by
        funext z
        exact hEll.2.2.1 z
      rw [hEq]
      exact hRieszEll
    refine ⟨hRieszProfileOne, hRieszProfileEll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hMOne.2.1
    · exact hMEll.2.1
    · simpa [μOne, GeneralReference.parabolicCapacity] using hMOne.2.2.1
    · simpa [μEll, GeneralReference.parabolicCapacity] using hMEll.2.2.1
    · exact hMOne.2.2.2.2
    · exact hMEll.2.2.2.2
    · exact (GeneralReference.capacitaryMeasure_characterization hn p hpW (dOne j)
        (νOne j)).2 rfl
    · exact (GeneralReference.capacitaryMeasure_characterization hn p hpW (dEll j)
        (νEll j)).2 rfl
    · exact hMOne.1
    · exact hMEll.1

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

