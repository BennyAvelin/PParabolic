/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialLeOfIsSuperparabolic
public import PParabolic.GeneralReference.Capacity.ExistsCapacityRoughProductLowerBound
public import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe
public import PParabolic.GeneralReference.Capacity.ExistsVariationalCapacityComparison
public import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityTopIndependent
public import PParabolic.GeneralReference.Capacity.SourceRestriction
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
public import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialMonoReference
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.EllipticCapacity
public import PParabolic.GeneralReference.Geometry.IsReferenceDomainEuclideanBall
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.MaxObstacle
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.VariationalCapacity
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative

/-! Comparator solution declarations for ReferenceCapacity. -/

@[expose] public section

namespace PParabolic.Comparator.ReferenceCapacity
end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_001

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.capacitaryPotential_restriction_and_continuation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    (∀ z : cylinder d.toReferenceCylinder,
      capacitaryPotential hn p hp d z = continuationPotential hn p hp d
        ⟨z.val, z.property.1, z.property.2.1⟩) ∧
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation d.domain d.bottom, u z.val = continuationPotential hn p hp d z) ∧
      HasZeroReferenceValues p d.domain d.bottom u ∧
      (∀ z ∈ continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height) ∧
      IsPParabolic p (continuation d.domain d.bottom \ d.compactSet) u ∧
      IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) u := by
  first | exact PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation | (apply PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation; all_goals assumption)

end solution_001

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_002

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.capacitaryMeasure_continuation {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    Measure.map (Subtype.val : cylinder d.toReferenceCylinder → Space n × ℝ)
      (capacitaryMeasure hn p hp d) =
      (Measure.map (Subtype.val : continuation d.domain d.bottom → Space n × ℝ)
        (continuationMeasure hn p hp d)).restrict (cylinder d.toReferenceCylinder) ∧
    (continuationMeasure hn p hp d).support ⊆ Subtype.val ⁻¹' d.compactSet ∧
    (continuationMeasure hn p hp d) univ =
      (capacitaryMeasure hn p hp d) (Subtype.val ⁻¹' d.compactSet) ∧
    parabolicCapacity hn p hp d =
      (continuationMeasure hn p hp d) (Subtype.val ⁻¹' d.compactSet) ∧
    parabolicCapacity hn p hp d < ⊤ := by
  first | exact PParabolic.GeneralReference.capacitaryMeasure_continuation | (apply PParabolic.GeneralReference.capacitaryMeasure_continuation; all_goals assumption)

end solution_002

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_003

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.parabolicCapacity_eq_sup {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    continuationMeasure hn p hp d ∈ admissibleSources p d ∧
    (∀ ν ∈ admissibleSources p d,
      ν (Subtype.val ⁻¹' d.compactSet) ≤ parabolicCapacity hn p hp d) ∧
    parabolicCapacity hn p hp d =
      sSup {m : ℝ≥0∞ | ∃ ν ∈ admissibleSources p d,
        m = ν (Subtype.val ⁻¹' d.compactSet)} := by
  first | exact PParabolic.GeneralReference.parabolicCapacity_eq_sup | (apply PParabolic.GeneralReference.parabolicCapacity_eq_sup; all_goals assumption)

end solution_003

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_004

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.parabolicCapacity_top_independent {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) (c : ℝ)
    (hbc : d.bottom < c)
    (hK : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom c) :
    parabolicCapacity hn p hp {d with top := c, bottom_lt_top := hbc, subset := hK} =
      parabolicCapacity hn p hp d := by
  first | exact PParabolic.GeneralReference.parabolicCapacity_top_independent | (apply PParabolic.GeneralReference.parabolicCapacity_top_independent; all_goals assumption)

end solution_004

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_005

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.continuationPotential_mono_reference {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (hU : continuation d.domain d.bottom ⊆ continuation e.domain e.bottom) :
    ∀ z : continuation d.domain d.bottom,
      continuationPotential hn p hp d z ≤
        continuationPotential hn p hp e ⟨z.val, hU z.property⟩ := by
  first | exact PParabolic.GeneralReference.continuationPotential_mono_reference | (apply PParabolic.GeneralReference.continuationPotential_mono_reference; all_goals assumption)

end solution_005

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_006

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.capacitaryPotential_le_of_isSuperparabolic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : CapacityDatum n) (w : Space n × ℝ → EReal)
    (hw : IsSuperparabolic p (cylinder d.toReferenceCylinder) w)
    (hw0 : ∀ z ∈ cylinder d.toReferenceCylinder, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∀ z : cylinder d.toReferenceCylinder,
      (capacitaryPotential hn p hp d z : EReal) ≤ w z.val := by
  first | exact PParabolic.GeneralReference.capacitaryPotential_le_of_isSuperparabolic | (apply PParabolic.GeneralReference.capacitaryPotential_le_of_isSuperparabolic; all_goals assumption)

end solution_006

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_007

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.capacity_added_time_slice {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (T : ℝ) (hT : T ∈ Ioo d.bottom d.top)
    (hbefore : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom T)
    (x0 : Space n) (ρ : ℝ) (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆ d.domain.carrier) :
    let F := (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ)
    let S := F ×ˢ ({T} : Set ℝ)
    let e : CapacityDatum n :=
      { d with
        compactSet := d.compactSet ∪ S
        isCompact := d.isCompact.union (((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton)
        subset := union_subset d.subset (by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩) }
    (parabolicCapacity hn p hp e).toReal - (parabolicCapacity hn p hp d).toReal =
      ∫ x : F, (d.height - capacitaryPotential hn p hp d
        ⟨(x.val,T), hF x.property, hT⟩)
        ∂Measure.comap (Subtype.val : F → Space n) (volume.restrict F) := by
  first | exact PParabolic.GeneralReference.capacity_added_time_slice | (apply PParabolic.GeneralReference.capacity_added_time_slice; all_goals assumption)

end solution_007

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_008

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.capacity_time_slice {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (Q : ReferenceCylinder n)
    (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : T ∈ Ioo Q.bottom Q.top)
    (x0 : Space n) (ρ : ℝ) (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆ Q.domain.carrier) :
    let F := (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ)
    let d : CapacityDatum n :=
      { Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ }
    (parabolicCapacity hn p hp d).toReal = a * (volume F).toReal := by
  first | exact PParabolic.GeneralReference.capacity_time_slice | (apply PParabolic.GeneralReference.capacity_time_slice; all_goals assumption)

end solution_008

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_009

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.exists_capacity_rough_product_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (Q : ReferenceCylinder n)
      (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ Q.domain.carrier)
      (a : ℝ) (ha : 0 < a) (s t : ℝ) (hJ : Icc s t ⊆ Ioo Q.bottom Q.top),
      let d : CapacityDatum n :=
        { Q with
          height := a
          height_pos := ha
          compactSet := H ×ˢ Icc s t
          isCompact := hH.prod isCompact_Icc
          subset := by
            rintro ⟨x,τ⟩ ⟨hx,hτ⟩
            exact ⟨hHG hx, hJ hτ⟩ }
      ENNReal.ofReal c0 * ENNReal.ofReal a ^ (p.val-1) * volume (Icc s t) *
        ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHG ≤
          parabolicCapacity hn p (Or.inr hp) d := by
  first | exact PParabolic.GeneralReference.exists_capacity_rough_product_lower_bound | (apply PParabolic.GeneralReference.exists_capacity_rough_product_lower_bound; all_goals assumption)

end solution_009

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_010

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.exists_parabolicCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : CapacityDatum n)
      (h : ℝ) (hh : 0 < h), h ≤ d.height →
      let dh : CapacityDatum n := {d with height := h, height_pos := hh}
      (parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*((h/d.height)^(p.val-1)+(h/d.height)^(1/(p.val-1))) *
          (parabolicCapacity hn p (Or.inr hp) d).toReal ∧
      (parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*(h/d.height)^(1/(p.val-1)) *
          (parabolicCapacity hn p (Or.inr hp) d).toReal := by
  first | exact PParabolic.GeneralReference.exists_parabolicCapacity_height_comparison | (apply PParabolic.GeneralReference.exists_parabolicCapacity_height_comparison; all_goals assumption)

end solution_010

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_011

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.exists_penalty_family_degenerate
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hsψ : tsupport ψ.function ⊆ cylinder Q) (hψa : ∀ z, ψ.function z ≤ a) :
    let D := Q.domain.carrier
    let Ω := continuation Q.domain Q.bottom
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → (T : ℝ) → (hT : Q.bottom < T) → PParabolic.FunctionSpaces.Evolution.HPath D Q.bottom T,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ ν : ℕ → Measure Ω, ∃ μ : Measure Ω, ∃ B : ℝ,
      let f := fun (j : ℕ) (z : PParabolic.Space n × ℝ) =>
        ((j+1:ℕ):ℝ) * max (ψ.function z-u j z) 0
      let M := fun j => ∫ z, f j z ∂volume.restrict Ω
      (∀ j T (hT : Q.bottom < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p Q.domain.geometry.1
          Q.domain.geometry.2.2.1 hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ.function (x,t.val)-s) 0) (paths j T hT)) ∧
      (∀ j T (hT : Q.bottom < T) (w : PParabolic.FunctionSpaces.Evolution.HPath D Q.bottom T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p Q.domain.geometry.1
          Q.domain.geometry.2.2.1 hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ.function (x,t.val)-s) 0) w → w = paths j T hT) ∧
      (∀ j T (hT : Q.bottom < T),
        ContinuousOn (u j) (closure D ×ˢ Icc Q.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q.bottom T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j, ∀ z ∈ closure D ×ˢ Ici Q.bottom,
        (z.2 = Q.bottom ∨ z.1 ∈ frontier D) → u j z = 0) ∧
      (∀ j, HasZeroReferenceValues p Q.domain Q.bottom (u j)) ∧
      (∀ j, ∀ z ∈ Ω, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      ContinuousOn U (closure D ×ˢ Ici Q.bottom) ∧
      HasZeroReferenceValues p Q.domain Q.bottom U ∧
      (∀ (z : Space n × ℝ) (hz : z ∈ Ω),
        (U z : EReal) = balayage p Q.domain Q.bottom ψ ⟨z, hz⟩) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (u j) (G j) ∧
        MemLp (u j) p.q (volume.restrict Ω) ∧ MemLp (G j) p.q (volume.restrict Ω)) ∧
      (∀ j T (hT : Q.bottom < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D Q.bottom T (u j) (G j)) ∧
      PParabolic.IsWeakSupersolutionWith p Ω U H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ j, IsFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ν j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
          (volume.withDensity (fun z => ENNReal.ofReal (f j z))) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ tsupport ψ.function}) ∧
      IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ.function} ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
          ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : Ω → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun j => ∫ z : Ω, φ z ∂ν j) atTop (𝓝 (∫ z : Ω, φ z ∂μ))) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ j, Integrable (f j) (volume.restrict Ω) ∧
        ENNReal.ofReal (M j) = (ν j) Set.univ ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*M j)) ∧
      0 ≤ B ∧ (∀ j, M j ≤ B ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*B)) ∧
      (∀ ha' : 0 < a,
        let d : CapacityDatum n :=
          { toReferenceCylinder := Q, height := a, compactSet := tsupport ψ.function,
            height_pos := ha', isCompact := ψ.compactSupport, subset := hsψ }
        ∀ j, M j ≤ (parabolicCapacity hn p (Or.inr hp) d).toReal ∧
          (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤
            ENNReal.ofReal (a*(parabolicCapacity hn p (Or.inr hp) d).toReal)) := by
  first | exact PParabolic.GeneralReference.exists_penalty_family_degenerate | (apply PParabolic.GeneralReference.exists_penalty_family_degenerate; all_goals assumption)

end solution_011

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_012

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open scoped BigOperators

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.exists_potential_union_sub_le
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    -- C8 compact obstacles, continued beyond the displayed finite top.
    (∀ (d : CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      let dF : CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : CapacityDatum n :=
        {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF,
                subset := union_subset d.subset hFQ}
      let P := continuationPotential hn p (Or.inr hp) d
      let V := continuationPotential hn p (Or.inr hp) dU
      (∀ z : continuation d.domain d.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ d.height) ∧
      (∀ z : continuation d.domain d.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min d.height
          (C*(parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi d.bottom → ℝ)),
        let w := fun x : d.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : d.domain.carrier → Space n))) ≤
          (parabolicCapacity hn p (Or.inr hp) dF).toReal)) ∧
    -- C8 continuous obstacles. The retained support need not lie below Q.top or tstar.
    (∀ (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
      (ψ φ : ObstacleDatum Q.domain Q.bottom),
      Continuous ψ.function → Continuous φ.function →
      (∀ z, ψ.function z ≤ h) → (∀ z, φ.function z ≤ h) →
      ∀ (F : Set (Space n × ℝ)) (hF : IsCompact F)
        (hFQ : F ⊆ cylinder Q), tsupport φ.function ⊆ F →
      ∀ tstar : ℝ, (∀ z ∈ tsupport φ.function, z.2 ≤ tstar) →
      let dF : CapacityDatum n :=
        { toReferenceCylinder := Q, height := h, height_pos := hh,
          compactSet := F, isCompact := hF, subset := hFQ }
      let P := obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ
      let V := obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom (maxObstacle ψ φ)
      (∀ z : continuation Q.domain Q.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ h) ∧
      (∀ z : continuation Q.domain Q.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min h
          (C*(parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi Q.bottom → ℝ)),
        let w := fun x : Q.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : Q.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : Q.domain.carrier → Space n))) ≤
          (parabolicCapacity hn p (Or.inr hp) dF).toReal)) := by
  first | exact PParabolic.GeneralReference.exists_potential_union_sub_le | (apply PParabolic.GeneralReference.exists_potential_union_sub_le; all_goals assumption)

end solution_012

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_013

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open scoped BigOperators

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.exists_reception_saturation_finite_cumulative
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧ 0 < C ∧
      -- The shared constants produce reception; it is not an input premise.
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ spaceTimeCylinder (euclideanBall (8*L*R)) (-5*s) s,
        let d : CapacityDatum n :=
          { domain := ⟨euclideanBall (8*L*R),
              isReferenceDomain_euclideanBall (8*L*R) (by positivity)⟩
            bottom := -5*s, top := s,
            bottom_lt_top := by
              have hs : 0 < s := by dsimp [s]; positivity
              linarith
            height := a, height_pos := ha, compactSet := K,
            isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (parabolicCapacity hn p hp d).toReal →
        (2 < p.val → ∀ x ∈ euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
            q ≤ capacitaryPotential hn p hp d ⟨(x,t), hz⟩) ∧
        (p.val < 2 → ∀ x ∈ euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
            c₀*q ≤ capacitaryPotential hn p hp d ⟨(x,t), hz⟩)) ∧
      -- C7: every reference cylinder containing zero, both Wiener ranges.
      (∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a : ℝ) (ha : 0 < a) (H : ℝ) (hH : a < H),
        ∀ (Q : ReferenceCylinder n), (0 : Space n × ℝ) ∈ cylinder Q →
        ¬ Summable (intrinsicWienerTerm hn p hp T a ha) →
        ∀ J₀ : ℕ, ∃ (I : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
          I.Nonempty ∧
          (∀ j ∈ I, J₀ ≤ j ∧
            q j ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j) ∧
          let K := ⋃ j ∈ I, intrinsicTestSet T j (q j) (hq j)
          ∃ (hK : IsCompact K) (hKQ : K ⊆ cylinder Q),
            K ⊆ Θᶜ ∧ K ⊆ {z : Space n × ℝ | z.2 < 0} ∧
            let d : CapacityDatum n :=
              { toReferenceCylinder := Q, height := H, compactSet := K,
                height_pos := lt_trans ha hH, isCompact := hK, subset := hKQ }
            ∃ O : Set (Space n × ℝ),
              IsOpen O ∧ (0 : Space n × ℝ) ∈ O ∧ O ⊆ cylinder Q ∧ Disjoint O K ∧
              (∀ z : cylinder Q, z.val ∈ O → H-a ≤ capacitaryPotential hn p hp d z) ∧
              ContinuousOn (capacitaryPotential hn p hp d) (Subtype.val ⁻¹' O)) ∧
      -- C9 singular clause: finite references only, no height reduction.
      (p.val < 2 →
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        ∀ (d : CapacityDatum n), d.height = a →
          d.compactSet = (⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
          capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j)) ∧
      -- Finite-reference consequence of C9's degenerate bound.
      (2 < p.val → ∃ A : ℝ, 1 < A ∧
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        ∀ (d : CapacityDatum n), d.height = a/A →
          d.compactSet = (⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
          capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min (a/A) (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j)) := by
  first | exact PParabolic.GeneralReference.exists_reception_saturation_finite_cumulative | (apply PParabolic.GeneralReference.exists_reception_saturation_finite_cumulative; all_goals assumption)

end solution_013

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_014

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.exists_variationalCapacity_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧ ∀ (d : CapacityDatum n), d.height = 1 →
      let V := variationalCapacity p hp d.domain d.bottom d.compactSet d.isCompact
        (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩)
      V ≤ ENNReal.ofReal C * parabolicCapacity hn p (Or.inr hp) d ∧
      parabolicCapacity hn p (Or.inr hp) d ≤ ENNReal.ofReal C * V := by
  first | exact PParabolic.GeneralReference.exists_variationalCapacity_comparison | (apply PParabolic.GeneralReference.exists_variationalCapacity_comparison; all_goals assumption)

end solution_014

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity

namespace PParabolic.GeneralReference

section solution_015

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set MeasureTheory Filter

open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open PParabolic.GeneralReference

theorem _root_.PParabolic.Comparator.ReferenceCapacity.source_restriction
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (A : ReferenceCylinder n) (d : CapacityDatum n)
    (hsub : cylinder d.toReferenceCylinder ⊆ cylinder A)
    (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : Equation.LocalEnergy.Weak.HasEnergyOn p A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict (cylinder A)))
    (hf0 : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ f z)
    (hub : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ u z ∧ u z ≤ d.height)
    (heq : ∀ φ : Analysis.smoothTestSubmodule (cylinder A),
      (∫ z in cylinder A, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in cylinder A, f z * φ.val z) :
    (∫ z in d.compactSet, f z) ≤ (parabolicCapacity hn p hp d).toReal := by
  first | exact PParabolic.GeneralReference.source_restriction | (apply PParabolic.GeneralReference.source_restriction; all_goals assumption)

end solution_015

end PParabolic.GeneralReference

namespace PParabolic.Comparator.ReferenceCapacity

end PParabolic.Comparator.ReferenceCapacity
