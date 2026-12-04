/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.MaxObstacle
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterPotentialLimit
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.TotalMassLimit
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.PenaltySmoothing
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterObstacles
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.RieszVagueLimit
import PParabolic.GeneralReference.Capacity.DatumExtensionality
import PParabolic.GeneralReference.Obstacle.DatumExtensionality
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification
import PParabolic.Boundary.Necessity.PastRepresentativeOrder
import PParabolic.Supersolutions.LocalRestriction
import Mathlib.Tactic

/-! Proof-specific compact outer limits for `ExistsPotentialUnionSubLe`,
including the common outer approximation, pointwise bounds, and slice limit. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped Topology ENNReal

open PParabolic.Internal.TierC.CapacityAddedTimeSlice

namespace PParabolic.Internal.TierC
namespace ExistsPotentialUnionSubLe

private theorem outer_unionDatum_eq {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p}
    {d : GeneralReference.CapacityDatum n}
    {F V : Set (Space n × ℝ)}
    {A : OuterObstacleData d.domain d.bottom d.compactSet V d.height}
    {B : OuterObstacleData d.domain d.bottom F V d.height}
    (R : RieszVagueData hn p hp d F V A B) (m : ℕ) :
    GeneralReference.maxObstacle (R.outerDatum .retained m) (R.outerDatum .added m) =
      R.outerDatum .union m := by
  apply _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
  funext z
  change max ((R.outerDatum .retained m).function z)
      ((R.outerDatum .added m).function z) = (R.outerDatum .union m).function z
  rw [R.outerDatum_function .retained m, R.outerDatum_function .added m,
    R.outerDatum_function .union m]
  change max (A.obstacle m z) (B.obstacle m z) = R.obstacle m z
  exact (R.obstacle_eq m z).symm


private theorem compact_union_order {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
    (hF : IsCompact F) (hFQ : F ⊆ GeneralReference.cylinder d.toReferenceCylinder) :
    let dU : GeneralReference.CapacityDatum n := { d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
    ∀ z : GeneralReference.continuation d.domain d.bottom,
      GeneralReference.continuationPotential hn p hp d z ≤
        GeneralReference.continuationPotential hn p hp dU z := by
  intro dU z
  have hobstacle (y : Space n × ℝ) :
      (GeneralReference.compactObstacle d).function y ≤
        (GeneralReference.compactObstacle dU).function y := by
    change d.compactSet.indicator (fun _ => d.height) y ≤
      (d.compactSet ∪ F).indicator (fun _ => d.height) y
    by_cases hy : y ∈ d.compactSet
    · simp [Set.indicator, hy]
    · by_cases hf : y ∈ F <;> simp [Set.indicator, hy, hf, d.height_pos.le]
  have hred (y : Space n × ℝ) :
      Supersolutions.Comparison.pointwiseReduction p
          (GeneralReference.continuation d.domain d.bottom)
          (GeneralReference.compactObstacle d).function y ≤
        Supersolutions.Comparison.pointwiseReduction p
          (GeneralReference.continuation d.domain d.bottom)
          (GeneralReference.compactObstacle dU).function y := by
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p
        (GeneralReference.continuation d.domain d.bottom)
        (GeneralReference.compactObstacle d).function, v.val y) ≤ _
    apply le_iInf
    intro v
    let w : Supersolutions.Comparison.pointwiseMajorants p
        (GeneralReference.continuation d.domain d.bottom)
        (GeneralReference.compactObstacle d).function :=
      ⟨v.val, v.property.1, fun x hx =>
        ⟨(v.property.2 x hx).1,
          (EReal.coe_le_coe_iff.mpr (hobstacle x)).trans (v.property.2 x hx).2⟩⟩
    exact iInf_le_of_le w le_rfl
  have hbal :
      GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d) z ≤
        GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle dU) z := by
    change Analysis.Comparison.lowerRegularization
        (GeneralReference.continuation d.domain d.bottom)
        (Supersolutions.Comparison.pointwiseReduction p
          (GeneralReference.continuation d.domain d.bottom)
          (GeneralReference.compactObstacle d).function) z.val ≤ _
    apply _root_.PParabolic.Analysis.Comparison.lowerRegularization_mono_on
    intro y hy
    exact hred y
  have hP := (GeneralReference.continuationPotential_characterization hn p hp d
      (GeneralReference.continuationPotential hn p hp d)).mpr rfl z
  have hV := (GeneralReference.continuationPotential_characterization hn p hp dU
      (GeneralReference.continuationPotential hn p hp dU)).mpr rfl z
  apply EReal.coe_le_coe_iff.mp
  calc
    (GeneralReference.continuationPotential hn p hp d z : EReal) =
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z := hP
    _ ≤ GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle dU) z := hbal
    _ = (GeneralReference.continuationPotential hn p hp dU z : ℝ) := hV.symm

private theorem compact_potential_bounds {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ GeneralReference.continuationPotential hn p hp d z ∧
      GeneralReference.continuationPotential hn p hp d z ≤ d.height := by
  obtain ⟨u, hu, hsuper, _, hnonneg, hbound, _, _, _⟩ :=
    balayage_properties hn p hp d.domain d.bottom (GeneralReference.compactObstacle d)
  have hrepr : (fun z : continuation d.domain d.bottom => u z.val) =
      GeneralReference.continuationPotential hn p hp d := by
    apply (GeneralReference.continuationPotential_characterization hn p hp d
      (fun z => u z.val)).mp
    exact hu
  have hobs : ∀ z, (GeneralReference.compactObstacle d).function z ≤ d.height := by
    intro z
    by_cases hz : z ∈ d.compactSet
    · simp [GeneralReference.compactObstacle, hz]
    · simp [GeneralReference.compactObstacle, hz, d.height_pos.le]
  intro z
  rw [← congrFun hrepr z]
  exact ⟨hnonneg z.val z.property,
    hbound d.height hobs z.val z.property⟩

private theorem obstacle_balayage_mono {n : ℕ} {p : Exponent}
    {D : GeneralReference.ReferenceDomain n} {b : ℝ}
    (ψ φ : ObstacleDatum D b)
    (hψφ : ∀ y, ψ.function y ≤ φ.function y)
    (z : continuation D b) :
    GeneralReference.balayage p D b ψ z ≤
      GeneralReference.balayage p D b φ z := by
  have hred (y : Space n × ℝ) :
      Supersolutions.Comparison.pointwiseReduction p (continuation D b)
          ψ.function y ≤
        Supersolutions.Comparison.pointwiseReduction p (continuation D b)
          φ.function y := by
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p
        (continuation D b) ψ.function, v.val y) ≤
      ⨅ v : Supersolutions.Comparison.pointwiseMajorants p
        (continuation D b) φ.function, v.val y
    apply le_iInf
    intro v
    let w : Supersolutions.Comparison.pointwiseMajorants p
        (continuation D b) ψ.function :=
      ⟨v.val, v.property.1, fun x hx =>
        ⟨(v.property.2 x hx).1,
          (EReal.coe_le_coe_iff.mpr (hψφ x)).trans (v.property.2 x hx).2⟩⟩
    exact iInf_le_of_le w le_rfl
  change Analysis.Comparison.lowerRegularization (continuation D b)
      (Supersolutions.Comparison.pointwiseReduction p (continuation D b)
        ψ.function) z.val ≤ _
  exact _root_.PParabolic.Analysis.Comparison.lowerRegularization_mono_on
    (continuation D b)
    (Supersolutions.Comparison.pointwiseReduction p (continuation D b) ψ.function)
    (Supersolutions.Comparison.pointwiseReduction p (continuation D b) φ.function)
    (fun y _ => hred y) z.val

private theorem compact_potential_canonical_rep {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation d.domain d.bottom,
        u z.val = GeneralReference.continuationPotential hn p hp d z) ∧
      ∀ z : continuation d.domain d.bottom,
        pastEssLiminf (continuation d.domain d.bottom) u z = (u z.val : EReal) := by
  obtain ⟨u, hu, hsuper, _, hnonneg, hbound, _, _, _⟩ :=
    balayage_properties hn p hp d.domain d.bottom (GeneralReference.compactObstacle d)
  have hrepr : (fun z : continuation d.domain d.bottom => u z.val) =
      GeneralReference.continuationPotential hn p hp d := by
    apply (GeneralReference.continuationPotential_characterization hn p hp d
      (fun z => u z.val)).mp
    exact hu
  have hloc : ∀ z ∈ continuation d.domain d.bottom, ∃ S : Set (Space n × ℝ),
      S ∈ 𝓝 z ∧ ∃ M : ℝ, ∀ y ∈ S ∩ continuation d.domain d.bottom,
        |u y| ≤ M := by
    intro z hz
    refine ⟨univ, univ_mem, d.height, ?_⟩
    intro y hy
    have hyU : y ∈ continuation d.domain d.bottom := hy.2
    have hnny := hnonneg y hyU
    have hby := hbound d.height (fun x => by
      by_cases hx : x ∈ d.compactSet
      · simp [GeneralReference.compactObstacle, hx]
      · simp [GeneralReference.compactObstacle, hx, d.height_pos.le]) y hyU
    exact abs_le.mpr ⟨(neg_nonpos.mpr d.height_pos.le).trans hnny, hby⟩
  have hcan := IsSuperparabolic.eq_essLiminf hn p hp
      (continuation d.domain d.bottom)
      (by
        change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
        exact d.domain.geometry.1.prod isOpen_Ioi)
      u hsuper hloc
  refine ⟨u, ?_, ?_⟩
  · intro z
    exact congrFun hrepr z
  · intro z
    exact (hcan z z.property).1.symm

private theorem outer_limit_value_eq_potential {n : ℕ}
    {hn : 2 ≤ n} {p : Exponent} {hp : IsWienerExponent n p}
    {d : GeneralReference.CapacityDatum n} {F V : Set (Space n × ℝ)}
    {A : OuterObstacleData d.domain d.bottom d.compactSet V d.height}
    {B : OuterObstacleData d.domain d.bottom F V d.height}
    (R : RieszVagueData hn p hp d F V A B)
    (c : OuterPotentialFamily) (d' : GeneralReference.CapacityDatum n)
    (hdom : d'.domain = d.domain) (hbottom : d'.bottom = d.bottom)
    (hdatum : R.limitDatum c = d')
    (z : continuation d.domain d.bottom) :
    R.limitValue c z.val =
      GeneralReference.continuationPotential hn p hp d'
        ⟨z.val, by rw [hdom, hbottom]; exact z.property⟩ := by
  cases hdatum
  let z' : continuation (R.limitDatum c).domain (R.limitDatum c).bottom :=
    ⟨z.val, by rw [R.limitDomain c, R.limitBottom c]; exact z.property⟩
  have hR := R.limitRep c z'
  have hP := (GeneralReference.continuationPotential_characterization hn p hp
    (R.limitDatum c) (GeneralReference.continuationPotential hn p hp (R.limitDatum c))).mpr rfl z'
  apply EReal.coe_injective
  exact hR.trans hP.symm

/-- Choose common compact outer collars and use the common-support total-mass limit for every retained and added pair. The source-time collar `tstar + eta m` remains in each pointwise estimate before passing to the compact limits. (manuscript, `thm:removal`) -/
theorem compact_limit_outer_approximation
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      ∃ (A : OuterObstacleData d.domain d.bottom d.compactSet
          (cylinder d.toReferenceCylinder) d.height)
        (B : OuterObstacleData d.domain d.bottom F
          (cylinder d.toReferenceCylinder) d.height)
        (eta : ℕ → ℝ),
        (∀ m, 0 < eta m ∧ B.collars m ⊆ {z | z.2 < tstar + eta m}) ∧
        Antitone eta ∧ Tendsto eta atTop (𝓝 0) ∧
        Nonempty (TotalMassLimitData hn p (Or.inr hp) d F
          (cylinder d.toReferenceCylinder) hF
          (by
            change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.toReferenceCylinder.top)
            exact d.domain.geometry.1.prod isOpen_Ioo)
          (by intro z hz; exact hz) d.subset hFQ A B) ∧
        ∀ m,
          let d_m : GeneralReference.CapacityDatum n :=
            { toReferenceCylinder := d.toReferenceCylinder
              height := d.height
              compactSet := B.collars m
              height_pos := d.height_pos
              isCompact := (B.properties m).2.2.2.2.1
              subset := by
                intro z hz
                have hzN : z ∈ B.support := by
                  have hcoll : B.collars m ⊆ B.support :=
                    ((B.properties m).2.2.2.1).subset.trans
                      (B.properties m).2.2.1
                  exact hcoll hz
                exact B.support_subset hzN }
          ∃ ψm φm : ObstacleDatum d.domain d.bottom,
          ψm.function = A.obstacle m ∧ φm.function = B.obstacle m ∧
          ∃ Uψ Uχ : Space n × ℝ → ℝ,
            (∀ z : continuation d.domain d.bottom,
              (Uψ z.val : EReal) = GeneralReference.balayage p d.domain d.bottom ψm z ∧
              (Uχ z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
                (GeneralReference.maxObstacle ψm φm) z) ∧
            (∀ z : continuation d.domain d.bottom,
              max d.bottom (tstar + eta m) < z.val.2 →
              0 ≤ Uχ z.val - Uψ z.val ∧
              Uχ z.val - Uψ z.val ≤ min d.height
                (C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) d_m).toReal ^
                    (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
                  (z.val.2 - max d.bottom (tstar + eta m)) ^
                    (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
            ∀ T : ℝ, d.bottom < T →
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
                Integrable (fun x => Uχ (x,t) - Uψ (x,t))
                  (volume.restrict d.domain.carrier) ∧
                (∫ x in d.domain.carrier, Uχ (x,t) - Uψ (x,t)) ≤
                  (GeneralReference.parabolicCapacity hn p (Or.inr hp) d_m).toReal := by
  classical
  obtain ⟨C, hC, hsmooth⟩ := penalty_smoothing hn p hp
  refine ⟨C, hC, ?_⟩
  intro d F hF hFQ tstar hFtime
  let Q := d.toReferenceCylinder
  let U := cylinder Q
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom Q.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hUD : U ⊆ continuation d.domain d.bottom := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom Q.top at hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hz.1, hz.2.1⟩
  obtain ⟨ψ, φ, ξ, K_m, F_m, N, eta, hNcompact, hNU, hND,
      hψprops, hψnested, hψintersection, hψsandwich, hψanti, hψnear, hψlimit,
      hφprops, hφnested, hφintersection, hφsandwich, hφanti, hφnear, hφlimit,
      htime, hetaAnti, hetaT, hξeq, hξprops, hξlimit⟩ :=
    outer_obstacles_pair d.domain d.bottom d.compactSet F U
      d.isCompact hF d.subset hFQ hU hUD d.height d.height_pos tstar hFtime
  let A : OuterObstacleData d.domain d.bottom d.compactSet U d.height :=
    { obstacle := ψ
      collars := K_m
      support := N
      support_compact := hNcompact
      support_subset := hNU
      support_continuation := hND
      properties := hψprops
      nested := hψnested
      intersection := hψintersection
      sandwich := hψsandwich
      antitone := hψanti
      eventually_subset_open := hψnear
      pointwise_limit := hψlimit }
  let B : OuterObstacleData d.domain d.bottom F U d.height :=
    { obstacle := φ
      collars := F_m
      support := N
      support_compact := hNcompact
      support_subset := hNU
      support_continuation := hND
      properties := hφprops
      nested := hφnested
      intersection := hφintersection
      sandwich := hφsandwich
      antitone := hφanti
      eventually_subset_open := hφnear
      pointwise_limit := hφlimit }
  obtain ⟨M⟩ := total_mass_limit hn p (Or.inr hp) d F U hF hU
    (by intro z hz; exact hz) d.subset hFQ A B
  refine ⟨A, B, eta, ?_, hetaAnti, hetaT, ⟨M⟩, ?_⟩
  · intro m
    exact htime m
  · intro m
    let d_m : GeneralReference.CapacityDatum n :=
      { toReferenceCylinder := Q
        height := d.height
        compactSet := B.collars m
        height_pos := d.height_pos
        isCompact := (B.properties m).2.2.2.2.1
        subset := by
          intro z hz
          have hzN : z ∈ B.support := by
            have hcoll : B.collars m ⊆ B.support :=
              ((B.properties m).2.2.2.1).subset.trans (B.properties m).2.2.1
            exact hcoll hz
          exact B.support_subset hzN }
    have hcollSupport : tsupport (B.obstacle m) ⊆ B.collars m := by
      rw [(B.properties m).2.2.2.1]
    have hcollQ : B.collars m ⊆ cylinder Q := d_m.subset
    have hφtime : ∀ z ∈ tsupport (B.obstacle m), z.2 ≤ tstar + eta m := by
      intro z hz
      have hzColl : z ∈ B.collars m := hcollSupport hz
      have htime' := htime m
      exact le_of_lt (htime'.2 hzColl)
    let ψm : ObstacleDatum d.domain d.bottom :=
      { function := A.obstacle m
        nonneg := fun z => (A.properties m).2.2.2.2.2.2 z |>.1
        bounded := ⟨d.height, by
          rintro _ ⟨z, rfl⟩
          exact (A.properties m).2.2.2.2.2.2 z |>.2⟩
        compactSupport := (A.properties m).2.1
        support_subset := ((A.properties m).2.2.1).trans A.support_subset |>.trans hUD }
    let φm : ObstacleDatum d.domain d.bottom :=
      { function := B.obstacle m
        nonneg := fun z => (B.properties m).2.2.2.2.2.2 z |>.1
        bounded := ⟨d.height, by
          rintro _ ⟨z, rfl⟩
          exact (B.properties m).2.2.2.2.2.2 z |>.2⟩
        compactSupport := (B.properties m).2.1
        support_subset := ((B.properties m).2.2.1).trans B.support_subset |>.trans hUD }
    obtain ⟨Uψ, Uχ, hrep, hpoint, hslice⟩ :=
      hsmooth Q d.height d.height_pos ψm φm
        (A.properties m).1 (B.properties m).1
        (fun z => ((A.properties m).2.2.2.2.2.2 z).2)
        (fun z => ((B.properties m).2.2.2.2.2.2 z).2)
        (B.collars m) (B.properties m).2.2.2.2.1 hcollQ
        hcollSupport (tstar + eta m) hφtime
    refine ⟨ψm, φm, rfl, rfl, Uψ, Uχ, ?_, ?_, ?_⟩
    · intro z
      exact hrep z
    · intro z hz
      simpa [Q] using hpoint z hz
    · intro T hT
      simpa [Q] using hslice T hT

/-- The every-point strict post-source-time decay clause follows from the shared collar potential limits and the past canonical representatives of the compact potentials. (manuscript, `thm:removal`) -/
theorem compact_limit_pointwise {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      let dF : GeneralReference.CapacityDatum n :=
        { d with compactSet := F, isCompact := hF, subset := hFQ }
      let dU : GeneralReference.CapacityDatum n := { d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
      let P := GeneralReference.continuationPotential hn p (Or.inr hp) d
      let V := GeneralReference.continuationPotential hn p (Or.inr hp) dU
      ∀ z : continuation d.domain d.bottom, tstar < z.val.2 →
        0 ≤ V z - P z ∧
        V z - P z ≤ min d.height
          (C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) := by
  classical
  obtain ⟨C, hC, happ⟩ := compact_limit_outer_approximation hn p hp
  refine ⟨C, hC, ?_⟩
  intro d F hF hFQ tstar hFtime dF dU P V z hz
  let U := continuation d.domain d.bottom
  let Pext : Space n × ℝ → ℝ := fun y => if hy : y ∈ U then P ⟨y, hy⟩ else 0
  let Vext : Space n × ℝ → ℝ := fun y => if hy : y ∈ U then V ⟨y, hy⟩ else 0
  have hPext (z : continuation d.domain d.bottom) : Pext z.val = P z := by
    simp [Pext]
  have hVext (z : continuation d.domain d.bottom) : Vext z.val = V z := by
    simp [Vext]
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  let g : Space n × ℝ → ℝ := fun y =>
    C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
      (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
      (y.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))
  let O : Set (Space n × ℝ) := U ∩ {y | tstar < y.2}
  have hO : IsOpen O := hU.inter (isOpen_lt continuous_const continuous_snd)
  have hOU : O ⊆ U := inter_subset_left
  have hg : ContinuousOn g O := by
    intro y hy
    have hbase : ContinuousAt (fun w : Space n × ℝ => w.2 - tstar) y :=
      continuous_snd.continuousAt.sub continuousAt_const
    have hpow := hbase.rpow_const
      (p := -(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))
      (Or.inl (ne_of_gt (sub_pos.mpr hy.2)))
    exact (continuousAt_const.mul hpow).continuousWithinAt
  obtain ⟨u, hu, hpastU⟩ :=
    compact_potential_canonical_rep hn p (Or.inr hp) d
  obtain ⟨v, hv, hpastV⟩ :=
    compact_potential_canonical_rep hn p (Or.inr hp) dU
  have hglobP := compact_potential_bounds hn p (Or.inr hp) d
  have hglobV := compact_potential_bounds hn p (Or.inr hp) dU
  have hglobOrder := compact_union_order hn p (Or.inr hp) d F hF hFQ
  have hpointAE : ∀ᵐ y ∂volume.restrict U,
      tstar < y.2 → 0 ≤ Vext y - Pext y ∧ Vext y - Pext y ≤ g y := by
    by_cases hbt : d.bottom ≤ tstar
    · obtain ⟨A, B, eta, htime, hetaAnti, hetaT, hM, hcollars⟩ :=
        happ d F hF hFQ tstar hFtime
      obtain ⟨M⟩ := hM
      let R := M.rieszVague
      have hlimitRet : R.limitDatum .retained = d := by
        apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
        · exact R.limitDomain .retained
        · exact R.limitBottom .retained
        · exact R.limitTop .retained
        · exact R.limitHeight .retained
        · simpa [R, outerPotentialSet] using R.limitCompactSet .retained
      have hlimitAdd : R.limitDatum .added = dF := by
        apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
        · exact R.limitDomain .added
        · exact R.limitBottom .added
        · exact R.limitTop .added
        · exact R.limitHeight .added
        · simpa [R, dF, outerPotentialSet] using R.limitCompactSet .added
      have hlimitUnion : R.limitDatum .union = dU := by
        apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
        · exact R.limitDomain .union
        · exact R.limitBottom .union
        · exact R.limitTop .union
        · exact R.limitHeight .union
        · simpa [R, dU, outerPotentialSet] using R.limitCompactSet .union
      have hcap : Tendsto
          (fun m => (GeneralReference.parabolicCapacity hn p (Or.inr hp)
            (R.collarDatum .added m)).toReal) atTop
          (𝓝 ((GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal)) := by
        have hc := M.collarCapacity_toReal_tendsto .added
        change Tendsto (fun m => (GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (R.collarDatum .added m)).toReal) atTop
          (𝓝 ((GeneralReference.parabolicCapacity hn p (Or.inr hp)
            (R.limitDatum .added)).toReal)) at hc
        rw [hlimitAdd] at hc
        exact hc
      have hq : Tendsto (fun m => max d.bottom (tstar + eta m)) atTop (𝓝 tstar) := by
        have hsum : Tendsto (fun m : ℕ => tstar + eta m) atTop (𝓝 tstar) := by
          simpa only [add_zero] using
            (show Tendsto (fun _ : ℕ => tstar) atTop (𝓝 tstar) from tendsto_const_nhds).add hetaT
        have hmax := (show Tendsto (fun _ : ℕ => d.bottom) atTop (𝓝 d.bottom)
          from tendsto_const_nhds).max hsum
        simpa only [max_eq_right hbt] using hmax
      have hAE := ((R.outerAELimit .retained).and (R.outerAELimit .union)).and
        (ae_restrict_mem hU.measurableSet)
      filter_upwards [hAE] with y hconv
      rcases hconv with ⟨⟨hconvP, hconvV⟩, hy⟩
      intro hyT
      let z : continuation d.domain d.bottom := ⟨y, hy⟩
      have hPval : R.limitValue .retained y = P z := by
        have h := outer_limit_value_eq_potential R .retained d rfl rfl hlimitRet z
        simpa [P] using h
      have hVval : R.limitValue .union y = V z := by
        have h := outer_limit_value_eq_potential R .union dU rfl rfl hlimitUnion z
        simpa [V] using h
      have hlimP : Tendsto (fun m => R.outerValue .retained m y) atTop (𝓝 (P z)) := by
        have h' := EReal.tendsto_coe.mp hconvP
        simpa only [hPval] using h'
      have hlimV : Tendsto (fun m => R.outerValue .union m y) atTop (𝓝 (V z)) := by
        have h' := EReal.tendsto_coe.mp hconvV
        simpa only [hVval] using h'
      have hlimDiff := hlimV.sub hlimP
      let α : ℝ := p.val / ((n : ℝ) * (p.val - 2) + p.val)
      let β : ℝ := -(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)
      have hα : 0 < α := by dsimp [α]; positivity
      have hcapPow : Tendsto
          (fun m => (GeneralReference.parabolicCapacity hn p (Or.inr hp)
            (R.collarDatum .added m)).toReal ^ α) atTop
          (𝓝 ((GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^ α)) :=
        (Real.continuous_rpow_const hα.le).tendsto _ |>.comp hcap
      have htimeSeq : Tendsto (fun m => y.2 - max d.bottom (tstar + eta m))
          atTop (𝓝 (y.2 - tstar)) := tendsto_const_nhds.sub hq
      have hpow : Tendsto
          (fun m => (y.2 - max d.bottom (tstar + eta m)) ^ β) atTop
          (𝓝 ((y.2 - tstar) ^ β)) :=
        ((Real.continuousAt_rpow_const (y.2 - tstar) β
          (Or.inl (ne_of_gt (sub_pos.mpr hyT)))).tendsto).comp htimeSeq
      have hcoeff : Tendsto (fun m => C *
          (GeneralReference.parabolicCapacity hn p (Or.inr hp)
            (R.collarDatum .added m)).toReal ^ α) atTop
          (𝓝 (C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^ α)) :=
        tendsto_const_nhds.mul hcapPow
      have hright := hcoeff.mul hpow
      have hseq : ∀ᶠ m in atTop,
          R.outerValue .union m y - R.outerValue .retained m y ≤ d.height ∧
            R.outerValue .union m y - R.outerValue .retained m y ≤
              C * (GeneralReference.parabolicCapacity hn p (Or.inr hp)
                (R.collarDatum .added m)).toReal ^ α *
                  (y.2 - max d.bottom (tstar + eta m)) ^ β := by
        filter_upwards [hq.eventually (gt_mem_nhds hyT)] with m hmq
        obtain ⟨ψm, φm, hψfun, hφfun, Uψ, Uχ, hrep, hbound, _⟩ := hcollars m
        have hψdat : ψm = R.outerDatum .retained m := by
          apply _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
          calc
            ψm.function = A.obstacle m := hψfun
            _ = (R.outerDatum .retained m).function := by
              rw [R.outerDatum_function]
              rfl
        have hφdat : φm = R.outerDatum .added m := by
          apply _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
          calc
            φm.function = B.obstacle m := hφfun
            _ = (R.outerDatum .added m).function := by
              rw [R.outerDatum_function]
              rfl
        have hχdat : GeneralReference.maxObstacle ψm φm = R.outerDatum .union m := by
          rw [hψdat, hφdat]
          exact outer_unionDatum_eq R m
        have hUψ : Uψ y = R.outerValue .retained m y := by
          apply EReal.coe_injective
          calc
            (Uψ y : EReal) = GeneralReference.balayage p d.domain d.bottom ψm z := hrep z |>.1
            _ = GeneralReference.balayage p d.domain d.bottom (R.outerDatum .retained m) z := by rw [hψdat]
            _ = (R.outerValue .retained m y : EReal) := (R.outerRep .retained m z).symm
        have hUχ : Uχ y = R.outerValue .union m y := by
          apply EReal.coe_injective
          calc
            (Uχ y : EReal) = GeneralReference.balayage p d.domain d.bottom
                (GeneralReference.maxObstacle ψm φm) z := hrep z |>.2
            _ = GeneralReference.balayage p d.domain d.bottom (R.outerDatum .union m) z := by rw [hχdat]
            _ = (R.outerValue .union m y : EReal) := (R.outerRep .union m z).symm
        let d_m : GeneralReference.CapacityDatum n :=
          { toReferenceCylinder := d.toReferenceCylinder
            height := d.height
            compactSet := B.collars m
            height_pos := d.height_pos
            isCompact := (B.properties m).2.2.2.2.1
            subset := by
              intro w hw
              have hwN : w ∈ B.support := by
                have hcoll : B.collars m ⊆ B.support :=
                  ((B.properties m).2.2.2.1).subset.trans (B.properties m).2.2.1
                exact hcoll hw
              exact B.support_subset hwN }
        have hdm : d_m = R.collarDatum .added m := by
          apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
          · exact (R.collarDomain .added m).symm
          · exact (R.collarBottom .added m).symm
          · exact (R.collarTop .added m).symm
          · exact (R.collarHeight .added m).symm
          · simpa [R, outerPotentialCollar] using (R.collarCompactSet .added m).symm
        have hsource := hbound z hmq
        rw [hUχ, hUψ] at hsource
        have hsourceHeight := hsource.2.trans (min_le_left _ _)
        have hsourceDecay := hsource.2.trans (min_le_right _ _)
        constructor
        · linarith [hsourceHeight]
        · have hsourceDecay' : R.outerValue .union m y - R.outerValue .retained m y ≤
              C * (GeneralReference.parabolicCapacity hn p (Or.inr hp)
                (R.collarDatum .added m)).toReal ^ α *
                  (y.2 - max d.bottom (tstar + eta m)) ^ β := by
            rw [← hdm]
            simpa [α, β, z] using hsourceDecay
          linarith [hsourceDecay']
      have hseqNonneg : ∀ m,
          0 ≤ R.outerValue .union m y - R.outerValue .retained m y := by
        intro m
        have hdatum := outer_unionDatum_eq R m
        have hmono := obstacle_balayage_mono (p := p)
          (R.outerDatum .retained m) (R.outerDatum .union m)
          (fun w => by
            have hw := congrArg (fun ψ => ψ.function) hdatum
            have hfun := congrFun hw w
            change max ((R.outerDatum .retained m).function w)
              ((R.outerDatum .added m).function w) =
                (R.outerDatum .union m).function w at hfun
            rw [← hfun]
            exact le_max_left _ _) z
        have hret := R.outerRep .retained m z
        have hun := R.outerRep .union m z
        have hco : (R.outerValue .retained m y : EReal) ≤
            (R.outerValue .union m y : EReal) := by
          calc
            (R.outerValue .retained m y : EReal) =
                GeneralReference.balayage p d.domain d.bottom (R.outerDatum .retained m) z := hret
            _ ≤ GeneralReference.balayage p d.domain d.bottom (R.outerDatum .union m) z := hmono
            _ = (R.outerValue .union m y : EReal) := hun.symm
        exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hco)
      have hdiffNonneg := le_of_tendsto_of_tendsto
        (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
        hlimDiff (Eventually.of_forall hseqNonneg)
      have hdiffHeight := le_of_tendsto_of_tendsto hlimDiff
        (show Tendsto (fun _ : ℕ => d.height) atTop (𝓝 d.height) from tendsto_const_nhds)
        (hseq.mono fun _ hm => hm.1)
      have hdiffDecay := le_of_tendsto_of_tendsto hlimDiff hright
        (hseq.mono fun _ hm => hm.2)
      have hfinalP : Pext y = P z := by simpa [z] using hPext z
      have hfinalV : Vext y = V z := by simpa [z] using hVext z
      have hresult : 0 ≤ V z - P z ∧ V z - P z ≤ g y := by
        refine ⟨hdiffNonneg, ?_⟩
        simpa [g, α, β] using hdiffDecay
      rw [hfinalV, hfinalP]
      exact hresult
    · have hFempty : F = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hyQ := hFQ hy
        exact hbt (le_trans (le_of_lt hyQ.2.1) (hFtime y hy))
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hyU
      intro hyT
      let z : continuation d.domain d.bottom := ⟨y, hyU⟩
      have hobs : GeneralReference.compactObstacle dU =
          GeneralReference.compactObstacle d := by
        apply _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
        funext w
        simp [GeneralReference.compactObstacle, dU, hFempty]
      have heq : V z = P z := by
        have hVrep := (GeneralReference.continuationPotential_characterization
          hn p (Or.inr hp) dU V).mpr rfl z
        have hPrep := (GeneralReference.continuationPotential_characterization
          hn p (Or.inr hp) d P).mpr rfl z
        apply EReal.coe_injective
        calc
          (V z : EReal) = GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle dU) z := hVrep
          _ = GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle d) z := by rw [hobs]
          _ = (P z : EReal) := hPrep.symm
      have hnonneg : 0 ≤ g y := by
        dsimp [g]
        positivity
      have hnonneg' : 0 ≤ Vext y - Pext y := by
        have hVe : Vext y = V z := by simpa [z] using hVext z
        have hPe : Pext y = P z := by simpa [z] using hPext z
        rw [hVe, hPe, heq]
        simp
      have hle : Vext y - Pext y ≤ g y := by
        have hVe : Vext y = V z := by simpa [z] using hVext z
        have hPe : Pext y = P z := by simpa [z] using hPext z
        rw [hVe, hPe, heq]
        simpa using hnonneg
      exact ⟨hnonneg', hle⟩
  have hpointAEO := ae_restrict_of_ae_restrict_of_subset hOU hpointAE
  have hAEorder : (fun y => v y - u y) ≤ᵐ[volume.restrict O] g := by
    filter_upwards [hpointAEO, ae_restrict_mem hO.measurableSet] with y hpoint hyO
    have hyU := hOU hyO
    let z : continuation d.domain d.bottom := ⟨y, hyU⟩
    have hpnt := hpoint hyO.2
    have hpnt' : V z - P z ≤ g y := by
      have hVe : Vext y = V z := by simpa [z] using hVext z
      have hPe : Pext y = P z := by simpa [z] using hPext z
      calc
        V z - P z = Vext y - Pext y := by rw [hVe, hPe]
        _ ≤ g y := hpnt.2
    calc
      v y - u y = V z - P z := by rw [hv z, hu z]
      _ ≤ g y := hpnt'
  have hpastP : ∀ z : O, pastEssLiminf O u z = (u z.val : EReal) := by
    intro z
    have hrestrict := (Supersolutions.Comparison.essLiminf_restrict_open U O hO hOU
      u z.val z.property (hOU z.property)).2
    exact hrestrict.trans (hpastU ⟨z.val, hOU z.property⟩)
  have hpastV : ∀ z : O, pastEssLiminf O v z = (v z.val : EReal) := by
    intro z
    have hrestrict := (Supersolutions.Comparison.essLiminf_restrict_open U O hO hOU
      v z.val z.property (hOU z.property)).2
    exact hrestrict.trans (hpastV ⟨z.val, hOU z.property⟩)
  have htransfer := PParabolic.Boundary.Internal.Necessity.removal_past_representative_order
    O hO u v g hAEorder hg hpastP hpastV
  have hzO : z.val ∈ O := ⟨z.property, hz⟩
  have htv := htransfer z.val hzO
  have hrepP := hu z
  have hrepV := hv z
  rw [hrepV, hrepP] at htv
  have htv' : V z ≤ P z + g z.val := by simpa [V, P] using htv
  have hdecay : V z - P z ≤ g z.val :=
    sub_le_iff_le_add.mpr (by linarith [htv'])
  have hVheight : V z ≤ d.height := by simpa [dU] using (hglobV z).2
  have hPnonneg : 0 ≤ P z := (hglobP z).1
  have hheight : V z - P z ≤ d.height := by linarith
  have hnonneg : 0 ≤ V z - P z := sub_nonneg.mpr (hglobOrder z)
  refine ⟨hnonneg, le_min hheight ?_⟩
  simpa [g] using hdecay

/-! Monotonicity and height bounds for the two canonical compact potentials. -/

/-- The compact-potential order and height clause. (manuscript, `thm:removal`) -/
theorem compact_limit_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∀ (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ cylinder d.toReferenceCylinder),
      let dU : GeneralReference.CapacityDatum n := { d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
      ∀ z : continuation d.domain d.bottom,
        0 ≤ GeneralReference.continuationPotential hn p (Or.inr hp) d z ∧
        GeneralReference.continuationPotential hn p (Or.inr hp) d z ≤
          GeneralReference.continuationPotential hn p (Or.inr hp) dU z ∧
        GeneralReference.continuationPotential hn p (Or.inr hp) dU z ≤ d.height := by
  intro d F hF hFQ dU z
  have hP := compact_potential_bounds hn p (Or.inr hp) d z
  have hV := compact_potential_bounds hn p (Or.inr hp) dU z
  have hPV := compact_union_order hn p (Or.inr hp) d F hF hFQ z
  exact ⟨hP.1, hPV, hV.2⟩

private theorem outer_value_union_mono {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p}
    {d : GeneralReference.CapacityDatum n} {F V : Set (Space n × ℝ)}
    {A : OuterObstacleData d.domain d.bottom d.compactSet V d.height}
    {B : OuterObstacleData d.domain d.bottom F V d.height}
    (R : RieszVagueData hn p hp d F V A B) (m : ℕ)
    (z : continuation d.domain d.bottom) :
    R.outerValue .retained m z.val ≤ R.outerValue .union m z.val := by
  have hdatum := outer_unionDatum_eq R m
  have hmono := obstacle_balayage_mono (p := p) (R.outerDatum .retained m)
    (R.outerDatum .union m) (fun y => by
      have hw := congrArg (fun ψ => ψ.function) hdatum
      have hfun := congrFun hw y
      change max ((R.outerDatum .retained m).function y)
        ((R.outerDatum .added m).function y) =
          (R.outerDatum .union m).function y at hfun
      rw [← hfun]
      exact le_max_left _ _) z
  have hret := R.outerRep .retained m z
  have hun := R.outerRep .union m z
  apply EReal.coe_le_coe_iff.mp
  calc
    (R.outerValue .retained m z.val : EReal) =
        GeneralReference.balayage p d.domain d.bottom
          (R.outerDatum .retained m) z := hret
    _ ≤ GeneralReference.balayage p d.domain d.bottom
          (R.outerDatum .union m) z := hmono
    _ = (R.outerValue .union m z.val : EReal) := hun.symm

/-! The finite-horizon slice passage is kept separate from the pointwise
canonical-representative transfer so each limit step can be checked alone. -/

set_option linter.style.haveILetI false
/-- The finite-horizon integrability and mass clause. Fubini gives one full time set, and nonnegative Fatou passes the paired collar-slice bounds to the compact potentials. (manuscript, `thm:removal`) -/
theorem compact_limit_slices {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∀ (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      ∀ T : ℝ, d.bottom < T →
      ∀ᵐ t ∂volume.comap
        (Subtype.val : {t : ℝ // t ∈ Ioo d.bottom T} → ℝ),
        let dF : GeneralReference.CapacityDatum n :=
          { d with compactSet := F, isCompact := hF, subset := hFQ }
        let dU : GeneralReference.CapacityDatum n := { d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
        let P := GeneralReference.continuationPotential hn p (Or.inr hp) d
        let V := GeneralReference.continuationPotential hn p (Or.inr hp) dU
        let w := fun x : d.domain.carrier =>
          V ⟨(x.val, t.val), x.property, t.property.1⟩ -
          P ⟨(x.val, t.val), x.property, t.property.1⟩
        Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
        (∫ x, w x ∂volume.comap (Subtype.val : d.domain.carrier → Space n)) ≤
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal := by
  classical
  intro d F hF hFQ tstar hFtime T hT
  let dF : GeneralReference.CapacityDatum n :=
    { d with compactSet := F, isCompact := hF, subset := hFQ }
  let dU : GeneralReference.CapacityDatum n := { d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
  let P := GeneralReference.continuationPotential hn p (Or.inr hp) d
  let V := GeneralReference.continuationPotential hn p (Or.inr hp) dU
  obtain ⟨C, hC, happ⟩ := compact_limit_outer_approximation hn p hp
  obtain ⟨A, B, eta, htime, hetaAnti, hetaT, hM, hcollars⟩ :=
    happ d F hF hFQ tstar hFtime
  obtain ⟨M⟩ := hM
  let R := M.rieszVague
  have hlimitRet : R.limitDatum .retained = d := by
    apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
    · exact R.limitDomain .retained
    · exact R.limitBottom .retained
    · exact R.limitTop .retained
    · exact R.limitHeight .retained
    · simpa [R, outerPotentialSet] using R.limitCompactSet .retained
  have hlimitAdd : R.limitDatum .added = dF := by
    apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
    · exact R.limitDomain .added
    · exact R.limitBottom .added
    · exact R.limitTop .added
    · exact R.limitHeight .added
    · simpa [R, dF, outerPotentialSet] using R.limitCompactSet .added
  have hlimitUnion : R.limitDatum .union = dU := by
    apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
    · exact R.limitDomain .union
    · exact R.limitBottom .union
    · exact R.limitTop .union
    · exact R.limitHeight .union
    · simpa [R, dU, outerPotentialSet] using R.limitCompactSet .union
  have hcap : Tendsto
      (fun m => GeneralReference.parabolicCapacity hn p (Or.inr hp)
        (R.collarDatum .added m)) atTop
      (𝓝 (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF)) := by
    have hc := M.collarCapacity_tendsto .added
    change Tendsto (fun m => GeneralReference.parabolicCapacity hn p (Or.inr hp)
      (R.collarDatum .added m)) atTop
      (𝓝 (GeneralReference.parabolicCapacity hn p (Or.inr hp)
        (R.limitDatum .added))) at hc
    rw [hlimitAdd] at hc
    exact hc
  have hcapFinite :
      GeneralReference.parabolicCapacity hn p (Or.inr hp) dF < ⊤ := by
    simpa [R, hlimitAdd] using M.limitCapacity_finite .added
  let U := continuation d.domain d.bottom
  let μ : Measure (Space n) := volume.restrict d.domain.carrier
  let ν : Measure ℝ := volume.restrict (Ioo d.bottom T)
  letI c8CompactSliceFiniteMeasure : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr d.domain.geometry.2.2.1.measure_lt_top.ne
  have hCylinderSubset : spaceTimeCylinder d.domain.carrier d.bottom T ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, ht.1⟩
  have hmeasure :
      Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom T = μ.prod ν := by
    rfl
  have hμU :
      Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom T ≤
        volume.restrict U := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hCylinderSubset le_rfl
  have hconvProd : ∀ᵐ y ∂Equation.LocalEnergy.Weak.cylinderMeasure
      d.domain.carrier d.bottom T,
      Tendsto (fun m => (R.outerValue .retained m y : EReal)) atTop
          (𝓝 (R.limitValue .retained y)) ∧
        Tendsto (fun m => (R.outerValue .union m y : EReal)) atTop
          (𝓝 (R.limitValue .union y)) := by
    exact ae_mono hμU ((R.outerAELimit .retained).and (R.outerAELimit .union))
  have hconvSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      Tendsto (fun m => (R.outerValue .retained m (x, t) : EReal)) atTop
          (𝓝 (R.limitValue .retained (x, t))) ∧
        Tendsto (fun m => (R.outerValue .union m (x, t) : EReal)) atTop
          (𝓝 (R.limitValue .union (x, t))) := by
    simpa only [hmeasure] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hconvProd)
  have hsourceSlice (m : ℕ) : ∀ᵐ t ∂ν,
      ∃ f : Space n → ℝ,
        Integrable f μ ∧
        (∫ x, f x ∂μ) ≤
          (GeneralReference.parabolicCapacity hn p (Or.inr hp)
            (R.collarDatum .added m)).toReal ∧
        ∀ x ∈ d.domain.carrier, d.bottom < t →
          f x = R.outerValue .union m (x, t) - R.outerValue .retained m (x, t) := by
    obtain ⟨ψm, φm, hψfun, hφfun, Uψ, Uχ, hrep, hpoint, hslice⟩ := hcollars m
    have hψdat : ψm = R.outerDatum .retained m := by
      apply _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
      calc
        ψm.function = A.obstacle m := hψfun
        _ = (R.outerDatum .retained m).function := by
          rw [R.outerDatum_function]
          rfl
    have hφdat : φm = R.outerDatum .added m := by
      apply _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
      calc
        φm.function = B.obstacle m := hφfun
        _ = (R.outerDatum .added m).function := by
          rw [R.outerDatum_function]
          rfl
    have hχdat : GeneralReference.maxObstacle ψm φm = R.outerDatum .union m := by
      rw [hψdat, hφdat]
      exact outer_unionDatum_eq R m
    let d_m : GeneralReference.CapacityDatum n :=
      { toReferenceCylinder := d.toReferenceCylinder
        height := d.height
        compactSet := B.collars m
        height_pos := d.height_pos
        isCompact := (B.properties m).2.2.2.2.1
        subset := by
          intro z hz
          have hzN : z ∈ B.support := by
            have hcoll : B.collars m ⊆ B.support :=
              ((B.properties m).2.2.2.1).subset.trans (B.properties m).2.2.1
            exact hcoll hz
          exact B.support_subset hzN }
    have hdm : d_m = R.collarDatum .added m := by
      apply _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
      · exact (R.collarDomain .added m).symm
      · exact (R.collarBottom .added m).symm
      · exact (R.collarTop .added m).symm
      · exact (R.collarHeight .added m).symm
      · simpa [R, outerPotentialCollar] using (R.collarCompactSet .added m).symm
    have hsliceT := hslice T hT
    filter_upwards [hsliceT] with t ht
    let f : Space n → ℝ := fun x => Uχ (x, t) - Uψ (x, t)
    have hmass' : (∫ x in d.domain.carrier, Uχ (x, t) - Uψ (x, t)) ≤
        (GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (R.collarDatum .added m)).toReal := by
      simpa [d_m, hdm] using ht.2
    refine ⟨f, ?_, ?_, ?_⟩
    · simpa [f, μ] using ht.1
    · simpa [f, μ] using hmass'
    · intro x hx hbt
      let z : continuation d.domain d.bottom := ⟨(x, t), hx, hbt⟩
      have hUψ : Uψ (x, t) = R.outerValue .retained m (x, t) := by
        apply EReal.coe_injective
        calc
          (Uψ (x, t) : EReal) = GeneralReference.balayage p d.domain d.bottom ψm z :=
            (hrep z).1
          _ = GeneralReference.balayage p d.domain d.bottom
              (R.outerDatum .retained m) z := by rw [hψdat]
          _ = (R.outerValue .retained m (x, t) : EReal) :=
            (R.outerRep .retained m z).symm
      have hUχ : Uχ (x, t) = R.outerValue .union m (x, t) := by
        apply EReal.coe_injective
        calc
          (Uχ (x, t) : EReal) = GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.maxObstacle ψm φm) z := (hrep z).2
          _ = GeneralReference.balayage p d.domain d.bottom
              (R.outerDatum .union m) z := by rw [hχdat]
          _ = (R.outerValue .union m (x, t) : EReal) :=
            (R.outerRep .union m z).symm
      simp [f, hUχ, hUψ]
  have hsourceAll : ∀ᵐ t ∂ν, ∀ m, ∃ f : Space n → ℝ,
      Integrable f μ ∧
      (∫ x, f x ∂μ) ≤
        (GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (R.collarDatum .added m)).toReal ∧
      ∀ x ∈ d.domain.carrier, d.bottom < t →
        f x = R.outerValue .union m (x, t) - R.outerValue .retained m (x, t) :=
    ae_all_iff.mpr hsourceSlice
  have hglobal : ∀ z : continuation d.domain d.bottom,
      0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ d.height := by
    simpa [dU, P, V] using compact_limit_bounds hn p hp d F hF hFQ
  have htimeMem : ∀ᵐ t ∂ν, t ∈ Ioo d.bottom T := ae_restrict_mem measurableSet_Ioo
  have hresult : ∀ᵐ t ∂ν, ∀ ht : t ∈ Ioo d.bottom T,
      let w := fun x : d.domain.carrier =>
        V ⟨(x.val, t), x.property, ht.1⟩ - P ⟨(x.val, t), x.property, ht.1⟩
      Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
      (∫ x, w x ∂volume.comap (Subtype.val : d.domain.carrier → Space n)) ≤
        (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal := by
    filter_upwards [hsourceAll, hconvSections, htimeMem] with t hsrc hconv ht
    intro ht'
    have hbt : d.bottom < t := ht'.1
    let w : Space n → ℝ := fun x =>
      if hx : x ∈ d.domain.carrier then
        V ⟨(x, t), hx, hbt⟩ - P ⟨(x, t), hx, hbt⟩ else 0
    have houterInt (m : ℕ) :
        Integrable (fun x => R.outerValue .union m (x, t) -
          R.outerValue .retained m (x, t)) μ := by
      obtain ⟨f, hfi, _, heq⟩ := hsrc m
      apply hfi.congr
      filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
      exact heq x hx hbt
    have houterNonneg (m : ℕ) :
        0 ≤ᵐ[μ] fun x => R.outerValue .union m (x, t) -
          R.outerValue .retained m (x, t) := by
      filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
      exact sub_nonneg.mpr (outer_value_union_mono R m ⟨(x,t), hx, hbt⟩)
    have houterMeas (m : ℕ) : AEMeasurable
        (fun x => ENNReal.ofReal (R.outerValue .union m (x, t) -
          R.outerValue .retained m (x, t))) μ :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (houterInt m).aestronglyMeasurable.aemeasurable
    have hconvDiff : ∀ᵐ x ∂μ,
        Tendsto (fun m => R.outerValue .union m (x, t) -
          R.outerValue .retained m (x, t)) atTop (𝓝 (w x)) := by
      filter_upwards [hconv,
        ae_restrict_mem d.domain.geometry.1.measurableSet] with x hcx hxD
      let z : continuation d.domain d.bottom := ⟨(x, t), hxD, hbt⟩
      have hPval : R.limitValue .retained (x,t) = P z := by
        have h := outer_limit_value_eq_potential R .retained d rfl rfl hlimitRet z
        simpa [P] using h
      have hVval : R.limitValue .union (x,t) = V z := by
        have h := outer_limit_value_eq_potential R .union dU rfl rfl hlimitUnion z
        simpa [V] using h
      have hPseq : Tendsto (fun m => R.outerValue .retained m (x,t)) atTop (𝓝 (P z)) := by
        have h := EReal.tendsto_coe.mp hcx.1
        simpa only [hPval] using h
      have hVseq : Tendsto (fun m => R.outerValue .union m (x,t)) atTop (𝓝 (V z)) := by
        have h := EReal.tendsto_coe.mp hcx.2
        simpa only [hVval] using h
      have hdiff := hVseq.sub hPseq
      simpa [w, z, hxD] using hdiff
    let fseq : ℕ → Space n → ℝ≥0∞ := fun m x =>
      ENNReal.ofReal (R.outerValue .union m (x,t) -
        R.outerValue .retained m (x,t))
    have hmeas : ∀ m, AEMeasurable (fseq m) μ := by
      intro m
      exact houterMeas m
    have hconvENN : ∀ᵐ x ∂μ,
        Tendsto (fun m => fseq m x) atTop (𝓝 (ENNReal.ofReal (w x))) := by
      filter_upwards [hconvDiff] with x hx
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
    have hFatou := lintegral_liminf_le' (μ := μ) (u := atTop) hmeas
    have hlimCap : Filter.liminf
        (fun m => GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (R.collarDatum .added m)) atTop =
        GeneralReference.parabolicCapacity hn p (Or.inr hp) dF := hcap.liminf_eq
    have hmassENN (m : ℕ) :
        (∫⁻ x, fseq m x ∂μ) ≤
          GeneralReference.parabolicCapacity hn p (Or.inr hp)
            (R.collarDatum .added m) := by
      obtain ⟨f, hfi, hmass, heq⟩ := hsrc m
      have hnonneg : 0 ≤ᵐ[μ] f := by
        filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
        rw [heq x hx hbt]
        exact sub_nonneg.mpr (outer_value_union_mono R m ⟨(x,t), hx, hbt⟩)
      have hlinEq := integral_eq_lintegral_of_nonneg_ae hnonneg hfi.aestronglyMeasurable
      have hfiFin := hfi.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_enorm] at hfiFin
      have hlinFin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ :=
        (lintegral_ofReal_le_lintegral_enorm f).trans_lt hfiFin
      have hcapm : GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (R.collarDatum .added m) < ⊤ := M.collarCapacity_finite .added m
      have hsourceLin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
          GeneralReference.parabolicCapacity hn p (Or.inr hp)
            (R.collarDatum .added m) := by
        calc
          _ = ENNReal.ofReal (∫ x, f x ∂μ) := by
            calc
              _ = ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) :=
                ENNReal.ofReal_toReal hlinFin.ne |>.symm
              _ = _ := by
                rw [← hlinEq]
          _ ≤ ENNReal.ofReal ((GeneralReference.parabolicCapacity hn p (Or.inr hp)
              (R.collarDatum .added m)).toReal) := ENNReal.ofReal_le_ofReal hmass
          _ = _ := ENNReal.ofReal_toReal hcapm.ne
      have heqLin : (∫⁻ x, fseq m x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
        rw [heq x hx hbt]
      rw [heqLin]
      exact hsourceLin
    have hlinW : (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ≤
        GeneralReference.parabolicCapacity hn p (Or.inr hp) dF := by
      calc
        _ = ∫⁻ x, Filter.liminf (fun m => fseq m x) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hconvENN] with x hlim
          exact hlim.liminf_eq.symm
        _ ≤ Filter.liminf (fun m => ∫⁻ x, fseq m x ∂μ) atTop := hFatou
        _ ≤ Filter.liminf
            (fun m => GeneralReference.parabolicCapacity hn p (Or.inr hp)
              (R.collarDatum .added m)) atTop :=
              Filter.liminf_le_liminf (Filter.Eventually.of_forall hmassENN)
        _ = GeneralReference.parabolicCapacity hn p (Or.inr hp) dF := hlimCap
    have hnonnegW : 0 ≤ᵐ[μ] w := by
      filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
      simpa [w, hx] using
        (sub_nonneg.mpr (hglobal ⟨(x,t), hx, hbt⟩ |>.2.1))
    have hboundW : ∀ᵐ x ∂μ, ‖w x‖ ≤ d.height := by
      filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet,
        hnonnegW] with x hx hnonneg
      have hV := hglobal ⟨(x,t), hx, hbt⟩
      have hwEq : w x = V ⟨(x,t), hx, hbt⟩ - P ⟨(x,t), hx, hbt⟩ := by
        simp [w, hx]
      have hw : w x ≤ d.height := by
        rw [hwEq]
        linarith [hV.1, hV.2.2]
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hw
    have hmeasW : AEStronglyMeasurable w μ := by
      exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun m => (houterInt m).aestronglyMeasurable) hconvDiff
    have hwInt : Integrable w μ := Integrable.of_bound hmeasW d.height hboundW
    have hrealW : (∫ x, w x ∂μ) ≤
        (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal := by
      have hrealEq := integral_eq_lintegral_of_nonneg_ae hnonnegW hmeasW
      rw [hrealEq]
      exact ENNReal.toReal_mono hcapFinite.ne hlinW
    have hsubInt : Integrable (fun x : d.domain.carrier => w x.val)
        (volume.comap (Subtype.val : d.domain.carrier → Space n)) := by
      have hOn : IntegrableOn w d.domain.carrier volume := by
        simpa [IntegrableOn, μ] using hwInt
      exact (integrableOn_iff_comap_subtypeVal d.domain.geometry.1.measurableSet).mp hOn
    have hsubEq : (fun x : d.domain.carrier => w x.val) =ᵐ[
        volume.comap (Subtype.val : d.domain.carrier → Space n)]
          (fun x => V ⟨(x.val,t), x.property, hbt⟩ - P ⟨(x.val,t), x.property, hbt⟩) := by
      filter_upwards [] with x
      simp [w, x.property]
    have hsubInt' := hsubInt.congr hsubEq
    have hsubIntegral :
        (∫ x : d.domain.carrier,
          V ⟨(x.val,t), x.property, hbt⟩ - P ⟨(x.val,t), x.property, hbt⟩
          ∂volume.comap (Subtype.val : d.domain.carrier → Space n)) =
        ∫ x, w x ∂μ := by
      rw [integral_congr_ae hsubEq.symm]
      simpa [μ] using (integral_subtype_comap d.domain.geometry.1.measurableSet w)
    refine ⟨?_, ?_⟩
    · simpa only [hsubEq] using hsubInt'
    · rw [hsubIntegral]
      exact hrealW
  have hresultSubtype := (ae_restrict_iff_subtype measurableSet_Ioo).mp hresult
  filter_upwards [hresultSubtype] with t ht
  exact ht t.property
set_option linter.style.haveILetI true

/-- The compact-potential union estimate combines the fixed-constant every-point decay, global potential bounds, and finite-horizon slice estimate. (manuscript, `thm:removal`) -/
theorem compact_limit {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ GeneralReference.cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      let dF : GeneralReference.CapacityDatum n :=
        { d with compactSet := F, isCompact := hF, subset := hFQ }
      let dU : GeneralReference.CapacityDatum n := { d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
      let P := GeneralReference.continuationPotential hn p (Or.inr hp) d
      let V := GeneralReference.continuationPotential hn p (Or.inr hp) dU
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ d.height) ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom, tstar < z.val.2 →
        0 ≤ V z - P z ∧
        V z - P z ≤ min d.height
          (C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
      ∀ T : ℝ, d.bottom < T →
        ∀ᵐ t ∂volume.comap
          (Subtype.val : {t : ℝ // t ∈ Ioo d.bottom T} → ℝ),
          let w := fun x : d.domain.carrier =>
            V ⟨(x.val, t.val), x.property, t.property.1⟩ -
            P ⟨(x.val, t.val), x.property, t.property.1⟩
          Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
          (∫ x, w x ∂volume.comap (Subtype.val : d.domain.carrier → Space n)) ≤
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal := by
  obtain ⟨C, hC, hpoint⟩ := compact_limit_pointwise hn p hp
  refine ⟨C, hC, ?_⟩
  intro d F hF hFQ tstar hFtime dF dU P V
  refine ⟨?_, ?_, ?_⟩
  · simpa [dU, P, V] using compact_limit_bounds hn p hp d F hF hFQ
  · simpa [dF, dU, P, V] using hpoint d F hF hFQ tstar hFtime
  · exact compact_limit_slices hn p hp d F hF hFQ tstar hFtime

end ExistsPotentialUnionSubLe
end PParabolic.Internal.TierC
