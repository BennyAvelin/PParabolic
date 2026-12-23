/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.UpperComparison
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterObstacles
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterPotentialLimit
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.BallIndicatorApproximation
public import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization

/-! Mixed compact-obstacle limits with an inserted time slice. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private theorem clip_add_ge {a δ : ℝ} (hδ : 0 < δ)
    (w : EReal) (hw : ((a - δ : ℝ) : EReal) < w) :
    (a : EReal) ≤ min w (a : EReal) + (δ : EReal) := by
  by_cases haw : (a : EReal) ≤ w
  · rw [min_eq_right haw]
    exact le_add_of_nonneg_right (EReal.coe_le_coe_iff.mpr hδ.le)
  · have hwa : w ≤ (a : EReal) := le_of_not_ge haw
    rw [min_eq_left hwa]
    have htop : w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) hwa
    have hbot : w ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (a - δ)).trans hw)
    have hcoe : (w.toReal : EReal) = w := EReal.coe_toReal htop hbot
    have hclose : a - δ < w.toReal := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hcoe]
      exact hw
    have hreal : a ≤ w.toReal + δ := by linarith
    have hrealCast : (a : EReal) ≤ ((w.toReal + δ : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr hreal
    calc
      (a : EReal) ≤ ((w.toReal + δ : ℝ) : EReal) := hrealCast
      _ = w + (δ : EReal) := by rw [EReal.coe_add, hcoe]

private theorem ereal_le_of_forall_pos_add {x y : EReal}
    (hxbot : x ≠ ⊥) (hytop : y ≠ ⊤) (hybot : y ≠ ⊥)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ y + (δ : EReal)) : x ≤ y := by
  have hycoe : (y.toReal : EReal) = y := EReal.coe_toReal hytop hybot
  have hsumTop : y + (1 : EReal) ≠ ⊤ :=
    EReal.add_ne_top hytop (EReal.coe_ne_top 1)
  have hxTop : x ≠ ⊤ := ne_top_of_le_ne_top hsumTop (h 1 one_pos)
  have hxcoe : (x.toReal : EReal) = x := EReal.coe_toReal hxTop hxbot
  have hreal : x.toReal ≤ y.toReal := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hE : (x.toReal : EReal) ≤ ((y.toReal + δ : ℝ) : EReal) := by
      calc
        (x.toReal : EReal) = x := hxcoe
        _ ≤ y + (δ : EReal) := h δ hδ
        _ = ((y.toReal + δ : ℝ) : EReal) := by rw [EReal.coe_add, hycoe]
    exact EReal.coe_le_coe_iff.mp hE
  rw [← hxcoe, ← hycoe]
  exact EReal.coe_le_coe_iff.mpr hreal

private def mixedObstacleDatum {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (hψa : ∀ z, ψ.function z ≤ a)
    (S : Set (Space n × ℝ)) (hScompact : IsCompact S)
    (hSΩ : S ⊆ GeneralReference.continuation D b) :
    GeneralReference.ObstacleDatum D b := by
  classical
  let K : Set (Space n × ℝ) := tsupport ψ.function ∪ S
  let f : Space n × ℝ → ℝ := fun z =>
    max (ψ.function z) (a * S.indicator (fun _ => (1 : ℝ)) z)
  have hKcompact : IsCompact K := ψ.compactSupport.union hScompact
  have hsupport : Function.support f ⊆ K := by
    intro z hz
    by_contra hzK
    have hzψ : ψ.function z = 0 := by
      by_contra hne
      have hmem : z ∈ Function.support ψ.function := by
        simpa [Function.mem_support] using hne
      exact hzK (Or.inl (subset_closure hmem))
    have hzS : z ∉ S := by
      intro hmem
      exact hzK (Or.inr hmem)
    have hzslice : S.indicator (fun _ : Space n × ℝ => (1 : ℝ)) z = 0 :=
      Set.indicator_of_notMem hzS _
    simp [f, hzψ, hzslice] at hz
  have htsupport : tsupport f ⊆ K := by
    change closure (Function.support f) ⊆ K
    exact closure_minimal hsupport hKcompact.isClosed
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro z
    apply le_max_of_le_left
    exact ψ.nonneg z
  · refine ⟨a, ?_⟩
    rintro y ⟨z, rfl⟩
    have hslice : a * S.indicator (fun _ : Space n × ℝ => (1 : ℝ)) z ≤ a := by
      have ha0 : 0 ≤ a := (ψ.nonneg z).trans (hψa z)
      by_cases hz : z ∈ S <;> simp [hz, ha0]
    exact max_le (hψa z) hslice
  · exact HasCompactSupport.of_support_subset_isCompact hKcompact hsupport
  · intro z hz
    rcases htsupport hz with hz | hz
    · exact ψ.support_subset hz
    · exact hSΩ hz

private theorem mixed_obstacle_tsupport_subset {n : ℕ}
    (a : ℝ) (ψ : Space n × ℝ → ℝ) (M S : Set (Space n × ℝ))
    (hMcompact : IsCompact M) (hScompact : IsCompact S)
    (hψsupport : tsupport ψ ⊆ M) :
    tsupport (fun z => max (ψ z) (a * S.indicator (fun _ => (1 : ℝ)) z)) ⊆ M ∪ S := by
  have hKclosed : IsClosed (M ∪ S) := (hMcompact.union hScompact).isClosed
  have hsupport : Function.support
      (fun z => max (ψ z) (a * S.indicator (fun _ => (1 : ℝ)) z)) ⊆ M ∪ S := by
    intro z hz
    by_contra hzK
    have hzψ : ψ z = 0 := by
      by_contra hne
      have hmem : z ∈ Function.support ψ := (Function.mem_support).mpr hne
      have hmemTs : z ∈ tsupport ψ := (subset_tsupport (f := ψ)) hmem
      exact hzK (Or.inl (hψsupport hmemTs))
    have hzS : z ∉ S := fun hmem => hzK (Or.inr hmem)
    have hzslice : S.indicator (fun _ : Space n × ℝ => (1 : ℝ)) z = 0 :=
      Set.indicator_of_notMem hzS _
    simp [hzψ, hzslice] at hz
  change closure (Function.support
    (fun z => max (ψ z) (a * S.indicator (fun _ => (1 : ℝ)) z))) ⊆ M ∪ S
  exact closure_minimal hsupport hKclosed

private theorem pointwise_reduction_mono {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (f g : Space n × ℝ → ℝ)
    (hfg : ∀ z, f z ≤ g z) (z : Space n × ℝ) :
    Supersolutions.Comparison.pointwiseReduction p U f z ≤
      Supersolutions.Comparison.pointwiseReduction p U g z := by
  change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U f, v.val z) ≤ _
  apply le_iInf
  intro v
  have hv : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p U f := by
    refine ⟨v.property.1, ?_⟩
    intro y hy
    exact ⟨(v.property.2 y hy).1,
      (EReal.coe_le_coe_iff.mpr (hfg y)).trans (v.property.2 y hy).2⟩
  exact iInf_le_of_le ⟨v.val, hv⟩ le_rfl

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
for a fixed retained outer-obstacle family, the potentials after adding the
fixed slice have the canonical compact-union potential as their regularized
and almost-everywhere limit. -/
theorem mixed_outer_limit_of_outer {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (T : ℝ)
    (hT : T ∈ Ioo d.bottom d.top)
    (x₀ : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ⊆
      d.domain.carrier)
    (A : OuterObstacleData d.domain d.bottom d.compactSet
      (GeneralReference.cylinder d.toReferenceCylinder) d.height)
    (hAstrict : A.support ⊆ {z | z.2 < T}) :
    let F : Set (Space n) :=
      HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
    let S : Set (Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
    let V : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
    let Ω : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
    ∃ (B : OuterObstacleData d.domain d.bottom S V d.height)
      (ξ : ℕ → Space n × ℝ → ℝ)
      (outerDatum : OuterPotentialFamily → ℕ →
        GeneralReference.ObstacleDatum d.domain d.bottom)
      (outerValue : OuterPotentialFamily → ℕ → Space n × ℝ → ℝ)
      (limitDatum : OuterPotentialFamily → GeneralReference.CapacityDatum n)
      (limitValue : OuterPotentialFamily → Space n × ℝ → ℝ)
      (mixedDatum : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
      (mixedValue : ℕ → Space n × ℝ → ℝ),
      (∀ c m, (outerDatum c m).function =
        outerPotentialFunction A.obstacle B.obstacle ξ c m) ∧
      (∀ c m, ∀ z : GeneralReference.continuation d.domain d.bottom,
        outerValue c m z.val =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (outerDatum c m) z) ∧
      (∀ m z, (mixedDatum m).function z =
        max (A.obstacle m z)
          (d.height * S.indicator (fun _ => (1 : ℝ)) z)) ∧
      (∀ m, tsupport (mixedDatum m).function ⊆ A.support ∪ S) ∧
      (∀ m, IsSuperparabolic p Ω (fun z => (mixedValue m z : EReal))) ∧
      (∀ (m : ℕ) (z : GeneralReference.continuation d.domain d.bottom),
        mixedValue m z.val =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (mixedDatum m) z) ∧
      (∀ m z, z ∈ Ω → z.2 ≤ T → mixedValue m z = outerValue .retained m z) ∧
      (∀ m, ∃ (g : FunctionSpaces.ValueLp d.domain.carrier)
          (q : Space n × ℝ → ℝ),
        (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          PParabolic.FunctionSpaces.heightReplacedSlice d.domain (outerValue .retained m) T d.height F ∧
        IsPParabolic p (d.domain.carrier ×ˢ Ioi T) q ∧
        (∀ t (ht : T < t),
          (fun x => q (x,t)) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T
              ⟨t - T, sub_nonneg.mpr ht.le⟩ g) ∧
        EqOn (mixedValue m) q (d.domain.carrier ×ˢ Ioi T)) ∧
      (limitDatum .union).domain = d.domain ∧
      (limitDatum .union).bottom = d.bottom ∧
      (limitDatum .union).top = d.top ∧
      (limitDatum .union).height = d.height ∧
      (limitDatum .union).compactSet = d.compactSet ∪ S ∧
      (fun z : GeneralReference.continuation (limitDatum .union).domain
          (limitDatum .union).bottom => limitValue .union z.val) =
        GeneralReference.continuationPotential hn p hp (limitDatum .union) ∧
      (∀ z ∈ Ω,
        Analysis.Comparison.lowerRegularization Ω
          (fun y => ⨅ m, (mixedValue m y : EReal)) z =
            (limitValue .union z : EReal)) ∧
      ∀ᵐ z ∂volume.restrict Ω,
        Tendsto (fun m => (mixedValue m z : EReal)) atTop
          (𝓝 (limitValue .union z : EReal)) := by
  classical
  let F : Set (Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
  let S : Set (Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
  let V : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  have hTbottom : d.bottom < T := hT.1
  have hTtop : T < d.top := hT.2
  have hVopen : IsOpen V := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hVΩ : V ⊆ Ω := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hz.1, hz.2.1⟩
  have hKV : d.compactSet ⊆ V := by
    simpa [V] using d.subset
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (HilbertVec.ofVec x₀) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  have hScompact : IsCompact S := hFcompact.prod isCompact_singleton
  have hFD : F ⊆ d.domain.carrier := by
    simpa [F] using hF
  have hSV : S ⊆ V := by
    rintro z ⟨hx, ht⟩
    have htT : z.2 = T := by simpa using ht
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top
    refine ⟨hFD hx, ?_⟩
    rw [htT]
    exact ⟨hTbottom, hTtop⟩

  obtain ⟨φ, F_m, N₁, hN₁compact, hN₁V, hN₁Ω, hBprops,
      hBnested, hBintersection, hBsandwich, hBanti, hBnear, hBlimit⟩ :=
    outer_obstacles d.domain d.bottom S V hScompact hSV hVopen
      hVΩ d.height d.height_pos
  let B : OuterObstacleData d.domain d.bottom S V d.height :=
    { obstacle := φ
      collars := F_m
      support := N₁
      support_compact := hN₁compact
      support_subset := hN₁V
      support_continuation := hN₁Ω
      properties := hBprops
      nested := hBnested
      intersection := hBintersection
      sandwich := hBsandwich
      antitone := hBanti
      eventually_subset_open := hBnear
      pointwise_limit := hBlimit }

  have hC8 := outer_potential_limit hn p hp d S V hScompact hVopen
    (by rfl) hKV hSV A B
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

  have hOuterDatumRetained (m : ℕ) :
      (outerDatum .retained m).function = A.obstacle m := by
    simpa [outerPotentialFunction] using hOuterDatumFunction .retained m
  have hOuterDatumUnion (m : ℕ) :
      (outerDatum .union m).function = ξ m := by
    simpa [outerPotentialFunction] using hOuterDatumFunction .union m
  have hOldBound (m : ℕ) (z : Space n × ℝ) :
      (outerDatum .retained m).function z ≤ d.height := by
    rw [hOuterDatumRetained m]
    exact (A.properties m).2.2.2.2.2.2 z |>.2
  have hOldT (m : ℕ) {z : Space n × ℝ}
      (hz : z ∈ tsupport (A.obstacle m)) : z.2 < T := by
    exact hAstrict ((A.properties m).2.2.1 hz)
  have hOldContinuous (m : ℕ) :
      Continuous (outerDatum .retained m).function := by
    rw [hOuterDatumRetained m]
    exact (A.properties m).1

  let mixedDatum : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom :=
    fun m => mixedObstacleDatum d.domain d.bottom d.height
      (outerDatum .retained m) (hOldBound m) S hScompact (hSV.trans hVΩ)
  have hMixedDatumFunction (m : ℕ) (z : Space n × ℝ) :
      (mixedDatum m).function z =
        max (A.obstacle m z)
          (d.height * S.indicator (fun _ => (1 : ℝ)) z) := by
    simp [mixedDatum, mixedObstacleDatum, hOuterDatumRetained]
  have hMixedFnEq (m : ℕ) : (mixedDatum m).function =
      fun z => max (A.obstacle m z)
        (d.height * S.indicator (fun _ => (1 : ℝ)) z) := by
    funext z
    exact hMixedDatumFunction m z
  have hMixedSupport (m : ℕ) :
      tsupport (mixedDatum m).function ⊆ A.support ∪ S := by
    rw [hMixedFnEq m]
    exact mixed_obstacle_tsupport_subset d.height (A.obstacle m) A.support S
      A.support_compact hScompact (A.properties m).2.2.1

  have hUpperChoices : ∀ m : ℕ,
      ∃ (v : Space n × ℝ → ℝ) (g : FunctionSpaces.ValueLp d.domain.carrier)
        (Vg q Ureal : Space n × ℝ → ℝ),
        (∀ z : GeneralReference.continuation d.domain d.bottom,
          v z.val = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (outerDatum .retained m) z) ∧
        ContinuousOn v Ω ∧
        (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ d.height) ∧
        (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          PParabolic.FunctionSpaces.heightReplacedSlice d.domain v T d.height F ∧
        AEStronglyMeasurable Vg (volume.restrict (d.domain.carrier ×ˢ Ioi T)) ∧
        IsPParabolic p (d.domain.carrier ×ˢ Ioi T) q ∧
        q =ᵐ[volume.restrict (d.domain.carrier ×ˢ Ioi T)] Vg ∧
        (∀ z ∈ d.domain.carrier ×ˢ Ioi T, 0 ≤ q z ∧ q z ≤ d.height) ∧
        (∀ t (ht : T < t),
          (fun x => q (x,t)) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T ⟨t - T, sub_nonneg.mpr ht.le⟩ g) ∧
        (Ureal = fun z => if T < z.2 then q z else v z) ∧
        IsSuperparabolic p Ω (fun z => (Ureal z : EReal)) ∧
        Ureal =ᵐ[volume.restrict Ω]
          (fun z => if T < z.2 then Vg z else v z) ∧
        (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ d.height) ∧
        (∀ c (_hc : T < c) (z : spaceTimeCylinder d.domain.carrier d.bottom c),
          (Ureal z.val : EReal) = essLiminf (d.domain.carrier ×ˢ Ioo d.bottom c)
            (fun y => if T < y.2 then Vg y else v y) z) ∧
        (∀ w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω
            (mixedDatum m).function,
          ∀ z ∈ Ω, (Ureal z : EReal) ≤ w z) ∧
        (∀ z ∈ Ω,
          (Ureal z : EReal) ≤
            Analysis.Comparison.lowerRegularization Ω
              (fun y => ⨅ w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω
                (mixedDatum m).function, w y) z) ∧
        ∀ z ∈ Ω,
          Analysis.Comparison.lowerRegularization Ω
            (Supersolutions.Comparison.pointwiseReduction p Ω
              (mixedDatum m).function) z ≤ (Ureal z : EReal) := by
    intro m
    have hmixedBound : ∀ z, (outerDatum .retained m).function z ≤ d.height :=
      hOldBound m
    have hmixedT : ∀ z ∈ tsupport (outerDatum .retained m).function, z.2 < T := by
      intro z hz
      rw [hOuterDatumRetained m] at hz
      exact hOldT m hz
    have hMixFunction : (mixedDatum m).function = fun z =>
        max ((outerDatum .retained m).function z)
          (d.height * S.indicator (fun _ => (1 : ℝ)) z) := by
      rw [hMixedFnEq m, hOuterDatumRetained m]
    simpa only [hMixFunction, F, S, Ω, GeneralReference.continuation] using
      upper_comparison hn p hp d.domain d.bottom T d.height hTbottom
        d.height_pos.le (outerDatum .retained m) (hOldContinuous m) hmixedBound
        hmixedT x₀ ρ (by simpa [F] using hF)
  choose oldValue g Vg q mixedValue hUpperData using hUpperChoices

  have hUpperMajorant (m : ℕ) :
      ∀ w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω
          (mixedDatum m).function,
        ∀ z ∈ Ω, (mixedValue m z : EReal) ≤ w z := by
    rcases hUpperData m with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmajorant,
      _, _⟩
    exact hmajorant

  have hUpperRawLower (m : ℕ) (z : Space n × ℝ) (hz : z ∈ Ω) :
      Analysis.Comparison.lowerRegularization Ω
        (Supersolutions.Comparison.pointwiseReduction p Ω
          (mixedDatum m).function) z ≤ (mixedValue m z : EReal) := by
    rcases hUpperData m with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpotentialLE⟩
    exact hpotentialLE z hz

  have hMixedSuper (m : ℕ) :
      IsSuperparabolic p Ω (fun z => (mixedValue m z : EReal)) := by
    rcases hUpperData m with ⟨_, _, _, _, _, _, _, _, _, _, hUsuper, _, _, _, _, _, _⟩
    exact hUsuper
  have hMixedUpper (m : ℕ) (w : Space n × ℝ → EReal)
      (hw : w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω
        (mixedDatum m).function) (z : Space n × ℝ) (hz : z ∈ Ω) :
      (mixedValue m z : EReal) ≤ w z := by
    exact hUpperMajorant m w hw z hz

  have hMixedCanonical (m : ℕ) (z : Space n × ℝ) (hz : z ∈ Ω) :
      Analysis.Comparison.lowerRegularization Ω
        (Supersolutions.Comparison.pointwiseReduction p Ω
          (mixedDatum m).function) z = (mixedValue m z : EReal) := by
    have hrawAll : ∀ y ∈ Ω,
        (mixedValue m y : EReal) ≤
          Supersolutions.Comparison.pointwiseReduction p Ω (mixedDatum m).function y := by
      intro y hy
      change (mixedValue m y : EReal) ≤
        ⨅ w : Supersolutions.Comparison.pointwiseMajorants p Ω
          (mixedDatum m).function, w.val y
      apply le_iInf
      intro w
      exact hMixedUpper m w w.property y hy
    have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω
      (d.domain.geometry.1.prod isOpen_Ioi)
      (Supersolutions.Comparison.pointwiseReduction p Ω (mixedDatum m).function)
    exact le_antisymm (hUpperRawLower m z hz)
      (henv.2.2 (fun y => (mixedValue m y : EReal)) (hMixedSuper m).1 hrawAll z hz)

  have hMixedPotential (m : ℕ)
      (z : GeneralReference.continuation d.domain d.bottom) :
      mixedValue m z.val = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
        (mixedDatum m) z := by
    apply EReal.coe_injective
    have hchar := (GeneralReference.obstaclePotential_characterization hn p hp
      d.domain d.bottom (mixedDatum m)
      (GeneralReference.obstaclePotential hn p hp d.domain d.bottom (mixedDatum m))).mpr rfl
    have hpot : (GeneralReference.obstaclePotential hn p hp d.domain d.bottom
        (mixedDatum m) z : EReal) =
        Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p Ω (mixedDatum m).function) z.val := by
      simpa [GeneralReference.balayage, Ω] using (hchar z)
    exact (hpot.trans (hMixedCanonical m z.val z.property)).symm

  have hPast (m : ℕ) (z : Space n × ℝ) (hzΩ : z ∈ Ω) (hz : z.2 ≤ T) :
      mixedValue m z = outerValue .retained m z := by
    rcases hUpperData m with ⟨hmatch, _hcont, _hbounds, _hg, _hmeas, _hpar,
      _hq, _hqbounds, _hsemigroup, hPaste, _hsuper, _haePaste, _hrange,
      _hesslim, _hmajorant, _hregularized, _hpotentialLE⟩
    have hz' : z ∈ GeneralReference.continuation d.domain d.bottom := by
      simpa [Ω, GeneralReference.continuation] using hzΩ
    have hOld := hmatch ⟨z, hz'⟩
    have hOuter := congrFun (hOuterCharacterization .retained m) ⟨z, hz'⟩
    rw [hPaste]
    simp only [not_lt.mpr hz]
    exact hOld.trans hOuter.symm

  have hMixedJumpData (m : ℕ) :
      ∃ (g : FunctionSpaces.ValueLp d.domain.carrier)
        (q : Space n × ℝ → ℝ),
        (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          PParabolic.FunctionSpaces.heightReplacedSlice d.domain (outerValue .retained m) T d.height F ∧
        IsPParabolic p (d.domain.carrier ×ˢ Ioi T) q ∧
        (∀ t (ht : T < t),
          (fun x => q (x,t)) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T
              ⟨t - T, sub_nonneg.mpr ht.le⟩ g) ∧
        EqOn (mixedValue m) q (d.domain.carrier ×ˢ Ioi T) := by
    rcases hUpperData m with ⟨hmatch, _, _, htrace, _, hpar, _, _, hsemigroup,
      hPaste, _, _, _, _, _, _, _⟩
    refine ⟨g m, q m, ?_, hpar, hsemigroup, ?_⟩
    · calc
        (g m : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            PParabolic.FunctionSpaces.heightReplacedSlice d.domain (oldValue m) T d.height F := htrace
        _ =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            PParabolic.FunctionSpaces.heightReplacedSlice d.domain (outerValue .retained m) T d.height F := by
          filter_upwards with x
          by_cases hx : x ∈ d.domain.carrier
          · have hOld := hmatch ⟨(x, T), ⟨hx, hTbottom⟩⟩
            have hOuter := congrFun (hOuterCharacterization .retained m)
              ⟨(x, T), ⟨hx, hTbottom⟩⟩
            have hvalue : oldValue m (x, T) = outerValue .retained m (x, T) :=
              hOld.trans hOuter.symm
            simp [PParabolic.FunctionSpaces.heightReplacedSlice, hx, hvalue]
          · simp [PParabolic.FunctionSpaces.heightReplacedSlice, hx]
    · intro z hz
      rcases hz with ⟨_, ht⟩
      change T < z.2 at ht
      rw [hPaste]
      simp [ht]

  have hLimitSet : (limitDatum .union).compactSet = d.compactSet ∪ S :=
    (hLimitDatum .union).2.2.2.2
  have hLimitDomain : (limitDatum .union).domain = d.domain :=
    (hLimitDatum .union).1
  have hLimitBottom : (limitDatum .union).bottom = d.bottom :=
    (hLimitDatum .union).2.1
  have hLimitTop : (limitDatum .union).top = d.top :=
    (hLimitDatum .union).2.2.1
  have hLimitHeight : (limitDatum .union).height = d.height :=
    (hLimitDatum .union).2.2.2.1
  have hLimitRepOwn
      (z : GeneralReference.continuation d.domain d.bottom) :
      (limitValue .union z.val : EReal) =
        Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p Ω
            (GeneralReference.compactObstacle (limitDatum .union)).function) z.val := by
    have h := hLimitRep .union ⟨z.val, by
      rw [hLimitDomain, hLimitBottom]
      exact z.property⟩
    simpa [GeneralReference.balayage, GeneralReference.continuation,
      hLimitDomain, hLimitBottom, Ω] using h
  have hLimitCan (z : Space n × ℝ) (hz : z ∈ Ω) :
      (limitValue .union z : EReal) =
        Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p Ω
            (GeneralReference.compactObstacle (limitDatum .union)).function) z := by
    have hz' : z ∈ GeneralReference.continuation d.domain d.bottom := by
      simpa [Ω, GeneralReference.continuation] using hz
    exact hLimitRepOwn ⟨z, hz'⟩
  have hOuterCan (c : OuterPotentialFamily) (m : ℕ)
      (z : Space n × ℝ) (hz : z ∈ Ω) :
      (outerValue c m z : EReal) =
        Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p Ω
            (outerDatum c m).function) z := by
    have hz' : z ∈ GeneralReference.continuation d.domain d.bottom := by
      simpa [Ω, GeneralReference.continuation] using hz
    have h := hOuterRep c m ⟨z, hz'⟩
    simpa [GeneralReference.balayage, Ω] using h

  have hAddedPlateau (m : ℕ) {z : Space n × ℝ} (hz : z ∈ S) :
      B.obstacle m z = d.height := by
    have hzall : z ∈ ⋂ j, B.collars j := by
      rw [B.intersection]
      exact hz
    have hzcollar : z ∈ B.collars (m + 1) := (mem_iInter.mp hzall) (m + 1)
    have hlow := (B.sandwich m z).1
    rw [Set.indicator_of_mem hzcollar] at hlow
    have hhi := (B.properties m).2.2.2.2.2.2 z |>.2
    exact le_antisymm hhi (by simpa using hlow)
  have hOldPlateau (m : ℕ) {z : Space n × ℝ} (hz : z ∈ d.compactSet) :
      A.obstacle m z = d.height := by
    have hzall : z ∈ ⋂ j, A.collars j := by
      rw [A.intersection]
      exact hz
    have hzcollar : z ∈ A.collars (m + 1) := (mem_iInter.mp hzall) (m + 1)
    have hlow := (A.sandwich m z).1
    rw [Set.indicator_of_mem hzcollar] at hlow
    have hhi := (A.properties m).2.2.2.2.2.2 z |>.2
    exact le_antisymm hhi (by simpa using hlow)
  have hSliceBelowAdded (m : ℕ) (z : Space n × ℝ) :
      d.height * S.indicator (fun _ : Space n × ℝ => (1 : ℝ)) z ≤ B.obstacle m z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, hAddedPlateau m hz]
      simp
    · rw [Set.indicator_of_notMem hz]
      have hnonneg := (B.properties m).2.2.2.2.2.2 z |>.1
      simpa only [mul_zero] using hnonneg
  have hTargetBelowMixed (m : ℕ) (z : Space n × ℝ) :
      (GeneralReference.compactObstacle (limitDatum .union)).function z ≤
        (mixedDatum m).function z := by
    by_cases hz : z ∈ d.compactSet ∪ S
    · have htarget :
        (GeneralReference.compactObstacle (limitDatum .union)).function z = d.height := by
        dsimp [GeneralReference.compactObstacle]
        rw [hLimitSet, hLimitHeight]
        simp [hz]
      rw [hMixedDatumFunction, htarget]
      rcases hz with hzK | hzS
      · rw [hOldPlateau m hzK]
        exact le_max_left _ _
      · rw [Set.indicator_of_mem hzS]
        simp only [mul_one]
        exact le_max_right _ _
    · have htarget :
        (GeneralReference.compactObstacle (limitDatum .union)).function z = 0 := by
        dsimp [GeneralReference.compactObstacle]
        rw [hLimitSet, hLimitHeight]
        simp [hz]
      rw [htarget]
      exact (mixedDatum m).nonneg z
  have hMixedBelowOuter (m : ℕ) (z : Space n × ℝ) :
      (mixedDatum m).function z ≤ (outerDatum .union m).function z := by
    rw [hMixedDatumFunction, hOuterDatumUnion]
    rw [hξ m z]
    exact max_le_max le_rfl (hSliceBelowAdded m z)

  have hLimitBelowMixed (m : ℕ) (z : Space n × ℝ) (hz : z ∈ Ω) :
      (limitValue .union z : EReal) ≤ (mixedValue m z : EReal) := by
    calc
      (limitValue .union z : EReal) =
          Analysis.Comparison.lowerRegularization Ω
            (Supersolutions.Comparison.pointwiseReduction p Ω
              (GeneralReference.compactObstacle (limitDatum .union)).function) z :=
        hLimitCan z hz
      _ ≤ Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p Ω (mixedDatum m).function) z :=
        PParabolic.Analysis.Comparison.lowerRegularization_mono Ω (d.domain.geometry.1.prod isOpen_Ioi)
          _ _ (fun y hy => pointwise_reduction_mono p Ω
            (GeneralReference.compactObstacle (limitDatum .union)).function
            (mixedDatum m).function (hTargetBelowMixed m) y) z hz
      _ = (mixedValue m z : EReal) := hMixedCanonical m z hz
  have hMixedBelowOuterPotential (m : ℕ) (z : Space n × ℝ) (hz : z ∈ Ω) :
      (mixedValue m z : EReal) ≤ (outerValue .union m z : EReal) := by
    calc
      (mixedValue m z : EReal) =
          Analysis.Comparison.lowerRegularization Ω
            (Supersolutions.Comparison.pointwiseReduction p Ω (mixedDatum m).function) z :=
        (hMixedCanonical m z hz).symm
      _ ≤ Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p Ω
            (outerDatum .union m).function) z :=
        PParabolic.Analysis.Comparison.lowerRegularization_mono Ω (d.domain.geometry.1.prod isOpen_Ioi)
          _ _ (fun y hy => pointwise_reduction_mono p Ω
            (mixedDatum m).function (outerDatum .union m).function
            (hMixedBelowOuter m) y) z hz
      _ = (outerValue .union m z : EReal) := (hOuterCan .union m z hz).symm

  have hTargetLsc := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    Ω (d.domain.geometry.1.prod isOpen_Ioi)
    (Supersolutions.Comparison.pointwiseReduction p Ω
      (GeneralReference.compactObstacle (limitDatum .union)).function)
  let mixedInf : Space n × ℝ → EReal := fun z => ⨅ m, (mixedValue m z : EReal)
  have hMixedInfEnv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    Ω (d.domain.geometry.1.prod isOpen_Ioi) mixedInf
  have hLimitBelowInf (z : Space n × ℝ) (hz : z ∈ Ω) :
      (limitValue .union z : EReal) ≤ mixedInf z := by
    change (limitValue .union z : EReal) ≤ ⨅ m, (mixedValue m z : EReal)
    apply le_iInf
    intro m
    exact hLimitBelowMixed m z hz
  have hTargetBelowInf (z : Space n × ℝ) (hz : z ∈ Ω) :
      Analysis.Comparison.lowerRegularization Ω
        (Supersolutions.Comparison.pointwiseReduction p Ω
          (GeneralReference.compactObstacle (limitDatum .union)).function) z ≤ mixedInf z := by
    rw [← hLimitCan z hz]
    exact hLimitBelowInf z hz
  have hInfRegLower (z : Space n × ℝ) (hz : z ∈ Ω) :
      (limitValue .union z : EReal) ≤
        Analysis.Comparison.lowerRegularization Ω mixedInf z := by
    calc
      (limitValue .union z : EReal) =
          Analysis.Comparison.lowerRegularization Ω
            (Supersolutions.Comparison.pointwiseReduction p Ω
              (GeneralReference.compactObstacle (limitDatum .union)).function) z :=
        hLimitCan z hz
      _ ≤ Analysis.Comparison.lowerRegularization Ω mixedInf z :=
        hMixedInfEnv.2.2
          (Analysis.Comparison.lowerRegularization Ω
            (Supersolutions.Comparison.pointwiseReduction p Ω
              (GeneralReference.compactObstacle (limitDatum .union)).function))
          hTargetLsc.1 hTargetBelowInf z hz

  have hUpperByMajorant (w : Space n × ℝ → EReal)
      (hw : w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω
        (GeneralReference.compactObstacle (limitDatum .union)).function)
      (δ : ℝ) (hδ : 0 < δ) (z : Space n × ℝ) (hz : z ∈ Ω) :
      ∀ᶠ m in atTop,
        (mixedValue m z : EReal) ≤ min (w z) (d.height : EReal) + (δ : EReal) := by
    let O : Set (Space n × ℝ) :=
      Ω ∩ {y | ((d.height - δ : ℝ) : EReal) < w y}
    have hOopen : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hstrict :
          {x | ((d.height - δ : ℝ) : EReal) < w x} ∈ 𝓝[Ω] y :=
        (lowerSemicontinuousWithinAt_iff.mp (hw.1.1 y hy.1))
          (d.height - δ : ℝ) hy.2
      have hstrict' : ∀ᶠ x in 𝓝 y, ((d.height - δ : ℝ) : EReal) < w x := by
        have hopenΩ : IsOpen Ω := by
          simpa [Ω, GeneralReference.continuation] using
            (d.domain.geometry.1.prod isOpen_Ioi)
        rw [hopenΩ.nhdsWithin_eq hy.1] at hstrict
        exact hstrict
      filter_upwards [(d.domain.geometry.1.prod isOpen_Ioi).mem_nhds hy.1, hstrict']
        with x hxΩ hxw
      exact ⟨hxΩ, hxw⟩
    have hKUnionO : d.compactSet ∪ S ⊆ O := by
      intro y hy
      have hyΩ : y ∈ Ω := by
        rcases hy with hyK | hyS
        · exact hVΩ (d.subset hyK)
        · exact hVΩ (hSV hyS)
      have hvalue : (GeneralReference.compactObstacle (limitDatum .union)).function y =
          d.height := by
        dsimp [GeneralReference.compactObstacle]
        rw [hLimitSet, hLimitHeight]
        simp [hy]
      have hwlower := (hw.2 y hyΩ).2
      rw [hvalue] at hwlower
      exact ⟨hyΩ, (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hδ)).trans_le hwlower⟩
    filter_upwards [A.eventually_subset_open O hOopen
      (fun y hy => hKUnionO (Or.inl hy))] with m hm
    have hsupport : tsupport (A.obstacle m) ⊆ O := by
      rw [← (A.properties m).2.2.2.1]
      exact hm
    have hshiftSuper := PParabolic.IsSuperparabolic.min_const_add_const
      (d.domain.geometry.1.prod isOpen_Ioi) (a := d.height) (δ := δ)
      d.height_pos.le w hw.1 (fun y hy => (hw.2 y hy).1)
    let wδ : Space n × ℝ → EReal := fun y => min (w y) (d.height : EReal) + (δ : EReal)
    have hshiftNonneg (y : Space n × ℝ) (hy : y ∈ Ω) : 0 ≤ wδ y := by
      dsimp [wδ]
      exact add_nonneg (le_min (hw.2 y hy).1
        (EReal.coe_le_coe_iff.mpr d.height_pos.le))
        (EReal.coe_le_coe_iff.mpr hδ.le)
    have hshiftObstacle (y : Space n × ℝ) (hy : y ∈ Ω) :
        ((mixedDatum m).function y : EReal) ≤ wδ y := by
      have hslice : (d.height * S.indicator (fun _ : Space n × ℝ => (1 : ℝ)) y : EReal) ≤
          wδ y := by
        by_cases hyS : y ∈ S
        · rw [Set.indicator_of_mem hyS]
          have hwt : (d.height : EReal) ≤ w y := by
            have hwval := (hw.2 y hy).2
            have hcompact :
                (GeneralReference.compactObstacle (limitDatum .union)).function y =
                  d.height := by
              dsimp [GeneralReference.compactObstacle]
              rw [hLimitSet, hLimitHeight]
              simp [hyS]
            rw [hcompact] at hwval
            exact hwval
          have hclip : min (w y) (d.height : EReal) = d.height := min_eq_right hwt
          have hgoal : (d.height : EReal) ≤ (d.height : EReal) + (δ : EReal) :=
            le_add_of_nonneg_right (EReal.coe_le_coe_iff.mpr hδ.le)
          simpa [wδ, hclip] using hgoal
        · rw [Set.indicator_of_notMem hyS]
          have hzero : (d.height : EReal) * (0 : EReal) = 0 := by
            rw [← EReal.coe_zero]
            rw [← EReal.coe_mul]
            simp
          change (d.height : EReal) * (0 : EReal) ≤ wδ y
          rw [hzero]
          exact hshiftNonneg y hy
      have hold : ((A.obstacle m y : ℝ) : EReal) ≤ wδ y := by
        by_cases hySupport : y ∈ tsupport (A.obstacle m)
        · have hyO := hsupport hySupport
          have hclose : ((d.height - δ : ℝ) : EReal) < w y := hyO.2
          have hheight := clip_add_ge hδ (w y) hclose
          exact (EReal.coe_le_coe_iff.mpr ((A.properties m).2.2.2.2.2.2 y).2).trans
            hheight
        · have hzero : A.obstacle m y = 0 := by
            by_contra hne
            have hmem : y ∈ Function.support (A.obstacle m) :=
              (Function.mem_support).mpr hne
            exact hySupport ((subset_tsupport (f := A.obstacle m)) hmem)
          rw [hzero]
          exact hshiftNonneg y hy
      rw [hMixedDatumFunction]
      exact max_le hold hslice
    have hwδ : wδ ∈ Supersolutions.Comparison.pointwiseMajorants p Ω
        (mixedDatum m).function := by
      refine ⟨by simpa [wδ, Ω, GeneralReference.continuation] using hshiftSuper, ?_⟩
      intro y hy
      exact ⟨hshiftNonneg y hy, hshiftObstacle y hy⟩
    have hmajor := hMixedUpper m wδ hwδ z hz
    simpa [wδ] using hmajor

  have hInfBelowShift (w : Space n × ℝ → EReal)
      (hw : w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω
        (GeneralReference.compactObstacle (limitDatum .union)).function)
      (δ : ℝ) (hδ : 0 < δ) (z : Space n × ℝ) (hz : z ∈ Ω) :
      mixedInf z ≤ min (w z) (d.height : EReal) + (δ : EReal) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hUpperByMajorant w hw δ hδ z hz)
    change (⨅ m, (mixedValue m z : EReal)) ≤ _
    exact (iInf_le (fun m => (mixedValue m z : EReal)) N).trans (hN N le_rfl)
  have hInfBelowRaw (z : Space n × ℝ) (hz : z ∈ Ω) :
      mixedInf z ≤ Supersolutions.Comparison.pointwiseReduction p Ω
        (GeneralReference.compactObstacle (limitDatum .union)).function z := by
    change mixedInf z ≤ ⨅ w : Supersolutions.Comparison.pointwiseMajorants p Ω
      (GeneralReference.compactObstacle (limitDatum .union)).function, w.val z
    apply le_iInf
    intro w
    have hclip : mixedInf z ≤ min (w.val z) (d.height : EReal) := by
      apply ereal_le_of_forall_pos_add
      · have hnotbot : mixedInf z ≠ ⊥ := by
          apply ne_of_gt
          exact (EReal.bot_lt_coe (limitValue .union z)).trans_le (hLimitBelowInf z hz)
        exact hnotbot
      · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (min_le_right _ _)
      · have hw0 := (w.property.2 z hz).1
        exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le
          (le_min hw0 (EReal.coe_le_coe_iff.mpr d.height_pos.le)))
      · intro δ hδ
        exact hInfBelowShift w.val w.property δ hδ z hz
    exact hclip.trans (min_le_left _ _)
  have hMixedInfUpper (z : Space n × ℝ) (hz : z ∈ Ω) :
      Analysis.Comparison.lowerRegularization Ω mixedInf z ≤
        (limitValue .union z : EReal) := by
    have hregRaw := PParabolic.Analysis.Comparison.lowerRegularization_mono Ω
      (d.domain.geometry.1.prod isOpen_Ioi) mixedInf
      (Supersolutions.Comparison.pointwiseReduction p Ω
        (GeneralReference.compactObstacle (limitDatum .union)).function)
      hInfBelowRaw
    exact (hregRaw z hz).trans (le_of_eq (hLimitCan z hz).symm)

  have hMixedRegularization (z : Space n × ℝ) (hz : z ∈ Ω) :
      Analysis.Comparison.lowerRegularization Ω mixedInf z =
        (limitValue .union z : EReal) :=
    le_antisymm (hMixedInfUpper z hz) (hInfRegLower z hz)

  have hMixedAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun m => (mixedValue m z : EReal)) atTop
        (𝓝 (limitValue .union z : EReal)) := by
    filter_upwards [hOuterAE .union,
      MeasureTheory.ae_restrict_mem (d.domain.geometry.1.prod isOpen_Ioi).measurableSet]
      with z hOuterConv hz
    have hconst : Tendsto (fun _ : ℕ => (limitValue .union z : EReal)) atTop
        (𝓝 (limitValue .union z : EReal)) := tendsto_const_nhds
    have hlow : ∀ᶠ m in atTop, (limitValue .union z : EReal) ≤
        (mixedValue m z : EReal) := Filter.Eventually.of_forall (fun m =>
          hLimitBelowMixed m z hz)
    have hupp : ∀ᶠ m in atTop, (mixedValue m z : EReal) ≤
        (outerValue .union m z : EReal) := Filter.Eventually.of_forall (fun m =>
          hMixedBelowOuterPotential m z hz)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst hOuterConv hlow hupp

  refine ⟨B, ξ, outerDatum, outerValue, limitDatum, limitValue, mixedDatum,
    mixedValue, ?_, ?_, ?_, hMixedSupport, hMixedSuper, ?_, hPast,
    hMixedJumpData, ?_, ?_, ?_, ?_, ?_, ?_, hMixedRegularization, hMixedAE⟩
  · intro c m
    cases c with
    | retained => exact hOuterDatumRetained m
    | added => simpa [outerPotentialFunction] using hOuterDatumFunction .added m
    | union => exact hOuterDatumUnion m
  · intro c m z
    exact congrFun (hOuterCharacterization c m) z
  · intro m z
    exact hMixedDatumFunction m z
  · intro m z
    exact hMixedPotential m z
  · exact hLimitDomain
  · exact hLimitBottom
  · exact hLimitTop
  · exact hLimitHeight
  · exact hLimitSet
  · exact hLimitCharacterization .union

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
