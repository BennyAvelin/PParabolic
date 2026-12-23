/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OuterPotentialLimit
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ObstaclePotential
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Capacity.RieszMeasure.VagueLimit
import PParabolic.Obstacle.Reduction.SourceMeasure
public import PParabolic.GeneralReference.ObstacleMeasure
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.ExistsUniqueContinuationMeasure.Proof
import PParabolic.GeneralReference.Obstacle.ExistsUniqueObstacleMeasure.Proof
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization

/-! Proof-specific Riesz measure transport and vague limit for capacity slices. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal CompactlySupported

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private theorem riesz_of_potential {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {v : U → EReal} {μ : Measure U}
    {u : Space n × ℝ → ℝ}
    (hpotential : GeneralReference.IsPotentialRieszMeasure p U v μ)
    (hrep : ∀ z : U, (u z.val : EReal) = v z) :
    IsRieszMeasure p U u μ := by
  rcases hpotential with ⟨hU, f, hf, hRiesz⟩
  have hEq : EqOn f u U := by
    intro z hz
    apply EReal.coe_injective
    exact (hf ⟨z, hz⟩).trans (hrep ⟨z, hz⟩).symm
  exact _root_.PParabolic.IsRieszMeasure.congr_on p U hU f u hEq μ hRiesz

private theorem balayage_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b)
    (hψ : ∀ z, ψ.function z ≤ a)
    (u : Space n × ℝ → ℝ)
    (hrep : ∀ z : GeneralReference.continuation D b,
      (u z.val : EReal) = GeneralReference.balayage p D b ψ z) :
    ∀ z ∈ GeneralReference.continuation D b, 0 ≤ u z ∧ u z ≤ a := by
  obtain ⟨v, hv, _, _, hnonneg, hupper, _, _, _⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p hp D b ψ
  have hEq (z : GeneralReference.continuation D b) : u z.val = v z.val := by
    apply EReal.coe_injective
    exact (hrep z).trans (hv z).symm
  intro z hz
  have h := hEq ⟨z, hz⟩
  rw [h]
  exact ⟨hnonneg z hz, hupper a hψ z hz⟩

private theorem compact_obstacle_upper {n : ℕ}
    (d : GeneralReference.CapacityDatum n) :
    ∀ z, (GeneralReference.compactObstacle d).function z ≤ d.height := by
  intro z
  by_cases hz : z ∈ d.compactSet
  · simp [GeneralReference.compactObstacle, hz]
  · simp [GeneralReference.compactObstacle, hz, d.height_pos.le]

/-- Transport a measure across an equality of its subtype carriers. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
def transportMeasure {n : ℕ}
    {s t : Set (Space n × ℝ)} (h : s = t) (μ : Measure s) : Measure t :=
  Eq.mp (congrArg (fun E : Set (Space n × ℝ) => Measure E) h) μ

/-- Transport a subtype function across the continuation-carrier equality. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
def transportPotential {n : ℕ}
    {s t : Set (Space n × ℝ)} (h : s = t) (v : s → EReal) : t → EReal :=
  Eq.mp (congrArg (fun E : Set (Space n × ℝ) => E → EReal) h) v

private theorem transport_potential_riesz {n : ℕ} {p : Exponent}
    {s t : Set (Space n × ℝ)} (h : s = t)
    (v : s → EReal) (μ : Measure s)
    (hpot : GeneralReference.IsPotentialRieszMeasure p s v μ) :
    GeneralReference.IsPotentialRieszMeasure p t
      (transportPotential h v) (transportMeasure h μ) := by
  cases h
  exact hpot

private theorem transport_rep {n : ℕ}
    {s t : Set (Space n × ℝ)} (h : s = t)
    (u : Space n × ℝ → ℝ) (v : s → EReal)
    (hrep : ∀ z : s, (u z.val : EReal) = v z) :
    ∀ z : t, (u z.val : EReal) = transportPotential h v z := by
  cases h
  exact hrep

private theorem transport_support_subset {n : ℕ}
    {s t : Set (Space n × ℝ)} (h : s = t) (μ : Measure s)
    (K : Set (Space n × ℝ))
    (hμ : μ.support ⊆ {z : s | z.val ∈ K}) :
    (transportMeasure h μ).support ⊆ {z : t | z.val ∈ K} := by
  cases h
  exact hμ

/-- The fixed sequence, Riesz measures, common support, and vague limits are retained together. The outer and compact-collar sequences remain separate families. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
structure RieszVagueData {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n)
    (F V : Set (Space n × ℝ))
    (A : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterObstacleData d.domain d.bottom d.compactSet V d.height)
    (B : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterObstacleData d.domain d.bottom F V d.height) where
  commonSupport : Set (Space n × ℝ)
  commonSupport_eq : commonSupport = A.support ∪ B.support
  commonSupport_compact : IsCompact commonSupport
  commonSupport_subset : commonSupport ⊆ V
  commonSupport_continuation : commonSupport ⊆ GeneralReference.continuation d.domain d.bottom
  obstacle : ℕ → Space n × ℝ → ℝ
  collars : ℕ → Set (Space n × ℝ)
  /-- (manuscript, `thm:removal`): identify the
  paired outer obstacle in the union family. -/
  obstacle_eq : ∀ m z, obstacle m z = max (A.obstacle m z) (B.obstacle m z)
  /-- (manuscript, `thm:removal`): identify the union
  family collars with the prescribed paired collars. -/
  collars_eq : ∀ m, collars m = A.collars m ∪ B.collars m
  outerDatum : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → GeneralReference.ObstacleDatum d.domain d.bottom
  collarDatum : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → GeneralReference.CapacityDatum n
  limitDatum : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → GeneralReference.CapacityDatum n
  outerValue : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → Space n × ℝ → ℝ
  outerGradient : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → Space n × ℝ → HilbertVec n
  collarValue : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → Space n × ℝ → ℝ
  collarGradient : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → Space n × ℝ → HilbertVec n
  limitValue : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → Space n × ℝ → ℝ
  limitGradient : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → Space n × ℝ → HilbertVec n
  outerDatum_function : ∀ c m,
    (outerDatum c m).function = _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialFunction
      A.obstacle B.obstacle obstacle c m
  outerWeak : ∀ c m, IsWeakSupersolutionWith p
    (GeneralReference.continuation d.domain d.bottom)
    (outerValue c m) (outerGradient c m)
  outerRep : ∀ c m (z : GeneralReference.continuation d.domain d.bottom),
    (outerValue c m z.val : EReal) =
      GeneralReference.balayage p d.domain d.bottom (outerDatum c m) z
  collarWeak : ∀ c m, IsWeakSupersolutionWith p
    (GeneralReference.continuation d.domain d.bottom)
    (collarValue c m) (collarGradient c m)
  collarRep : ∀ c m (z : GeneralReference.continuation (collarDatum c m).domain
      (collarDatum c m).bottom),
    (collarValue c m z.val : EReal) = GeneralReference.balayage p
      (collarDatum c m).domain (collarDatum c m).bottom
      (GeneralReference.compactObstacle (collarDatum c m)) z
  limitWeak : ∀ c, IsWeakSupersolutionWith p
    (GeneralReference.continuation d.domain d.bottom)
    (limitValue c) (limitGradient c)
  limitRep : ∀ c (z : GeneralReference.continuation (limitDatum c).domain
      (limitDatum c).bottom),
    (limitValue c z.val : EReal) = GeneralReference.balayage p
      (limitDatum c).domain (limitDatum c).bottom
      (GeneralReference.compactObstacle (limitDatum c)) z
  collarDomain : ∀ c m, (collarDatum c m).domain = d.domain
  collarBottom : ∀ c m, (collarDatum c m).bottom = d.bottom
  collarTop : ∀ c m, (collarDatum c m).top = d.top
  collarHeight : ∀ c m, (collarDatum c m).height = d.height
  collarCarrierEq : ∀ c m,
    GeneralReference.continuation (collarDatum c m).domain (collarDatum c m).bottom =
      GeneralReference.continuation d.domain d.bottom
  collarCompactSet : ∀ c m,
    (collarDatum c m).compactSet = _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialCollar
      A.collars B.collars collars c m
  limitDomain : ∀ c, (limitDatum c).domain = d.domain
  limitBottom : ∀ c, (limitDatum c).bottom = d.bottom
  limitTop : ∀ c, (limitDatum c).top = d.top
  limitHeight : ∀ c, (limitDatum c).height = d.height
  limitCarrierEq : ∀ c,
    GeneralReference.continuation (limitDatum c).domain (limitDatum c).bottom =
      GeneralReference.continuation d.domain d.bottom
  limitCompactSet : ∀ c,
    (limitDatum c).compactSet = _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialSet d.compactSet F c
  outerAELimit : ∀ c, ∀ᵐ z ∂volume.restrict
      (GeneralReference.continuation d.domain d.bottom),
      Tendsto (fun m => (outerValue c m z : EReal)) atTop
        (𝓝 (limitValue c z : EReal))
  collarAELimit : ∀ c, ∀ᵐ z ∂volume.restrict
      (GeneralReference.continuation d.domain d.bottom),
      Tendsto (fun m => (collarValue c m z : EReal)) atTop
        (𝓝 (limitValue c z : EReal))
  outerLocalBounds : ∀ c K, IsCompact K →
    K ⊆ GeneralReference.continuation d.domain d.bottom →
      ∃ lower upper : ℝ, ∀ m, ∀ᵐ z ∂volume.restrict K,
        lower ≤ outerValue c m z ∧ outerValue c m z ≤ upper
  collarLocalBounds : ∀ c K, IsCompact K →
    K ⊆ GeneralReference.continuation d.domain d.bottom →
      ∃ lower upper : ℝ, ∀ m, ∀ᵐ z ∂volume.restrict K,
        lower ≤ collarValue c m z ∧ collarValue c m z ≤ upper
  outerMeasure : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ →
    Measure (GeneralReference.continuation d.domain d.bottom)
  collarMeasure : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ →
    Measure (GeneralReference.continuation d.domain d.bottom)
  limitMeasure : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily →
    Measure (GeneralReference.continuation d.domain d.bottom)
  outerMeasureRecipe : ∀ c m, outerMeasure c m = GeneralReference.obstacleMeasure
    hn p hp d.domain d.bottom (outerDatum c m)
  collarMeasureRecipe : ∀ c m, collarMeasure c m = transportMeasure
    (collarCarrierEq c m) (GeneralReference.continuationMeasure hn p hp (collarDatum c m))
  limitMeasureRecipe : ∀ c, limitMeasure c = transportMeasure
    (limitCarrierEq c) (GeneralReference.continuationMeasure hn p hp (limitDatum c))
  outerRiesz : ∀ c m, IsRieszMeasure p
    (GeneralReference.continuation d.domain d.bottom) (outerValue c m) (outerMeasure c m)
  collarRiesz : ∀ c m, IsRieszMeasure p
    (GeneralReference.continuation d.domain d.bottom) (collarValue c m) (collarMeasure c m)
  limitRiesz : ∀ c, IsRieszMeasure p
    (GeneralReference.continuation d.domain d.bottom) (limitValue c) (limitMeasure c)
  outerLimitGradient : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → Space n × ℝ → HilbertVec n
  outerLimitGradient_coherent : ∀ c,
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation d.domain d.bottom) (limitValue c)
      (outerLimitGradient c)
  outerLimitGradient_ae_eq : ∀ c,
    outerLimitGradient c =ᵐ[volume.restrict (GeneralReference.continuation d.domain d.bottom)]
      (limitGradient c)
  collarLimitGradient : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → Space n × ℝ → HilbertVec n
  collarLimitGradient_coherent : ∀ c,
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation d.domain d.bottom) (limitValue c)
      (collarLimitGradient c)
  collarLimitGradient_ae_eq : ∀ c,
    collarLimitGradient c =ᵐ[volume.restrict (GeneralReference.continuation d.domain d.bottom)]
      (limitGradient c)
  outerSignedTestLimit : ∀ c (φ : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom)),
    Tendsto (fun m => ∫ z in GeneralReference.continuation d.domain d.bottom,
      Equation.LocalEnergy.Weak.weakIntegrand p (outerValue c m) (outerGradient c m) φ.val z)
      atTop (𝓝 (∫ z in GeneralReference.continuation d.domain d.bottom,
        Equation.LocalEnergy.Weak.weakIntegrand p (limitValue c)
          (outerLimitGradient c) φ.val z))
  collarSignedTestLimit : ∀ c (φ : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom)),
    Tendsto (fun m => ∫ z in GeneralReference.continuation d.domain d.bottom,
      Equation.LocalEnergy.Weak.weakIntegrand p (collarValue c m) (collarGradient c m) φ.val z)
      atTop (𝓝 (∫ z in GeneralReference.continuation d.domain d.bottom,
        Equation.LocalEnergy.Weak.weakIntegrand p (limitValue c)
          (collarLimitGradient c) φ.val z))
  outerVague : ∀ c (f : C_c(GeneralReference.continuation d.domain d.bottom, ℝ)),
    Tendsto (fun m => ∫ z : GeneralReference.continuation d.domain d.bottom,
      f z ∂(outerMeasure c m)) atTop
      (𝓝 (∫ z : GeneralReference.continuation d.domain d.bottom, f z ∂(limitMeasure c)))
  collarVague : ∀ c (f : C_c(GeneralReference.continuation d.domain d.bottom, ℝ)),
    Tendsto (fun m => ∫ z : GeneralReference.continuation d.domain d.bottom,
      f z ∂(collarMeasure c m)) atTop
      (𝓝 (∫ z : GeneralReference.continuation d.domain d.bottom, f z ∂(limitMeasure c)))
  outerSupport : ∀ c m,
    (outerMeasure c m).support ⊆ {z : GeneralReference.continuation d.domain d.bottom |
      z.val ∈ commonSupport}
  collarSupport : ∀ c m,
    (collarMeasure c m).support ⊆ {z : GeneralReference.continuation d.domain d.bottom |
      z.val ∈ commonSupport}
  limitSupport : ∀ c,
    (limitMeasure c).support ⊆ {z : GeneralReference.continuation d.domain d.bottom |
      z.val ∈ commonSupport}

/-- (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`): retain
the one/two-obstacle outer data and prove vague convergence for both the
continuous obstacle measures and the compact-indicator collar measures. -/
theorem riesz_vague {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n)
    (F V : Set (Space n × ℝ)) (hF : IsCompact F)
    (hV : IsOpen V) (hVQ : V ⊆ GeneralReference.cylinder d.toReferenceCylinder)
    (hKV : d.compactSet ⊆ V) (hFV : F ⊆ V)
    (A : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterObstacleData d.domain d.bottom d.compactSet V d.height)
    (B : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterObstacleData d.domain d.bottom F V d.height) :
    Nonempty (RieszVagueData hn p hp d F V A B) := by
  classical
  let U := GeneralReference.continuation d.domain d.bottom
  obtain ⟨ξ, L_m, N, hN, hNcompact, hNV, hNU, hξeq, _hξprops, _hξanti,
    _hξlimit, hLdef, _hLprops, _hLnested, _hLintersection, _hLnear,
    _hLsandwich, hPotentialData⟩ :=
      _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outer_potential_limit hn p hp d F V hF hV hVQ hKV hFV A B
  obtain ⟨outerDatum, collarDatum, limitDatum, outerValue, outerGradient,
      collarValue, collarGradient, limitValue, limitGradient,
      hOuterDatumFunction, hOuterWeak, hOuterRep, hOuterCharacterization,
      hCollarDatum, hCollarWeak, hCollarRep, hCollarCharacterization,
      hLimitDatum, hLimitWeak, hLimitRep, hLimitCharacterization,
      _hOuterAntitone, _hCollarAntitone, _hOuterRegularization,
      _hCollarRegularization, hOuterAE, hCollarAE⟩ := hPotentialData
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi

  have hOuterObstacleUpper (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      ∀ z, (outerDatum c m).function z ≤ d.height := by
    intro z
    cases c with
    | retained =>
        simpa [hOuterDatumFunction, _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialFunction] using
          ((A.properties m).2.2.2.2.2.2 z).2
    | added =>
        simpa [hOuterDatumFunction, _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialFunction] using
          ((B.properties m).2.2.2.2.2.2 z).2
    | union =>
        rw [hOuterDatumFunction .union m]
        have hmax : max (A.obstacle m z) (B.obstacle m z) ≤ d.height := max_le_iff.mpr ⟨
          ((A.properties m).2.2.2.2.2.2 z).2,
          ((B.properties m).2.2.2.2.2.2 z).2⟩
        simpa [_root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialFunction, hξeq] using hmax
  have hOuterBounds (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      ∀ z ∈ U, 0 ≤ outerValue c m z ∧ outerValue c m z ≤ d.height :=
    balayage_bounds hn p hp d.domain d.bottom d.height (outerDatum c m)
      (hOuterObstacleUpper c m) (outerValue c m) (hOuterRep c m)

  have hCollarBounds (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      ∀ z ∈ GeneralReference.continuation (collarDatum c m).domain
          (collarDatum c m).bottom,
        0 ≤ collarValue c m z ∧ collarValue c m z ≤ d.height := by
    intro z hz
    have h := balayage_bounds hn p hp (collarDatum c m).domain
      (collarDatum c m).bottom (collarDatum c m).height
      (GeneralReference.compactObstacle (collarDatum c m))
      (compact_obstacle_upper (collarDatum c m)) (collarValue c m)
      (hCollarRep c m) z hz
    rw [hCollarDatum c m |>.2.2.2.1] at h
    exact h

  have hOuterRealAE (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      ∀ᵐ z ∂volume.restrict U,
        Tendsto (fun m => outerValue c m z) atTop (𝓝 (limitValue c z)) := by
    filter_upwards [hOuterAE c] with z hz
    exact (EReal.tendsto_coe).mp hz
  have hCollarRealAE (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      ∀ᵐ z ∂volume.restrict U,
        Tendsto (fun m => collarValue c m z) atTop (𝓝 (limitValue c z)) := by
    filter_upwards [hCollarAE c] with z hz
    exact (EReal.tendsto_coe).mp hz

  let outerMeasure : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → Measure U := fun c m =>
    GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (outerDatum c m)
  have hCollarCarrierEq (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      GeneralReference.continuation (collarDatum c m).domain (collarDatum c m).bottom = U := by
    change (collarDatum c m).domain.carrier ×ˢ Ioi (collarDatum c m).bottom =
      d.domain.carrier ×ˢ Ioi d.bottom
    rw [hCollarDatum c m |>.1, hCollarDatum c m |>.2.1]
  have hLimitCarrierEq (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      GeneralReference.continuation (limitDatum c).domain (limitDatum c).bottom = U := by
    change (limitDatum c).domain.carrier ×ˢ Ioi (limitDatum c).bottom =
      d.domain.carrier ×ˢ Ioi d.bottom
    rw [hLimitDatum c |>.1, hLimitDatum c |>.2.1]
  let collarMeasure : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → ℕ → Measure U := fun c m =>
    transportMeasure (hCollarCarrierEq c m)
      (GeneralReference.continuationMeasure hn p hp (collarDatum c m))
  let limitMeasure : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily → Measure U := fun c =>
    transportMeasure (hLimitCarrierEq c)
      (GeneralReference.continuationMeasure hn p hp (limitDatum c))

  have hOuterPotential (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p d.domain d.bottom (outerDatum c m))
        (outerMeasure c m) := by
    exact (GeneralReference.obstacleMeasure_characterization hn p hp d.domain d.bottom
      (outerDatum c m) (outerMeasure c m)).mpr rfl
  have hCollarPotential (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      GeneralReference.IsPotentialRieszMeasure p U
        (transportPotential (hCollarCarrierEq c m)
          (fun z : GeneralReference.continuation (collarDatum c m).domain
              (collarDatum c m).bottom => GeneralReference.balayage p
            (collarDatum c m).domain (collarDatum c m).bottom
            (GeneralReference.compactObstacle (collarDatum c m)) z))
        (collarMeasure c m) := by
    have h := (GeneralReference.continuationMeasure_characterization hn p hp
      (collarDatum c m) (GeneralReference.continuationMeasure hn p hp (collarDatum c m))).mpr rfl
    change GeneralReference.IsPotentialRieszMeasure p U
      (transportPotential (hCollarCarrierEq c m) _) (collarMeasure c m)
    unfold collarMeasure
    exact transport_potential_riesz (hCollarCarrierEq c m) _ _ h
  have hLimitPotential (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      GeneralReference.IsPotentialRieszMeasure p U
        (transportPotential (hLimitCarrierEq c)
          (fun z : GeneralReference.continuation (limitDatum c).domain
              (limitDatum c).bottom => GeneralReference.balayage p
            (limitDatum c).domain (limitDatum c).bottom
            (GeneralReference.compactObstacle (limitDatum c)) z))
        (limitMeasure c) := by
    have h := (GeneralReference.continuationMeasure_characterization hn p hp
      (limitDatum c) (GeneralReference.continuationMeasure hn p hp (limitDatum c))).mpr rfl
    change GeneralReference.IsPotentialRieszMeasure p U
      (transportPotential (hLimitCarrierEq c) _) (limitMeasure c)
    unfold limitMeasure
    exact transport_potential_riesz (hLimitCarrierEq c) _ _ h

  have hCollarRepOnU (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ)
      (z : U) :
      (collarValue c m z.val : EReal) =
        transportPotential (hCollarCarrierEq c m)
          (fun x : GeneralReference.continuation (collarDatum c m).domain
            (collarDatum c m).bottom => GeneralReference.balayage p
              (collarDatum c m).domain (collarDatum c m).bottom
              (GeneralReference.compactObstacle (collarDatum c m)) x) z := by
    exact transport_rep (hCollarCarrierEq c m) (collarValue c m)
      _ (hCollarRep c m) z
  have hLimitRepOnU (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (z : U) :
      (limitValue c z.val : EReal) =
        transportPotential (hLimitCarrierEq c)
          (fun x : GeneralReference.continuation (limitDatum c).domain
            (limitDatum c).bottom => GeneralReference.balayage p
              (limitDatum c).domain (limitDatum c).bottom
              (GeneralReference.compactObstacle (limitDatum c)) x) z := by
    exact transport_rep (hLimitCarrierEq c) (limitValue c)
      _ (hLimitRep c) z

  have hOuterRiesz (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      IsRieszMeasure p U (outerValue c m) (outerMeasure c m) :=
    riesz_of_potential (hOuterPotential c m) (hOuterRep c m)
  have hCollarRiesz (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      IsRieszMeasure p U (collarValue c m) (collarMeasure c m) :=
    riesz_of_potential (hCollarPotential c m) (hCollarRepOnU c m)
  have hLimitRiesz (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      IsRieszMeasure p U (limitValue c) (limitMeasure c) :=
    riesz_of_potential (hLimitPotential c) (hLimitRepOnU c)

  have hOuterBoundsCompact (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
        ∃ lower upper : ℝ, ∀ m, ∀ᵐ z ∂volume.restrict K,
          lower ≤ outerValue c m z ∧ outerValue c m z ≤ upper := by
    intro K hK hKU
    refine ⟨0, d.height, ?_⟩
    intro m
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
    exact hOuterBounds c m z (hKU hz)
  have hCollarBoundsCompact (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
        ∃ lower upper : ℝ, ∀ m, ∀ᵐ z ∂volume.restrict K,
          lower ≤ collarValue c m z ∧ collarValue c m z ≤ upper := by
    intro K hK hKU
    refine ⟨0, d.height, ?_⟩
    intro m
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
    have hz' : z ∈ GeneralReference.continuation (collarDatum c m).domain
        (collarDatum c m).bottom := by
      exact (hCollarCarrierEq c m).symm ▸ hKU hz
    exact hCollarBounds c m z hz'

  have hOuterSupportSource (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      (outerMeasure c m).support ⊆
        {z : U | z.val ∈ tsupport (outerDatum c m).function} := by
    have h := (_root_.PParabolic.GeneralReference.obstacleMeasure_support_subset_tsupport hn p hp d.domain d.bottom
      (outerDatum c m)).2
    simpa [outerMeasure] using h
  have hOuterSourceSubset (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      tsupport (outerDatum c m).function ⊆ N := by
    rw [hOuterDatumFunction c m, hN]
    cases c with
    | retained =>
        simpa [_root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialFunction] using
          (A.properties m).2.2.1.trans subset_union_left
    | added =>
        simpa [_root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialFunction] using
          (B.properties m).2.2.1.trans subset_union_right
    | union =>
        have hbin : tsupport (fun z => max (A.obstacle m z) (B.obstacle m z)) ⊆
            tsupport (A.obstacle m) ∪ tsupport (B.obstacle m) :=
          tsupport_binop_subset max (max_self 0) _ _
        change tsupport (ξ m) ⊆ A.support ∪ B.support
        have hxi : ξ m = fun z => max (A.obstacle m z) (B.obstacle m z) :=
          funext (hξeq m)
        rw [hxi]
        exact hbin.trans (union_subset
          ((A.properties m).2.2.1.trans subset_union_left)
          ((B.properties m).2.2.1.trans subset_union_right))
  have hOuterSupport (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      (outerMeasure c m).support ⊆ {z : U | z.val ∈ N} := by
    exact (hOuterSupportSource c m).trans (by
      intro z hz
      exact hOuterSourceSubset c m hz)

  have hAcolSubset (m : ℕ) : A.collars m ⊆ A.support := by
    rcases A.properties m with ⟨_, _, hts, hcollar, _, _, _⟩
    rw [hcollar]
    exact hts
  have hBcolSubset (m : ℕ) : B.collars m ⊆ B.support := by
    rcases B.properties m with ⟨_, _, hts, hcollar, _, _, _⟩
    rw [hcollar]
    exact hts
  have hCollarSetSubsetN (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialCollar A.collars B.collars L_m c m ⊆ N := by
    rw [hN]
    cases c with
    | retained => exact (hAcolSubset m).trans subset_union_left
    | added => exact (hBcolSubset m).trans subset_union_right
    | union =>
        rw [_root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialCollar, hLdef m]
        exact union_subset ((hAcolSubset m).trans subset_union_left)
          ((hBcolSubset m).trans subset_union_right)

  have hKsubsetSupport : d.compactSet ⊆ A.support := by
    rcases A.properties 0 with ⟨_, _, hts, hcollar, _, hinterior, _⟩
    intro z hz
    have hz' := interior_subset (hinterior hz)
    rw [hcollar] at hz'
    exact hts hz'
  have hFsubsetSupport : F ⊆ B.support := by
    rcases B.properties 0 with ⟨_, _, hts, hcollar, _, hinterior, _⟩
    intro z hz
    have hz' := interior_subset (hinterior hz)
    rw [hcollar] at hz'
    exact hts hz'
  have hLimitSetSubsetN (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.outerPotentialSet d.compactSet F c ⊆ N := by
    rw [hN]
    cases c with
    | retained => exact hKsubsetSupport.trans subset_union_left
    | added => exact hFsubsetSupport.trans subset_union_right
    | union =>
        change d.compactSet ∪ F ⊆ A.support ∪ B.support
        exact Set.union_subset (hKsubsetSupport.trans subset_union_left)
          (hFsubsetSupport.trans subset_union_right)
  have hCollarCompactSubsetN (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      (collarDatum c m).compactSet ⊆ N := by
    rw [hCollarDatum c m |>.2.2.2.2]
    exact hCollarSetSubsetN c m
  have hLimitCompactSubsetN (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      (limitDatum c).compactSet ⊆ N := by
    rw [hLimitDatum c |>.2.2.2.2]
    exact hLimitSetSubsetN c

  have hCollarSupport (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) (m : ℕ) :
      (collarMeasure c m).support ⊆ {z : U | z.val ∈ N} := by
    have hprovider := (PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p hp
      (collarDatum c m)).2.1
    have hcompactSupport : (collarMeasure c m).support ⊆
        {z : U | z.val ∈ (collarDatum c m).compactSet} := by
      change (transportMeasure (hCollarCarrierEq c m)
        (GeneralReference.continuationMeasure hn p hp (collarDatum c m))).support ⊆ _
      exact transport_support_subset (hCollarCarrierEq c m)
        (GeneralReference.continuationMeasure hn p hp (collarDatum c m))
        (collarDatum c m).compactSet hprovider
    exact hcompactSupport.trans (by
      intro z hz
      exact hCollarCompactSubsetN c m hz)
  have hLimitSupport (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :
      (limitMeasure c).support ⊆ {z : U | z.val ∈ N} := by
    have hprovider := (PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p hp
      (limitDatum c)).2.1
    have hcompactSupport : (limitMeasure c).support ⊆
        {z : U | z.val ∈ (limitDatum c).compactSet} := by
      change (transportMeasure (hLimitCarrierEq c)
        (GeneralReference.continuationMeasure hn p hp (limitDatum c))).support ⊆ _
      exact transport_support_subset (hLimitCarrierEq c)
        (GeneralReference.continuationMeasure hn p hp (limitDatum c))
        (limitDatum c).compactSet hprovider
    exact hcompactSupport.trans (by
      intro z hz
      exact hLimitCompactSubsetN c hz)

  have hOuterSupplier (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :=
    _root_.PParabolic.Capacity.Internal.tendsto_vaguely_of_local_ae_limit hn hp U hU
      (outerValue c) (outerGradient c) (limitValue c) (hOuterWeak c)
      (hOuterBoundsCompact c) (hOuterRealAE c) (limitMeasure c)
      (fun m => outerMeasure c m) (hLimitRiesz c) (hOuterRiesz c)
  choose outerLimitGradient hOuterResult using hOuterSupplier

  have hCollarSupplier (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily) :=
    _root_.PParabolic.Capacity.Internal.tendsto_vaguely_of_local_ae_limit hn hp U hU
      (collarValue c) (collarGradient c) (limitValue c) (hCollarWeak c)
      (hCollarBoundsCompact c) (hCollarRealAE c) (limitMeasure c)
      (fun m => collarMeasure c m) (hLimitRiesz c) (hCollarRiesz c)
  choose collarLimitGradient hCollarResult using hCollarSupplier

  have hLimitGradientAE (H : Space n × ℝ → HilbertVec n)
      (c : _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.OuterPotentialFamily)
      (hH : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (limitValue c) H) :
      H =ᵐ[volume.restrict U] limitGradient c := by
    obtain ⟨_, _, _, _, huniq⟩ :=
      Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU
        (limitValue c) (hLimitWeak c).1.localBochnerSobolev
    exact (huniq H hH.1 hH.2).1.symm.trans
      (huniq (limitGradient c) ((hLimitWeak c).1.coherent.1)
        ((hLimitWeak c).1.coherent.2)).1

  refine ⟨{
    commonSupport := N
    commonSupport_eq := hN
    commonSupport_compact := hNcompact
    commonSupport_subset := hNV
    commonSupport_continuation := hNU
    obstacle := ξ
    collars := L_m
    obstacle_eq := hξeq
    collars_eq := hLdef
    outerDatum := outerDatum
    collarDatum := collarDatum
    limitDatum := limitDatum
    outerValue := outerValue
    outerGradient := outerGradient
    collarValue := collarValue
    collarGradient := collarGradient
    limitValue := limitValue
    limitGradient := limitGradient
    outerDatum_function := hOuterDatumFunction
    outerWeak := hOuterWeak
    outerRep := hOuterRep
    collarWeak := hCollarWeak
    collarRep := hCollarRep
    limitWeak := hLimitWeak
    limitRep := hLimitRep
    collarDomain := fun c m => (hCollarDatum c m).1
    collarBottom := fun c m => (hCollarDatum c m).2.1
    collarTop := fun c m => (hCollarDatum c m).2.2.1
    collarHeight := fun c m => (hCollarDatum c m).2.2.2.1
    collarCarrierEq := hCollarCarrierEq
    collarCompactSet := fun c m => (hCollarDatum c m).2.2.2.2
    limitDomain := fun c => (hLimitDatum c).1
    limitBottom := fun c => (hLimitDatum c).2.1
    limitTop := fun c => (hLimitDatum c).2.2.1
    limitHeight := fun c => (hLimitDatum c).2.2.2.1
    limitCarrierEq := hLimitCarrierEq
    limitCompactSet := fun c => (hLimitDatum c).2.2.2.2
    outerAELimit := hOuterAE
    collarAELimit := hCollarAE
    outerLocalBounds := hOuterBoundsCompact
    collarLocalBounds := hCollarBoundsCompact
    outerMeasure := outerMeasure
    collarMeasure := collarMeasure
    limitMeasure := limitMeasure
    outerMeasureRecipe := fun c m => rfl
    collarMeasureRecipe := fun c m => rfl
    limitMeasureRecipe := fun c => rfl
    outerRiesz := hOuterRiesz
    collarRiesz := hCollarRiesz
    limitRiesz := hLimitRiesz
    outerLimitGradient := outerLimitGradient
    outerLimitGradient_coherent := fun c => (hOuterResult c).1
    outerLimitGradient_ae_eq := fun c => hLimitGradientAE (outerLimitGradient c) c (hOuterResult c).1
    collarLimitGradient := collarLimitGradient
    collarLimitGradient_coherent := fun c => (hCollarResult c).1
    collarLimitGradient_ae_eq := fun c => hLimitGradientAE (collarLimitGradient c) c (hCollarResult c).1
    outerSignedTestLimit := fun c φ => ((hOuterResult c).2.2.2.1 φ).1
    collarSignedTestLimit := fun c φ => ((hCollarResult c).2.2.2.1 φ).1
    outerVague := fun c f => (hOuterResult c).2.2.2.2.2 f
    collarVague := fun c f => (hCollarResult c).2.2.2.2.2 f
    outerSupport := hOuterSupport
    collarSupport := hCollarSupport
    limitSupport := hLimitSupport
  }⟩


end PParabolic.Internal.TierC.CapacityAddedTimeSlice
