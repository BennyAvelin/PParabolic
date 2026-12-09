/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.TotalMassLimit
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.MixedOuterLimit
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.SourceFreeUniformLimit
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.JumpMeasure
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.BallIndicatorApproximation
import PParabolic.Existence.Evolution.HomogeneousSemigroup
import PParabolic.GeneralReference.Capacity.DatumExtensionality
import PParabolic.GeneralReference.Obstacle.DatumExtensionality
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.Proof
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Capacity.RieszMeasure.VagueLimit
import PParabolic.Regularity.Degenerate.TraceQuarterProofSteps

/-! Mixed compact-obstacle limits with an inserted time slice. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open Filter
open scoped Topology ENNReal CompactlySupported
namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
the measure added on the fixed time slice by the canonical mixed construction. -/
def mixedSliceMeasure {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (F : Set (Space n))
    (hF : F ⊆ D.carrier) (v : Space n × ℝ → ℝ) :
    Measure (GeneralReference.continuation D b) := by
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation D b
  let μD : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  let i : F → Ω := fun x => ⟨(x.val,T), ⟨hF x.property,hbT⟩⟩
  let νbase : Measure F := Measure.comap (Subtype.val : F → Space n) μD
  exact Measure.map i
    (νbase.withDensity (fun x => ENNReal.ofReal (a - v (i x).val)))

private theorem mixed_mass_slice_support {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ) (hbT : b < T)
    (F : Set (Space n)) (hFcompact : IsCompact F) (hF : F ⊆ D.carrier)
    (v : Space n × ℝ → ℝ) :
    (mixedSliceMeasure D b T a hbT F hF v).support ⊆
      {z : GeneralReference.continuation D b | z.val ∈ F ×ˢ ({T} : Set ℝ)} := by
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation D b
  let i : F → Ω := fun x => ⟨(x.val,T), ⟨hF x.property,hbT⟩⟩
  have hi : Continuous i :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hIcompact : IsCompact (Set.range i) :=
    @isCompact_range _ _ inferInstance inferInstance
      (isCompact_iff_compactSpace.mp hFcompact) i hi
  have hIclosed : IsClosed (Set.range i) := hIcompact.isClosed
  have hnull : mixedSliceMeasure D b T a hbT F hF v
      (Set.range i)ᶜ = 0 := by
    unfold mixedSliceMeasure
    rw [Measure.map_apply hi.measurable hIclosed.isOpen_compl.measurableSet]
    simp [i]
  have hsupp := Measure.support_subset_of_isClosed hIclosed hnull
  refine hsupp.trans ?_
  intro z hz
  rcases hz with ⟨x, rfl⟩
  change (x.val,T) ∈ F ×ˢ ({T} : Set ℝ)
  exact ⟨x.property, by simp⟩

set_option linter.style.haveILetI false in
private theorem mixed_mass_slice_total_tendsto {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ) (hbT : b < T)
    (F : Set (Space n)) (hFcompact : IsCompact F) (hF : F ⊆ D.carrier)
    (v : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ)
    (hvcont : ∀ m, ContinuousOn (v m) (GeneralReference.continuation D b))
    (hvbounds : ∀ m z, z ∈ GeneralReference.continuation D b →
      0 ≤ v m z ∧ v m z ≤ a)
    (hconv : TendstoUniformlyOn (fun m z => v m z) w atTop
      (F ×ˢ ({T} : Set ℝ))) :
    Tendsto
      (fun m => (mixedSliceMeasure D b T a hbT F hF (v m)) Set.univ)
      atTop
      (𝓝 ((mixedSliceMeasure D b T a hbT F hF w) Set.univ)) := by
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation D b
  let μD : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  let i : F → Ω := fun x => ⟨(x.val,T), ⟨hF x.property,hbT⟩⟩
  let νbase : Measure F := Measure.comap (Subtype.val : F → Space n) μD
  let density (u : Space n × ℝ → ℝ) : F → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (a - u (i x).val)
  have hFmeas : MeasurableSet F := hFcompact.measurableSet
  have hi : Continuous i :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  letI c10sMixedMassFiniteSpatial : IsFiniteMeasure μD :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hbaseUniv : νbase Set.univ = μD F := by
    dsimp [νbase]
    rw [comap_subtype_coe_apply hFmeas μD Set.univ]
    simp
  have hbaseUnivFinite : νbase Set.univ < ⊤ := by
    rw [hbaseUniv]
    exact measure_lt_top μD F
  have hbaseFinite : ∫⁻ x : F, ENNReal.ofReal a ∂νbase < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbaseUnivFinite
  have hbaseMeas (u : Space n × ℝ → ℝ) (hu : ContinuousOn u Ω) :
      AEMeasurable (density u) νbase := by
    have hcomp : ContinuousOn (fun x : F => u (i x).val) Set.univ := by
      exact hu.comp (continuous_subtype_val.comp hi).continuousOn
        (fun x _ => (i x).property)
    have hcont : Continuous (fun x : F => u (i x).val) :=
      continuousOn_univ.mp hcomp
    exact (ENNReal.continuous_ofReal.comp
      (continuous_const.sub hcont)).measurable.aemeasurable
  have hbaseLim (x : F) :
      Tendsto (fun m => density (v m) x) atTop (𝓝 (density w x)) := by
    have hxS : (x.val,T) ∈ F ×ˢ ({T} : Set ℝ) := by simp
    have hxv : Tendsto (fun m => v m (i x).val) atTop (𝓝 (w (i x).val)) := by
      exact hconv.tendsto_at (by change (x.val,T) ∈ F ×ˢ ({T} : Set ℝ); exact hxS)
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hxv)
  have hbaseBound (m : ℕ) : density (v m) ≤ᵐ[νbase] fun _ => ENNReal.ofReal a := by
    apply ae_of_all
    intro x
    apply ENNReal.ofReal_le_ofReal
    have h := hvbounds m (i x).val (i x).property
    linarith
  have hlintegral := tendsto_lintegral_of_dominated_convergence'
    (fun _ : F => ENNReal.ofReal a)
    (fun m => hbaseMeas (v m) (hvcont m)) hbaseBound
    (ne_of_lt hbaseFinite) (ae_of_all _ hbaseLim)
  have hsliceTotal (u : Space n × ℝ → ℝ) :
      (mixedSliceMeasure D b T a hbT F hF u) Set.univ =
        ∫⁻ x : F, density u x ∂νbase := by
    calc
      (mixedSliceMeasure D b T a hbT F hF u) Set.univ =
          (νbase.withDensity (fun x => ENNReal.ofReal (a - u (i x).val)))
            (i ⁻¹' Set.univ) := by
        rw [mixedSliceMeasure, Measure.map_apply hi.measurable MeasurableSet.univ]
      _ = ∫⁻ x : F, density u x ∂νbase := by
        rw [preimage_univ, withDensity_apply _ MeasurableSet.univ]
        simp [density]
  simpa only [hsliceTotal] using hlintegral

private theorem mixed_mass_slice_measure_congr {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ) (hbT : b < T)
    (F : Set (Space n)) (hF : F ⊆ D.carrier)
    {u v : Space n × ℝ → ℝ}
    (huv : EqOn u v (GeneralReference.continuation D b)) :
    mixedSliceMeasure D b T a hbT F hF u =
      mixedSliceMeasure D b T a hbT F hF v := by
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation D b
  let μD : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  let i : F → Ω := fun x => ⟨(x.val,T), ⟨hF x.property,hbT⟩⟩
  let νbase : Measure F := Measure.comap (Subtype.val : F → Space n) μD
  have hdensity : (fun x : F => ENNReal.ofReal (a - u (i x).val)) =ᵐ[νbase]
      (fun x : F => ENNReal.ofReal (a - v (i x).val)) := by
    filter_upwards [] with x
    exact congrArg (fun r : ℝ => ENNReal.ofReal (a-r))
      (huv (i x).property)
  change Measure.map i (νbase.withDensity
      (fun x => ENNReal.ofReal (a - u (i x).val))) =
    Measure.map i (νbase.withDensity
      (fun x => ENNReal.ofReal (a - v (i x).val)))
  congr 1
  exact withDensity_congr_ae hdensity

private theorem mixed_mass_future_eq {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (T : ℝ)
    (q₁ q₂ : Space n × ℝ → ℝ)
    (g₁ g₂ : FunctionSpaces.ValueLp D.carrier)
    (hg : (g₁ : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      (g₂ : Space n → ℝ))
    (hp₁ : IsPParabolic p (D.carrier ×ˢ Ioi T) q₁)
    (hp₂ : IsPParabolic p (D.carrier ×ˢ Ioi T) q₂)
    (hsec₁ : ∀ t (ht : T < t), (fun x => q₁ (x,t)) =ᵐ[
      FunctionSpaces.spatialMeasure D.carrier]
      _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
        ⟨t - T, sub_nonneg.mpr ht.le⟩ g₁)
    (hsec₂ : ∀ t (ht : T < t), (fun x => q₂ (x,t)) =ᵐ[
      FunctionSpaces.spatialMeasure D.carrier]
      _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
        ⟨t - T, sub_nonneg.mpr ht.le⟩ g₂) :
    EqOn q₁ q₂ (D.carrier ×ˢ Ioi T) := by
  have hclass : g₁ = g₂ := Lp.ext hg
  intro z hz
  have ht : T < z.2 := hz.2
  have hsection : (fun x => q₁ (x,z.2)) =ᵐ[
      FunctionSpaces.spatialMeasure D.carrier]
      (fun x => q₂ (x,z.2)) := by
    filter_upwards [hsec₁ z.2 ht, hsec₂ z.2 ht] with x hx₁ hx₂
    calc
      q₁ (x,z.2) = _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨z.2 - T, sub_nonneg.mpr ht.le⟩ g₁ x := hx₁
      _ = _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨z.2 - T, sub_nonneg.mpr ht.le⟩ g₂ x := by rw [hclass]
      _ = q₂ (x,z.2) := hx₂.symm
  have hcont₁ : ContinuousOn (fun x => q₁ (x,z.2)) D.carrier := by
    exact hp₁.1.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨hx, ht⟩)
  have hcont₂ : ContinuousOn (fun x => q₂ (x,z.2)) D.carrier := by
    exact hp₂.1.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨hx, ht⟩)
  have hpoint := Measure.eqOn_open_of_ae_eq hsection D.geometry.1 hcont₁ hcont₂
  exact hpoint hz.1

private theorem mixed_mass_continuation_rep_eq {n : ℕ} (p : Exponent)
    {d : GeneralReference.CapacityDatum n}
    {d₁ d₂ : GeneralReference.CapacityDatum n}
    (hd : d₁ = d₂)
    (hD₁ : d₁.domain = d.domain) (hb₁ : d₁.bottom = d.bottom)
    (hD₂ : d₂.domain = d.domain) (hb₂ : d₂.bottom = d.bottom)
    {u v : Space n × ℝ → ℝ}
    (hu : ∀ z : GeneralReference.continuation d₁.domain d₁.bottom,
      (u z.val : EReal) = GeneralReference.balayage p d₁.domain d₁.bottom
        (GeneralReference.compactObstacle d₁) z)
    (hv : ∀ z : GeneralReference.continuation d₂.domain d₂.bottom,
      (v z.val : EReal) = GeneralReference.balayage p d₂.domain d₂.bottom
        (GeneralReference.compactObstacle d₂) z) :
    EqOn u v (GeneralReference.continuation d.domain d.bottom) := by
  cases hd
  intro z hz
  have hz₁ : z ∈ GeneralReference.continuation d₁.domain d₁.bottom := by
    change z.1 ∈ d₁.domain.carrier ∧ d₁.bottom < z.2
    rw [hD₁, hb₁]
    exact hz
  have hz₂ : z ∈ GeneralReference.continuation d₁.domain d₁.bottom := by
    change z.1 ∈ d₁.domain.carrier ∧ d₁.bottom < z.2
    rw [hD₂, hb₂]
    exact hz
  let z₁ : GeneralReference.continuation d₁.domain d₁.bottom := ⟨z,hz₁⟩
  let z₂ : GeneralReference.continuation d₁.domain d₁.bottom := ⟨z,hz₂⟩
  have hzEq : z₁ = z₂ := Subtype.ext rfl
  have hbal : GeneralReference.balayage p d₁.domain d₁.bottom
      (GeneralReference.compactObstacle d₁) z₁ =
      GeneralReference.balayage p d₁.domain d₁.bottom
        (GeneralReference.compactObstacle d₁) z₂ := by
    cases hzEq
    rfl
  apply EReal.coe_injective
  exact (hu z₁).trans (hbal.trans (hv z₂).symm)

/- its fixed limit -/
/-- The fixed-family conclusion for 
(arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
structure MixedMassLimitData {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (T : ℝ)
    (hT : T ∈ Ioo d.bottom d.top) (F : Set (Space n))
    (hF : F ⊆ d.domain.carrier) where
  V : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  hV : IsOpen V
  hVQ : V ⊆ GeneralReference.cylinder d.toReferenceCylinder
  hKV : d.compactSet ⊆ V
  hScompact : IsCompact (F ×ˢ ({T} : Set ℝ))
  hSV : (F ×ˢ ({T} : Set ℝ)) ⊆ V
  A : OuterObstacleData d.domain d.bottom d.compactSet V d.height
  oldSupportBefore : A.support ⊆ {z | z.2 < T}
  B : OuterObstacleData d.domain d.bottom
    (F ×ˢ ({T} : Set ℝ)) V d.height
  total : TotalMassLimitData hn p hp d (F ×ˢ ({T} : Set ℝ)) V
    hScompact hV hVQ hKV hSV A B
  oldDatum : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom
  oldDatum_function : ∀ m, (oldDatum m).function = A.obstacle m
  oldValue : ℕ → Space n × ℝ → ℝ
  oldLimitValue : Space n × ℝ → ℝ
  oldUniform : ∀ E : Set (Space n × ℝ), IsCompact E →
    E ⊆ GeneralReference.continuation d.domain d.bottom \ A.support →
    TendstoUniformlyOn oldValue oldLimitValue atTop E
  oldValue_eq : ∀ m (z : GeneralReference.continuation d.domain d.bottom),
    oldValue m z.val = total.rieszVague.outerValue .retained m z.val
  oldLimitValue_eq : EqOn oldLimitValue (total.rieszVague.limitValue .retained)
    (GeneralReference.continuation d.domain d.bottom)
  mixedDatum : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom
  mixedDatumFunction : ∀ m z, (mixedDatum m).function z =
    max (A.obstacle m z)
      (d.height * (F ×ˢ ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z)
  mixedValue : ℕ → Space n × ℝ → ℝ
  mixedPotentialRep : ∀ m (z : GeneralReference.continuation d.domain d.bottom),
    mixedValue m z.val = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
      (mixedDatum m) z
  mixedLimitDatum : GeneralReference.CapacityDatum n
  mixedLimitDatum_eq : mixedLimitDatum = total.rieszVague.limitDatum .union
  mixedLimitValue : Space n × ℝ → ℝ
  mixedLimitValue_eq : EqOn mixedLimitValue (total.rieszVague.limitValue .union)
    (GeneralReference.continuation d.domain d.bottom)
  mixedLimitPotentialRep : ∀ z : GeneralReference.continuation
      mixedLimitDatum.domain mixedLimitDatum.bottom,
    (mixedLimitValue z.val : EReal) =
      GeneralReference.balayage p mixedLimitDatum.domain mixedLimitDatum.bottom
        (GeneralReference.compactObstacle mixedLimitDatum) z
  mixedGradient : ℕ → Space n × ℝ → HilbertVec n
  mixedMeasure : ℕ → Measure (GeneralReference.continuation d.domain d.bottom)
  mixedWeak : ∀ m, IsWeakSupersolutionWith p
    (GeneralReference.continuation d.domain d.bottom) (mixedValue m) (mixedGradient m)
  mixedRiesz : ∀ m, IsRieszMeasure p
    (GeneralReference.continuation d.domain d.bottom) (mixedValue m) (mixedMeasure m)
  mixedBounds : ∀ m z, z ∈ GeneralReference.continuation d.domain d.bottom →
    0 ≤ mixedValue m z ∧ mixedValue m z ≤ d.height
  mixedAELimit : ∀ᵐ z ∂volume.restrict
      (GeneralReference.continuation d.domain d.bottom),
    Tendsto (fun m => mixedValue m z) atTop (𝓝 (mixedLimitValue z))
  measure_decomposition : ∀ m,
    mixedMeasure m = total.rieszVague.outerMeasure .retained m +
      mixedSliceMeasure d.domain d.bottom T d.height hT.1 F hF
        (total.rieszVague.outerValue .retained m)
  common_support : ∀ m,
    (mixedMeasure m).support ⊆
      {z : GeneralReference.continuation d.domain d.bottom |
        z.val ∈ total.rieszVague.commonSupport}
  limit_support :
    (total.rieszVague.limitMeasure .union).support ⊆
      {z : GeneralReference.continuation d.domain d.bottom |
        z.val ∈ total.rieszVague.commonSupport}
  mixedLimitRiesz : IsRieszMeasure p
    (GeneralReference.continuation d.domain d.bottom) mixedLimitValue
    (total.rieszVague.limitMeasure .union)
  limitGradient : Space n × ℝ → HilbertVec n
  coherentGradient : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
    (GeneralReference.continuation d.domain d.bottom)
    (total.rieszVague.limitValue .union) limitGradient
  sequenceSignedTests : ∀ m (φ : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom)),
    Integrable (Equation.LocalEnergy.Weak.weakIntegrand p (mixedValue m)
      (mixedGradient m) φ.val)
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
    Integrable (fun z : GeneralReference.continuation d.domain d.bottom => φ.val z.val)
      (mixedMeasure m) ∧
    (∫ z in GeneralReference.continuation d.domain d.bottom,
      Equation.LocalEnergy.Weak.weakIntegrand p (mixedValue m) (mixedGradient m) φ.val z) =
      ∫ z : GeneralReference.continuation d.domain d.bottom, φ.val z.val ∂(mixedMeasure m)
  limitSignedTests : ∀ (φ : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom)),
    Integrable (Equation.LocalEnergy.Weak.weakIntegrand p
      (total.rieszVague.limitValue .union) limitGradient φ.val)
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
    Integrable (fun z : GeneralReference.continuation d.domain d.bottom => φ.val z.val)
      (total.rieszVague.limitMeasure .union) ∧
    (∫ z in GeneralReference.continuation d.domain d.bottom,
      Equation.LocalEnergy.Weak.weakIntegrand p (total.rieszVague.limitValue .union)
        limitGradient φ.val z) =
      ∫ z : GeneralReference.continuation d.domain d.bottom, φ.val z.val
        ∂(total.rieszVague.limitMeasure .union)
  signedTestConvergence : ∀ (φ : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom)),
    Tendsto (fun m => ∫ z in GeneralReference.continuation d.domain d.bottom,
      Equation.LocalEnergy.Weak.weakIntegrand p (mixedValue m) (mixedGradient m) φ.val z)
      atTop (𝓝 (∫ z in GeneralReference.continuation d.domain d.bottom,
        Equation.LocalEnergy.Weak.weakIntegrand p (total.rieszVague.limitValue .union)
          limitGradient φ.val z)) ∧
    Tendsto (fun m => ∫ z : GeneralReference.continuation d.domain d.bottom,
      φ.val z.val ∂(mixedMeasure m)) atTop
      (𝓝 (∫ z : GeneralReference.continuation d.domain d.bottom, φ.val z.val
        ∂(total.rieszVague.limitMeasure .union)))
  vague : ∀ f : C_c(GeneralReference.continuation d.domain d.bottom, ℝ),
    Tendsto (fun m => ∫ z : GeneralReference.continuation d.domain d.bottom,
      f z ∂(mixedMeasure m)) atTop
      (𝓝 (∫ z : GeneralReference.continuation d.domain d.bottom,
        f z ∂(total.rieszVague.limitMeasure .union)))
  commonMass : CommonSupportMassLimit
    (fun m => mixedMeasure m) (total.rieszVague.limitMeasure .union)
    {z : GeneralReference.continuation d.domain d.bottom |
      z.val ∈ total.rieszVague.commonSupport}
  mass_jump :
    (total.rieszVague.limitMeasure .union) Set.univ =
      (total.rieszVague.limitMeasure .retained) Set.univ +
        (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F hF
          (total.rieszVague.limitValue .retained)) Set.univ

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
the mixed source sequence has one fixed-support vague limit, common cutoff,
and exact limiting total-mass jump. -/
theorem mixed_mass_limit {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (T : ℝ)
    (hT : T ∈ Ioo d.bottom d.top)
    (hKbefore : ∀ z ∈ d.compactSet, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ⊆
      d.domain.carrier) :
    Nonempty (MixedMassLimitData hn p hp d T hT
      (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ) hF) := by
  let F : Set (Space n) := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
  let S : Set (Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
  let V : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (HilbertVec.ofVec x₀) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  obtain ⟨A, oldDatum, q, w, hAstrict, hOldFunction, hOldRep, hWRep,
      hSourceFreeOpen, hSfree, hSourceFreeCompact, hUniform⟩ :=
    source_free_uniform hn p hp d T hT hKbefore F
      hFcompact
      (by simpa [F] using hF)
  obtain ⟨B, ξ, outerDatum, outerValue, limitDatum, limitValue, mixedDatum,
      mixedValue, hOuterFunction, hOuterRep, hMixedFunction, hSupport, hSuper,
      hMixedRep, hPast, hFuture, hDom, hBot, hTop, hHeight, hCompact, hLimit,
      hReg, hAE⟩ := mixed_outer_limit_of_outer hn p hp d T hT x₀ ρ hF A hAstrict
  have hVopen : IsOpen V := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hVQ : V ⊆ GeneralReference.cylinder d.toReferenceCylinder := by rfl
  have hKV : d.compactSet ⊆ V := by simpa [V] using d.subset
  have hSV : S ⊆ V := by
    rintro z ⟨hx, ht⟩
    have htT : z.2 = T := by simpa using ht
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top
    have hxD : z.1 ∈ d.domain.carrier := hF hx
    rw [htT]
    exact ⟨hxD, hT⟩
  have hScompact : IsCompact S := by
    dsimp [S]
    exact hFcompact.prod isCompact_singleton
  obtain ⟨R⟩ := total_mass_limit hn p hp d S V hScompact hVopen hVQ hKV hSV A B
  have hScommon : S ⊆ R.rieszVague.commonSupport := by
    rw [R.rieszVague.commonSupport_eq]
    intro z hz
    right
    have hzCollar : z ∈ B.collars 0 := interior_subset
      ((B.properties 0).2.2.2.2.2.1 hz)
    have hzTsupport : z ∈ tsupport (B.obstacle 0) := by
      rw [← (B.properties 0).2.2.2.1]
      exact hzCollar
    exact (B.properties 0).2.2.1 hzTsupport
  have hdatum : limitDatum .union = R.rieszVague.limitDatum .union :=
    _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
      (hDom.trans (R.rieszVague.limitDomain .union).symm)
      (hBot.trans (R.rieszVague.limitBottom .union).symm)
      (hTop.trans (R.rieszVague.limitTop .union).symm)
      (hHeight.trans (R.rieszVague.limitHeight .union).symm)
      (by simpa [outerPotentialSet] using
        hCompact.trans (R.rieszVague.limitCompactSet .union).symm)
  have hOldDatumEq (m : ℕ) : outerDatum .retained m = oldDatum m :=
    _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
      ((hOuterFunction .retained m).trans (hOldFunction m).symm)
  have hOldValueEq (m : ℕ)
      (z : GeneralReference.continuation d.domain d.bottom) :
      q m z.val = outerValue .retained m z.val := by
    calc
      q m z.val = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
          (oldDatum m) z := hOldRep m z
      _ = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
          (outerDatum .retained m) z := by rw [hOldDatumEq m]
      _ = outerValue .retained m z.val := (hOuterRep .retained m z).symm
  have hOuterDatumREq (m : ℕ) :
      outerDatum .retained m = R.rieszVague.outerDatum .retained m := by
    apply _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function
    rw [hOuterFunction .retained m,
      R.rieszVague.outerDatum_function .retained m]
    simp [outerPotentialFunction]
  have hOuterValueREq (m : ℕ)
      (z : GeneralReference.continuation d.domain d.bottom) :
      outerValue .retained m z.val = R.rieszVague.outerValue .retained m z.val := by
    have hRObstacle :
        (fun z : GeneralReference.continuation d.domain d.bottom =>
          R.rieszVague.outerValue .retained m z.val) =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (R.rieszVague.outerDatum .retained m) :=
      (GeneralReference.obstaclePotential_characterization hn p hp d.domain d.bottom
        (R.rieszVague.outerDatum .retained m)
        (fun z => R.rieszVague.outerValue .retained m z.val)).1
        (R.rieszVague.outerRep .retained m)
    calc
      outerValue .retained m z.val =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (outerDatum .retained m) z := hOuterRep .retained m z
      _ = GeneralReference.obstaclePotential hn p hp d.domain d.bottom
          (R.rieszVague.outerDatum .retained m) z := by rw [hOuterDatumREq m]
      _ = R.rieszVague.outerValue .retained m z.val := (congrFun hRObstacle z).symm
  have hOldValueREq (m : ℕ)
      (z : GeneralReference.continuation d.domain d.bottom) :
      q m z.val = R.rieszVague.outerValue .retained m z.val :=
    (hOldValueEq m z).trans (hOuterValueREq m z)
  have hRetainedDatum : R.rieszVague.limitDatum .retained = d :=
    _root_.PParabolic.GeneralReference.CapacityDatum.ext_of_data
      (R.rieszVague.limitDomain .retained)
      (R.rieszVague.limitBottom .retained)
      (R.rieszVague.limitTop .retained)
      (R.rieszVague.limitHeight .retained)
      (by simpa [outerPotentialSet] using
        R.rieszVague.limitCompactSet .retained)
  have hOldLimitEq : EqOn w (R.rieszVague.limitValue .retained)
      (GeneralReference.continuation d.domain d.bottom) := by
    have hWEquality : (fun z : GeneralReference.continuation d.domain d.bottom => w z.val) =
        GeneralReference.continuationPotential hn p hp d := funext hWRep
    have hrepOld :=
      (GeneralReference.continuationPotential_characterization hn p hp d
        (fun z => w z.val)).2 hWEquality
    exact mixed_mass_continuation_rep_eq p hRetainedDatum.symm rfl rfl
      (R.rieszVague.limitDomain .retained) (R.rieszVague.limitBottom .retained)
      hrepOld (R.rieszVague.limitRep .retained)
  have hΩopen : IsOpen (GeneralReference.continuation d.domain d.bottom) := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hOldContinuous (m : ℕ) :
      ContinuousOn (q m) (GeneralReference.continuation d.domain d.bottom) := by
    have hqBal : ∀ z : GeneralReference.continuation d.domain d.bottom,
        (q m z.val : EReal) =
          GeneralReference.balayage p d.domain d.bottom (oldDatum m) z :=
      (GeneralReference.obstaclePotential_characterization hn p hp d.domain d.bottom
        (oldDatum m) (fun z => q m z.val)).2 (funext (hOldRep m))
    obtain ⟨v, hvBal, hvcont⟩ :=
      balayage_continuousOn hn p hp d.domain d.bottom (oldDatum m)
        ((hOldFunction m).symm ▸ (A.properties m).1)
    have hEq : EqOn (q m) v (GeneralReference.continuation d.domain d.bottom) := by
      intro z hz
      let zΩ : GeneralReference.continuation d.domain d.bottom := ⟨z,hz⟩
      apply EReal.coe_injective
      exact (hqBal zΩ).trans (hvBal zΩ).symm
    exact hvcont.congr hEq
  have hOldBounds (m : ℕ) : ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
      0 ≤ q m z ∧ q m z ≤ d.height := by
    have hqBal : ∀ z : GeneralReference.continuation d.domain d.bottom,
        (q m z.val : EReal) =
          GeneralReference.balayage p d.domain d.bottom (oldDatum m) z :=
      (GeneralReference.obstaclePotential_characterization hn p hp d.domain d.bottom
        (oldDatum m) (fun z => q m z.val)).2 (funext (hOldRep m))
    obtain ⟨v, hvBal, _, _, hnonneg, hupper, _, _, _⟩ :=
      balayage_properties hn p hp d.domain d.bottom (oldDatum m)
    have hqv (z : GeneralReference.continuation d.domain d.bottom) :
        q m z.val = v z.val := by
      apply EReal.coe_injective
      exact (hqBal z).trans (hvBal z).symm
    have holdUpper : ∀ y, (oldDatum m).function y ≤ d.height := by
      intro y
      rw [hOldFunction m]
      exact (A.properties m).2.2.2.2.2.2 y |>.2
    intro z hz
    let zΩ : GeneralReference.continuation d.domain d.bottom := ⟨z,hz⟩
    rw [hqv zΩ]
    exact ⟨hnonneg z hz, hupper d.height holdUpper z hz⟩
  have hPaste (m : ℕ) : ∃ (Ureal : Space n × ℝ → ℝ)
      (HW : Space n × ℝ → HilbertVec n)
      (μ : Measure (GeneralReference.continuation d.domain d.bottom)),
      EqOn Ureal (mixedValue m) (GeneralReference.continuation d.domain d.bottom) ∧
      IsWeakSupersolutionWith p (GeneralReference.continuation d.domain d.bottom)
        (mixedValue m) HW ∧
      IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) (mixedValue m) μ ∧
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        0 ≤ mixedValue m z ∧ mixedValue m z ≤ d.height) ∧
      μ = R.rieszVague.outerMeasure .retained m +
        mixedSliceMeasure d.domain d.bottom T d.height
          hT.1 F (by simpa [F] using hF) (outerValue .retained m) ∧
      μ.support ⊆ {z : GeneralReference.continuation d.domain d.bottom |
        z.val ∈ R.rieszVague.commonSupport} := by
    classical
    let ψ := outerDatum .retained m
    have hψfunc : ψ.function = A.obstacle m := by
      simpa [ψ, outerPotentialFunction] using hOuterFunction .retained m
    have hψcont : Continuous ψ.function := by
      rw [hψfunc]
      exact (A.properties m).1
    have hψa : ∀ z, ψ.function z ≤ d.height := by
      intro z
      rw [hψfunc]
      exact (A.properties m).2.2.2.2.2.2 z |>.2
    have hψsupport : tsupport ψ.function ⊆ A.support := by
      rw [hψfunc]
      exact (A.properties m).2.2.1
    have hψT : ∀ z ∈ tsupport ψ.function, z.2 < T := fun z hz =>
      hAstrict (hψsupport hz)
    obtain ⟨vJ, fJ, gJ, VgJ, KgJ, G0J, qJ, UJ,
        hmatchJ, hvcontJ, hweakOldJ, hvboundsJ, hfJ, hgJ, hcohOldJ,
        hqJ, hparJ, hsectionsJ, hUJdef, hsuperJ, hUboundsJ, hcohUJ,
        hweakJ, hRieszOldJ, hRieszJ, htestsJ⟩ :=
      _root_.PParabolic.Internal.TierC.CapacityTimeSlice.jump_measure hn p hp d.domain d.bottom T d.height hT.1
        d.height_pos.le ψ hψcont hψa hψT x₀ ρ hF
    obtain ⟨gM, qM, htraceM, hparM, hsectionsM, hEqM⟩ := hFuture m
    have htraceJ : (gJ : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
        _root_.PParabolic.FunctionSpaces.heightReplacedSlice d.domain vJ T d.height F := by
      change (gJ : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
        (fun x => if _hx : x ∈ d.domain.carrier then
          let vT := vJ (x,T)
          vT + (d.height - vT) * F.indicator (fun _ => (1 : ℝ)) x else 0)
      exact hgJ
    have htraceEqual : (gJ : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
        (gM : Space n → ℝ) := by
      filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet,
        htraceJ, htraceM] with x hxD hJ hM
      have hval : vJ (x,T) = outerValue .retained m (x,T) := by
        let z : GeneralReference.continuation d.domain d.bottom :=
          ⟨(x,T), ⟨hxD, hT.1⟩⟩
        calc
          vJ (x,T) = GeneralReference.obstaclePotential hn p hp d.domain d.bottom ψ z :=
            hmatchJ z
          _ = outerValue .retained m (x,T) := (hOuterRep .retained m z).symm
      have hslice : _root_.PParabolic.FunctionSpaces.heightReplacedSlice d.domain vJ T d.height F x =
          _root_.PParabolic.FunctionSpaces.heightReplacedSlice d.domain (outerValue .retained m) T d.height F x := by
        simp [_root_.PParabolic.FunctionSpaces.heightReplacedSlice, hxD, hval]
      rw [hJ, hM, hslice]
    have hclass : gJ = gM := Lp.ext htraceEqual
    have hfutureEq : EqOn qJ qM (d.domain.carrier ×ˢ Ioi T) :=
      mixed_mass_future_eq hn p hp d.domain T qJ qM gJ gM
        htraceEqual hparJ hparM hsectionsJ hsectionsM
    have hEq : EqOn UJ (mixedValue m)
        (GeneralReference.continuation d.domain d.bottom) := by
      intro z hz
      rw [hUJdef]
      by_cases ht : T < z.2
      · simp only [if_pos ht]
        have hfuture : z ∈ d.domain.carrier ×ˢ Ioi T := ⟨hz.1, ht⟩
        calc
          qJ z = qM z := hfutureEq hfuture
          _ = mixedValue m z := (hEqM hfuture).symm
      · simp only [if_neg ht]
        have hpast := hPast m z hz (le_of_not_gt ht)
        let zΩ : GeneralReference.continuation d.domain d.bottom := ⟨z, hz⟩
        calc
          vJ z = GeneralReference.obstaclePotential hn p hp d.domain d.bottom ψ zΩ :=
            hmatchJ zΩ
          _ = outerValue .retained m z := (hOuterRep .retained m zΩ).symm
          _ = mixedValue m z := hpast.symm
    have hOldEq : ∀ z : GeneralReference.continuation d.domain d.bottom,
        vJ z.val = outerValue .retained m z.val := by
      intro z
      calc
        vJ z.val = GeneralReference.obstaclePotential hn p hp d.domain d.bottom ψ z :=
          hmatchJ z
        _ = outerValue .retained m z.val := (hOuterRep .retained m z).symm
    have hψR : ψ.function = (R.rieszVague.outerDatum .retained m).function := by
      rw [hψfunc, R.rieszVague.outerDatum_function .retained m]
      simp [outerPotentialFunction]
    have hψDatum : ψ = R.rieszVague.outerDatum .retained m :=
      _root_.PParabolic.GeneralReference.ObstacleDatum.ext_of_function hψR
    have hOldMeasure : GeneralReference.obstacleMeasure hn p hp
        d.domain d.bottom ψ = R.rieszVague.outerMeasure .retained m := by
      calc
        GeneralReference.obstacleMeasure hn p hp d.domain d.bottom ψ =
            GeneralReference.obstacleMeasure hn p hp d.domain d.bottom
              (R.rieszVague.outerDatum .retained m) := by rw [hψDatum]
        _ = R.rieszVague.outerMeasure .retained m :=
          (R.rieszVague.outerMeasureRecipe .retained m).symm
    have hSliceMeasure : mixedSliceMeasure d.domain d.bottom T d.height
          hT.1 F (by simpa [F] using hF) vJ =
        mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (outerValue .retained m) :=
      mixed_mass_slice_measure_congr d.domain d.bottom T d.height hT.1 F
        (by simpa [F] using hF) (fun z hz => hOldEq ⟨z,hz⟩)
    let HW : Space n × ℝ → HilbertVec n := fun z => if T < z.2 then KgJ z else G0J z
    let Ω : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
    let μD : Measure (Space n) := FunctionSpaces.spatialMeasure d.domain.carrier
    let i : F → Ω := fun x =>
      ⟨(x.val,T), by exact ⟨hF x.property, hT.1⟩⟩
    let νbase : Measure F := Measure.comap (Subtype.val : F → Space n) μD
    let atom (v : Space n × ℝ → ℝ) : Measure Ω :=
      Measure.map i (νbase.withDensity (fun x => ENNReal.ofReal (d.height - v (i x).val)))
    let μ : Measure Ω :=
      GeneralReference.obstacleMeasure hn p hp d.domain d.bottom ψ + atom vJ
    have hmeasureEq : μ = R.rieszVague.outerMeasure .retained m +
        mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (outerValue .retained m) := by
      calc
        μ = GeneralReference.obstacleMeasure hn p hp d.domain d.bottom ψ +
            mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
              (by simpa [F] using hF) vJ := by
          dsimp [μ, atom, mixedSliceMeasure]
        _ = R.rieszVague.outerMeasure .retained m +
            mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
              (by simpa [F] using hF) vJ := by rw [hOldMeasure]
        _ = R.rieszVague.outerMeasure .retained m +
            mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
              (by simpa [F] using hF) (outerValue .retained m) := by rw [hSliceMeasure]
    have hsupportMixed : μ.support ⊆
        {z : Ω | z.val ∈ R.rieszVague.commonSupport} := by
      rw [hmeasureEq, Measure.support_add]
      intro z hz
      rcases hz with hzold | hzslice
      · exact R.rieszVague.outerSupport .retained m hzold
      · have hslice := mixed_mass_slice_support d.domain d.bottom T d.height hT.1
          F hFcompact (by simpa [F] using hF) (outerValue .retained m) hzslice
        exact hScommon hslice
    have hweakMixed : IsWeakSupersolutionWith p Ω (mixedValue m) HW := by
      exact IsWeakSupersolutionWith.congr_on hweakJ hΩopen.measurableSet hEq
    have hRieszJ' : IsRieszMeasure p Ω UJ μ := by
      simpa [μ, atom, νbase, μD, i, Ω] using hRieszJ
    have hRieszMixed : IsRieszMeasure p Ω (mixedValue m) μ :=
      _root_.PParabolic.IsRieszMeasure.congr_on p Ω hΩopen UJ (mixedValue m)
        hEq μ hRieszJ'
    have hboundMixed : ∀ z ∈ Ω, 0 ≤ mixedValue m z ∧ mixedValue m z ≤ d.height := by
      intro z hz
      constructor
      · calc
          0 ≤ vJ z := (hUboundsJ z hz).1
          _ ≤ UJ z := (hUboundsJ z hz).2.1
          _ = mixedValue m z := hEq hz
      · calc
          mixedValue m z = UJ z := (hEq hz).symm
          _ ≤ d.height := (hUboundsJ z hz).2.2
    exact ⟨UJ, HW, μ, hEq, hweakMixed, hRieszMixed, hboundMixed,
      hmeasureEq, hsupportMixed⟩
  choose UJ HW mixedMeasure hEq hweak hRiesz hbound hmeasureEq hsupportMixed using hPaste
  have hlimitEq : EqOn (limitValue .union) (R.rieszVague.limitValue .union)
      (GeneralReference.continuation d.domain d.bottom) := by
    have hrepM :=
      (GeneralReference.continuationPotential_characterization hn p hp
        (limitDatum .union)
        (fun z => limitValue .union z.val)).2 hLimit
    exact mixed_mass_continuation_rep_eq p hdatum hDom hBot
      (R.rieszVague.limitDomain .union) (R.rieszVague.limitBottom .union)
      hrepM (R.rieszVague.limitRep .union)
  have hmixedLimitRep : ∀ z : GeneralReference.continuation
      (limitDatum .union).domain (limitDatum .union).bottom,
      (limitValue .union z.val : EReal) =
        GeneralReference.balayage p (limitDatum .union).domain (limitDatum .union).bottom
          (GeneralReference.compactObstacle (limitDatum .union)) z :=
    (GeneralReference.continuationPotential_characterization hn p hp (limitDatum .union)
      (fun z => limitValue .union z.val)).2 hLimit
  have hlimitRiesz : IsRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom)
      (limitValue .union) (R.rieszVague.limitMeasure .union) :=
    _root_.PParabolic.IsRieszMeasure.congr_on p
      (GeneralReference.continuation d.domain d.bottom) hΩopen
      (R.rieszVague.limitValue .union) (limitValue .union) hlimitEq.symm
      (R.rieszVague.limitMeasure .union) (R.rieszVague.limitRiesz .union)
  have hlim : ∀ᵐ z ∂volume.restrict
      (GeneralReference.continuation d.domain d.bottom),
      Tendsto (fun m => mixedValue m z) atTop
        (𝓝 (limitValue .union z)) := by
    filter_upwards [hAE, ae_restrict_mem hΩopen.measurableSet] with z hz hzΩ
    have hreal : Tendsto (fun m => mixedValue m z) atTop
        (𝓝 (limitValue .union z)) := EReal.tendsto_coe.mp hz
    simpa only [hlimitEq hzΩ] using hreal
  have hSliceConvQ := mixed_mass_slice_total_tendsto
    d.domain d.bottom T d.height hT.1 F hFcompact
    (by simpa [F] using hF) q w hOldContinuous hOldBounds
    (hUniform S hScompact hSfree)
  have hSliceSeqMeasureREq (m : ℕ) :
      mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
        (by simpa [F] using hF) (q m) =
      mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
        (by simpa [F] using hF) (R.rieszVague.outerValue .retained m) :=
    mixed_mass_slice_measure_congr d.domain d.bottom T d.height hT.1 F
      (by simpa [F] using hF)
      (fun z hz => hOldValueREq m ⟨z,hz⟩)
  have hSliceLimitMeasureEq :
      mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
        (by simpa [F] using hF) w =
      mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
        (by simpa [F] using hF) (R.rieszVague.limitValue .retained) :=
    mixed_mass_slice_measure_congr d.domain d.bottom T d.height hT.1 F
      (by simpa [F] using hF) hOldLimitEq
  have hSliceConvOuter :
      Tendsto
        (fun m => (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (R.rieszVague.outerValue .retained m)) Set.univ)
        atTop
        (𝓝 ((mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (R.rieszVague.limitValue .retained)) Set.univ)) := by
    have hSeqEq :
        (fun m => (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (q m)) Set.univ) =
        (fun m => (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (R.rieszVague.outerValue .retained m)) Set.univ) :=
      funext fun m => congrArg (fun μ => μ Set.univ) (hSliceSeqMeasureREq m)
    have hLimEq := congrArg (fun μ => μ Set.univ) hSliceLimitMeasureEq
    rw [hSeqEq, hLimEq] at hSliceConvQ
    exact hSliceConvQ
  have hlocalBounds : ∀ K : Set (Space n × ℝ), IsCompact K →
      K ⊆ GeneralReference.continuation d.domain d.bottom →
      ∃ lower upper : ℝ, ∀ m, ∀ᵐ z ∂volume.restrict K,
        lower ≤ mixedValue m z ∧ mixedValue m z ≤ upper := by
    intro K hK hKΩ
    refine ⟨0,d.height,?_⟩
    intro m
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hbound m z (hKΩ hz)
  obtain ⟨H, hH, hSeqSigned, hLimitSigned, hSignedConv, hMassBounds, hVague⟩ :=
    _root_.PParabolic.Capacity.Internal.tendsto_vaguely_of_local_ae_limit hn hp
      (GeneralReference.continuation d.domain d.bottom) hΩopen
      mixedValue HW (R.rieszVague.limitValue .union) hweak hlocalBounds
      (by
        filter_upwards [hlim, ae_restrict_mem hΩopen.measurableSet] with z hz hzΩ
        simpa only [hlimitEq hzΩ] using hz)
      (R.rieszVague.limitMeasure .union) mixedMeasure
      (R.rieszVague.limitRiesz .union) hRiesz
  let commonSupport : Set (GeneralReference.continuation d.domain d.bottom) :=
    {z | z.val ∈ R.rieszVague.commonSupport}
  have hcommonImage :
      (Subtype.val : GeneralReference.continuation d.domain d.bottom → Space n × ℝ) ''
          commonSupport = R.rieszVague.commonSupport := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, R.rieszVague.commonSupport_continuation hz⟩, hz, rfl⟩
  have hcommonCompact : IsCompact commonSupport := by
    apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    rw [hcommonImage]
    exact R.rieszVague.commonSupport_compact
  have hlimSmooth (φ : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom)) :
      Tendsto (fun m => ∫ z : GeneralReference.continuation d.domain d.bottom,
        φ.val z.val ∂mixedMeasure m) atTop
        (𝓝 (∫ z : GeneralReference.continuation d.domain d.bottom,
          φ.val z.val ∂(R.rieszVague.limitMeasure .union))) := by
    simpa only [Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using
      hVague (Analysis.Internal.PotentialTheory.restrictSmoothTest φ)
  have hcommonMassResult :=
    @Analysis.Internal.PotentialTheory.common_compact_support_mass_limit n
      (GeneralReference.continuation d.domain d.bottom) hΩopen mixedMeasure
      (R.rieszVague.limitMeasure .union)
      (fun m => (hRiesz m).2.1) (R.rieszVague.limitRiesz .union).2.1
      (fun m => (hRiesz m).1) (R.rieszVague.limitRiesz .union).1
      commonSupport hcommonCompact hsupportMixed hlimSmooth
  obtain ⟨_, _, hseqFinite, hlimitFinite, hmassTendsto,
      cutoff, hcutoffOne, hcutoffSeqMass, hcutoffLimitMass⟩ := hcommonMassResult
  let commonMass : CommonSupportMassLimit
      (fun m => mixedMeasure m) (R.rieszVague.limitMeasure .union) commonSupport :=
    ⟨cutoff, hcutoffOne, hcutoffSeqMass, hcutoffLimitMass,
      hseqFinite, hlimitFinite, hmassTendsto⟩
  have hSliceAndOldSum :
      Tendsto
        (fun m => (R.rieszVague.outerMeasure .retained m) Set.univ +
          (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (R.rieszVague.outerValue .retained m)) Set.univ)
        atTop
        (𝓝 ((R.rieszVague.limitMeasure .retained) Set.univ +
          (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (R.rieszVague.limitValue .retained)) Set.univ)) :=
    (R.outerMass .retained).mass_tendsto.add hSliceConvOuter
  have hmeasureEqR (m : ℕ) : mixedMeasure m =
      R.rieszVague.outerMeasure .retained m +
        mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (R.rieszVague.outerValue .retained m) := by
    calc
      mixedMeasure m = R.rieszVague.outerMeasure .retained m +
          mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (outerValue .retained m) := hmeasureEq m
      _ = R.rieszVague.outerMeasure .retained m +
          mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (R.rieszVague.outerValue .retained m) := by
        rw [mixed_mass_slice_measure_congr d.domain d.bottom T d.height hT.1 F
          (by simpa [F] using hF) (fun z hz => hOuterValueREq m ⟨z,hz⟩)]
  have hMixedMassEq (m : ℕ) :
      (mixedMeasure m) Set.univ =
        (R.rieszVague.outerMeasure .retained m) Set.univ +
          (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (R.rieszVague.outerValue .retained m)) Set.univ := by
    rw [hmeasureEqR m, Measure.add_apply]
  have hMixedMassFunctionEq :
      (fun m => (mixedMeasure m) Set.univ) =
        (fun m => (R.rieszVague.outerMeasure .retained m) Set.univ +
          (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (R.rieszVague.outerValue .retained m)) Set.univ) :=
    funext hMixedMassEq
  have hMixedMassSumTendsto :
      Tendsto (fun m => (mixedMeasure m) Set.univ) atTop
        (𝓝 ((R.rieszVague.limitMeasure .retained) Set.univ +
          (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (R.rieszVague.limitValue .retained)) Set.univ)) := by
    rw [hMixedMassFunctionEq]
    exact hSliceAndOldSum
  have hMassJump :
      (R.rieszVague.limitMeasure .union) Set.univ =
        (R.rieszVague.limitMeasure .retained) Set.univ +
          (mixedSliceMeasure d.domain d.bottom T d.height hT.1 F
            (by simpa [F] using hF) (R.rieszVague.limitValue .retained)) Set.univ :=
    tendsto_nhds_unique commonMass.mass_tendsto hMixedMassSumTendsto
  exact ⟨{
    V := V
    hV := hVopen
    hVQ := hVQ
    hKV := hKV
    hScompact := hScompact
    hSV := hSV
    A := A
    oldSupportBefore := hAstrict
    B := B
    total := R
    oldDatum := oldDatum
    oldDatum_function := hOldFunction
    oldValue := q
    oldLimitValue := w
    oldUniform := hUniform
    oldValue_eq := fun m z => hOldValueREq m z
    oldLimitValue_eq := hOldLimitEq
    mixedDatum := mixedDatum
    mixedDatumFunction := by
      intro m z
      simpa [F, S] using hMixedFunction m z
    mixedValue := mixedValue
    mixedPotentialRep := hMixedRep
    mixedLimitDatum := limitDatum .union
    mixedLimitDatum_eq := hdatum
    mixedLimitValue := limitValue .union
    mixedLimitValue_eq := hlimitEq
    mixedLimitPotentialRep := by simpa using hmixedLimitRep
    mixedGradient := HW
    mixedMeasure := mixedMeasure
    mixedWeak := hweak
    mixedRiesz := hRiesz
    mixedBounds := hbound
    mixedAELimit := hlim
    measure_decomposition := by
      intro m
      simpa [F] using hmeasureEqR m
    common_support := hsupportMixed
    limit_support := R.rieszVague.limitSupport .union
    mixedLimitRiesz := hlimitRiesz
    limitGradient := H
    coherentGradient := hH
    sequenceSignedTests := hSeqSigned
    limitSignedTests := hLimitSigned
    signedTestConvergence := hSignedConv
    vague := hVague
    commonMass := commonMass
    mass_jump := hMassJump }⟩

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
