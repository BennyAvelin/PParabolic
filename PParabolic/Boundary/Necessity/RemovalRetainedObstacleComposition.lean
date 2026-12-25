/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicScaling
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Equation.Scaling.Height
public import PParabolic.Capacity.AdmissibleSources
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
public import PParabolic.Capacity.Necessity.ContinuousPenaltyEnergyDini
public import PParabolic.Capacity.Necessity.ContinuousPenaltySupremumSource
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Capacity.Capacity.ReductionRieszSupport
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
public import PParabolic.Analysis.TestFunctions.OpenCarrierMeasure
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Boundary.Necessity.ForcedDifference
public import PParabolic.Regularity.Degenerate.ForcedFlux.RawTrace
public import PParabolic.Capacity.Limits.ContinuousPotentialConvergence
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Regularity.Singular.Reception.SourceFree
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.Completion
import PParabolic.Capacity.WholeSpace.WholeSpaceStabilization
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints

/-! # Retained-obstacle comparison for boundary necessity

This module develops capacity and source-mass estimates for finite-ball penalty
approximations used in retained-obstacle removal.
-/
public section
noncomputable section

open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal CompactlySupported

namespace Wiener.Capacity

open Wiener.LocalEnergy.Weak

/-- If `f` and `g` agree on the open set `V`, the same coherent spatial gradient
works for both functions on `V`. -/
theorem coherent_gradient_congr_on_open {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V g G := by
  have hAE : f =ᵐ[volume.restrict V] g := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hfg hz
  refine ⟨hG.1, ?_⟩
  intro D hD a c hac hc hsub
  have hC : PParabolic.spaceTimeCylinder D a c ⊆ V := by
    intro z hz
    exact hsub (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hc hsub)) (ae_mono hmeasure hAE) EventuallyEq.rfl)

private theorem finite_riesz_eq_of_potential_representation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure (PParabolic.Capacity.cylinder d))
    (hu : ∀ z ∈ PParabolic.Capacity.cylinder d, (u z : EReal) =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z)
    (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d) u G)
    (hrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict (PParabolic.Capacity.cylinder d)) ∧
      (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂μ) :
    μ = PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d := by
  let Q := PParabolic.Capacity.cylinder d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hreal : EqOn u P Q := by
    intro z hz
    have h := congrArg EReal.toReal (hu z hz)
    simpa only [EReal.toReal_coe, P] using h
  have hGP : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P G :=
    coherent_gradient_congr_on_open p Q hQ u P hreal G hG
  have hchar := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d
  obtain ⟨_,_,_,_,_,_,huniq⟩ := hchar
  apply huniq μ
  refine ⟨hμloc,hμreg,G,hGP,?_⟩
  intro φ
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict Q]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hreal hz]
  refine ⟨(hrep φ).1.congr heq,?_⟩
  calc
    (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
        ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z := (integral_congr_ae heq).symm
    _ = ∫ z : Q, φ.val z.val ∂μ := (hrep φ).2

/-- Intrinsic scaling transports the finite-cylinder compact-reduction capacity
mass to the inverse image compact set with rescaled height. -/
private theorem compact_reduction_intrinsic_capacity_mass_scaling {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2-p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius / r ∧ d'.bottom = (d.bottom-b)/s ∧
      d'.top = (d.top-b)/s ∧ d'.height = d.height/q ∧
      d'.compactSet = T ⁻¹' d.compactSet ∧
      T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧ T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' ∧
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
          (Subtype.val ⁻¹' d'.compactSet) =
        ENNReal.ofReal ((q*r^n)⁻¹) *
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
            (Subtype.val ⁻¹' d.compactSet) := by
  dsimp only
  obtain ⟨d',hR,hb,ht,hh,hK,hQ,hC,_hpot,
    u,v,G,H,μ,ν,hu,hv,_hscale,_huweak,_hvweak,hG,hH,
    hμloc,hμreg,hνloc,hνreg,hμrep,hνrep,_hμuniq,_hνuniq,_hsets,hmass⟩ :=
    PParabolic.Capacity.Internal.Comparison.intrinsic_capacitary_potential_mass_transport_source hn p hp d q r b hq hr
  have huQ : ∀ z ∈ PParabolic.Capacity.cylinder d, (u z : EReal) =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
    intro z hz
    apply hu z
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hz.1,hz.2.1⟩
  have hvQ : ∀ z ∈ PParabolic.Capacity.cylinder d', (v z : EReal) =
      PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z := by
    intro z hz
    apply hv z
    change z.1 ∈ PParabolic.euclideanBall d'.radius ∧ z.2 ∈ Ioo d'.bottom d'.top at hz
    change z.1 ∈ PParabolic.euclideanBall d'.radius ∧ d'.bottom < z.2
    exact ⟨hz.1,hz.2.1⟩
  have hμeq := finite_riesz_eq_of_potential_representation hn p hp d u G μ huQ
    hμloc hμreg hG hμrep
  have hνeq := finite_riesz_eq_of_potential_representation hn p hp d' v H ν hvQ
    hνloc hνreg hH hνrep
  refine ⟨d',hR,hb,ht,hh,hK,hQ,hC,?_⟩
  simpa only [hμeq,hνeq] using hmass

/-- Height normalization identifies the source finite-cylinder capacity with
the unit-height capacity on the literal source time map. -/
private theorem compact_reduction_height_unit_capacity_scaling {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p d.height d.bottom
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius ∧ d'.bottom = 0 ∧
      d'.top = d.height^(p.val-2)*(d.top-d.bottom) ∧ d'.height = 1 ∧
      d'.compactSet = S '' d.compactSet ∧
      PParabolic.Capacity.cylinder d' = S '' PParabolic.Capacity.cylinder d ∧ PParabolic.Capacity.continuation d' = S '' PParabolic.Capacity.continuation d ∧
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) =
        ENNReal.ofReal d.height *
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
            (Subtype.val ⁻¹' d'.compactSet) ∧
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet)).toReal =
        d.height *
          ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
            (Subtype.val ⁻¹' d'.compactSet)).toReal := by
  dsimp only
  let a : ℝ := d.height
  let τ : ℝ := a^(2-p.val)
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) d.bottom 1 τ
  let S : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.heightMap p a d.bottom
  have ha : 0 < a := d.height_pos
  have hτ : 0 < τ := Real.rpow_pos_of_pos ha _
  have hprod : τ*a^(p.val-2) = 1 := by
    dsimp only [τ]
    rw [← Real.rpow_add ha]
    have he : 2-p.val+(p.val-2) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hτinv : τ⁻¹ = a^(p.val-2) := inv_eq_of_mul_eq_one_right hprod
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
    (0 : PParabolic.Space n) d.bottom (by norm_num : (0:ℝ)<1) hτ
  have hT (y : PParabolic.Space n × ℝ) : T y = e y := by simp [T,e]
  have hS (y : PParabolic.Space n × ℝ) : e.symm y = S y := by
    simp only [e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply,
      S, PParabolic.Equation.LocalEnergy.Scaling.heightMap, inv_one, sub_zero, one_smul, div_eq_mul_inv, hτinv]
    congr 1
    ring
  have hpre (A : Set (PParabolic.Space n × ℝ)) : T ⁻¹' A = S '' A := by
    ext z
    constructor
    · intro hz
      refine ⟨T z,hz,?_⟩
      rw [← hS (T z), hT z]
      exact e.symm_apply_apply z
    · rintro ⟨y,hy,rfl⟩
      change T (S y) ∈ A
      rw [hT (S y), ← hS y]
      simpa using hy
  have h := compact_reduction_intrinsic_capacity_mass_scaling hn p hp d a 1 d.bottom ha
    (by norm_num : (0:ℝ)<1)
  dsimp only at h
  obtain ⟨d',hR,hb,ht,hh,hK,hQ,hC,hmass⟩ := h
  have hR' : d'.radius = d.radius := by simpa using hR
  have hb' : d'.bottom = 0 := by simpa using hb
  have ht' : d'.top = a^(p.val-2)*(d.top-d.bottom) := by
    have ht0 : d'.top = (d.top-d.bottom)/τ := by simpa [τ] using ht
    rw [ht0,div_eq_mul_inv,hτinv,mul_comm]
  have hh' : d'.height = 1 := by simpa [a,div_self d.height_pos.ne'] using hh
  have hK' : d'.compactSet = S '' d.compactSet := by
    have hK0 : d'.compactSet = T ⁻¹' d.compactSet := by
      simpa [T,τ] using hK
    exact hK0.trans (hpre d.compactSet)
  have hQ' : PParabolic.Capacity.cylinder d' = S '' PParabolic.Capacity.cylinder d := by
    have hhQ : T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' := by
      simpa only [Real.one_rpow,mul_one,T,τ] using hQ
    exact hhQ.symm.trans (hpre (PParabolic.Capacity.cylinder d))
  have hC' : PParabolic.Capacity.continuation d' = S '' PParabolic.Capacity.continuation d := by
    have hhC : T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' := by
      simpa only [Real.one_rpow,mul_one,T,τ] using hC
    exact hhC.symm.trans (hpre (PParabolic.Capacity.continuation d))
  have hmass' : (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
      (Subtype.val ⁻¹' d'.compactSet) = ENNReal.ofReal a⁻¹ *
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) := by
    simpa only [one_pow,mul_one] using hmass
  have hmassPhysical : (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
      (Subtype.val ⁻¹' d.compactSet) = ENNReal.ofReal a *
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
          (Subtype.val ⁻¹' d'.compactSet) := by
    rw [hmass', ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_mul]
  have hreal := congrArg ENNReal.toReal hmassPhysical
  refine ⟨d',hR',hb',?_,hh',?_,?_,?_,?_,?_⟩
  · simpa only [a] using ht'
  · simpa only [S,a] using hK'
  · simpa only [S,a] using hQ'
  · simpa only [S,a] using hC'
  · simpa only [a] using hmassPhysical
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,a] using hreal

/-- Every unit-height admissible source is bounded by the actual finite-cylinder
Riesz mass of the source compact potential. -/
private theorem compact_unit_capacity_admissible_source_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    ∀ ν : Measure (PParabolic.Capacity.continuation d₁), ν ∈ PParabolic.Capacity.admissibleSources p d₁ →
      ν (Subtype.val ⁻¹' d.compactSet) ≤
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
          (Subtype.val ⁻¹' d.compactSet) := by
  classical
  dsimp only
  let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
  let Ω := PParabolic.Capacity.continuation d₁
  intro ν hν
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1,hzQ.2.1⟩
  let f : d.compactSet → Ω := fun z => ⟨z.val,hKΩ z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : Set.range f = (Subtype.val ⁻¹' d.compactSet : Set Ω) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hKcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set Ω) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet Ω inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  have hunit := PParabolic.Capacity.Internal.Capacity.compactPotential_unit_capacity_source hn p hp d
  dsimp only at hunit
  obtain ⟨μ,hμloc,hμreg,⟨G,hG,hμrep⟩,_hμsupport,_hμad,hupper,_hsup⟩ := hunit
  let : IsLocallyFiniteMeasure μ := hμloc
  have hμfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hKcompact.measure_lt_top
  have hchar := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₁
  dsimp only at hchar
  obtain ⟨_hsource,hsourceUnique,_hcylinder,_hmap,_hfinite,hMass,_huniq⟩ := hchar
  have hμeq : μ = Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₁) := by
    apply (hsourceUnique μ).mp
    exact ⟨hμloc,hμreg,⟨G,hG,hμrep⟩,hμfinite⟩
  calc
    ν (Subtype.val ⁻¹' d.compactSet) ≤ μ (Subtype.val ⁻¹' d.compactSet) := hupper ν hν
    _ = (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₁))
        (Subtype.val ⁻¹' d.compactSet) := by rw [hμeq]
    _ = (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
        (Subtype.val ⁻¹' d.compactSet) := hMass.symm

/-- Every admissible source on the exact unit-height time transform has
physical mass at most the original height capacity. -/
private theorem compact_height_capacity_bounds_normalized_sources {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p d.height d.bottom
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius ∧ d'.bottom = 0 ∧
      d'.top = d.height^(p.val-2)*(d.top-d.bottom) ∧ d'.height = 1 ∧
      d'.compactSet = S '' d.compactSet ∧
      PParabolic.Capacity.cylinder d' = S '' PParabolic.Capacity.cylinder d ∧ PParabolic.Capacity.continuation d' = S '' PParabolic.Capacity.continuation d ∧
      ∀ ν : Measure (PParabolic.Capacity.continuation d'), ν ∈ PParabolic.Capacity.admissibleSources p d' →
        ENNReal.ofReal d.height * ν (Subtype.val ⁻¹' d'.compactSet) ≤
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
            (Subtype.val ⁻¹' d.compactSet) := by
  dsimp only
  obtain ⟨d',hR,hb,ht,hh,hK,hQ,hC,hmass,_hreal⟩ :=
    compact_reduction_height_unit_capacity_scaling hn p hp d
  have hUpdate : ({d' with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n) = d' := by
    cases d' with
    | mk R b T a K hR hbt ha hK hsub =>
      dsimp only at hh
      subst a
      rfl
  have hunit := compact_unit_capacity_admissible_source_bound hn p hp d'
  dsimp only at hunit
  rw [hUpdate] at hunit
  refine ⟨d',hR,hb,ht,hh,hK,hQ,hC,?_⟩
  intro ν hν
  calc
    ENNReal.ofReal d.height * ν (Subtype.val ⁻¹' d'.compactSet) ≤
        ENNReal.ofReal d.height *
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
            (Subtype.val ⁻¹' d'.compactSet) := by
              gcongr
              exact hunit ν hν
    _ = (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) := hmass.symm

/-- A bounded canonical weak source in the unit cylinder is dominated by
the actual unit compact-potential capacity mass. -/
private theorem compact_unit_capacity_canonical_source_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let d₁ : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    ∀ ν : Measure (PParabolic.Capacity.continuation d₁),
      IsLocallyFiniteMeasure ν → Measure.Regular ν →
      ν.support ⊆ {z : PParabolic.Capacity.continuation d₁ | z.val ∈ d.compactSet} →
      ∀ v : PParabolic.Space n × ℝ → ℝ,
        (∀ z : PParabolic.Capacity.continuation d₁, 0 ≤ v z.val ∧ v z.val ≤ 1) →
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d₁) v →
        (∀ z : PParabolic.Capacity.continuation d₁,
          PParabolic.essLiminf (PParabolic.Capacity.continuation d₁) v z = (v z.val : EReal)) →
        ∀ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d₁) v G →
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d₁),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict (PParabolic.Capacity.continuation d₁)) ∧
            (∫ z in PParabolic.Capacity.continuation d₁, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d₁, φ.val z.val ∂ν) →
          ν (Subtype.val ⁻¹' d.compactSet) ≤
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
              (Subtype.val ⁻¹' d.compactSet) := by
  classical
  dsimp only
  let d₁ : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let Ω := PParabolic.Capacity.continuation d₁
  intro ν hνloc hνreg hνsupport v hvbound hvweak hvcanon G hG hrep
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1,hzQ.2.1⟩
  let f : d.compactSet → Ω := fun z => ⟨z.val,hKΩ z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : Set.range f = (Subtype.val ⁻¹' d.compactSet : Set Ω) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hKcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set Ω) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet Ω inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  have hunit := PParabolic.Capacity.Internal.Capacity.compactPotential_canonical_source_mass_identity hn p hp d
  dsimp only at hunit
  obtain ⟨μ,hμloc,hμreg,⟨H,hH,hμrep⟩,_hμsupport,_hμad,hupper,_hsup⟩ := hunit
  let : IsLocallyFiniteMeasure μ := hμloc
  have hμfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hKcompact.measure_lt_top
  have hchar := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₁
  dsimp only at hchar
  obtain ⟨_hsource,hsourceUnique,_hcylinder,_hmap,_hfinite,hMass,_huniq⟩ := hchar
  have hμeq : μ = Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₁) := by
    apply (hsourceUnique μ).mp
    exact ⟨hμloc,hμreg,⟨H,hH,hμrep⟩,hμfinite⟩
  have hνbound := hupper ν (by
    exact ⟨hνloc,hνreg,hνsupport,v,hvbound,hvweak,hvcanon,G,hG,hrep⟩)
  calc
    ν (Subtype.val ⁻¹' d.compactSet) ≤ μ (Subtype.val ⁻¹' d.compactSet) := hνbound
    _ = (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₁))
        (Subtype.val ⁻¹' d.compactSet) := by rw [hμeq]
    _ = (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
        (Subtype.val ⁻¹' d.compactSet) := hMass.symm

/-- A bounded continuous weak source with compact support has mass bounded
by the capacity of that compact set at its original height. -/
private theorem compact_height_capacity_continuous_source_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (u : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn u (PParabolic.Capacity.continuation d))
    (hbound : ∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ u z ∧ u z ≤ d.height)
    (hu : PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) u G)
    (μ : Measure (PParabolic.Capacity.continuation d)) (hμloc : IsLocallyFiniteMeasure μ)
    (hμreg : Measure.Regular μ)
    (hμsupport : μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet})
    (hμrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) :
    μ (Subtype.val ⁻¹' d.compactSet) ≤
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) := by
  classical
  let a : ℝ := d.height
  let s : ℝ := a^(2-p.val)*(1:ℝ)^p.val
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) d.bottom 1 s
  let Ω := PParabolic.Capacity.continuation d
  have ha : 0 < a := d.height_pos
  have hs : 0 < s := by dsimp [s]; positivity
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
    (0 : PParabolic.Space n) d.bottom (by norm_num : (0:ℝ)<1) hs
  have hT (z : PParabolic.Space n × ℝ) : T z = e z := by simp [T,e]
  have hTcont : Continuous T := by
    have heq : T = e := funext hT
    rw [heq]
    exact e.continuous
  obtain ⟨d',_hR,_hb,_ht,hh,hK,_hQ,hC,hcap⟩ :=
    compact_reduction_intrinsic_capacity_mass_scaling hn p hp d a 1 d.bottom ha
      (by norm_num : (0:ℝ)<1)
  have hh1 : d'.height = 1 := by simpa [a,div_self d.height_pos.ne'] using hh
  have hUpdate : ({d' with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n) = d' := by
    cases d' with
    | mk R b c h K hR hbc hhpos hK hsub =>
      dsimp only at hh1
      subst h
      rfl
  let V := PParabolic.Capacity.continuation d'
  let v : PParabolic.Space n × ℝ → ℝ := fun z => a⁻¹*u (T z)
  have hV : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall d'.radius).prod isOpen_Ioi
  have hC' : T ⁻¹' Ω = V := by simpa only [T,s,Ω,V] using hC
  have hK' : d'.compactSet = T ⁻¹' d.compactSet := by
    simpa only [T,s] using hK
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  have hscaled := PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure p Ω hΩ u hu G hG μ
    (fun φ => (hμrep φ).2) a 1 d.bottom ha (by norm_num : (0:ℝ)<1)
  dsimp only at hscaled
  rw [show PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) d.bottom 1
      (a^(2-p.val)*(1:ℝ)^p.val) ⁻¹' Ω = V by exact hC'] at hscaled
  obtain ⟨hv,_hvsol,μv,hμvloc,⟨Gv,hGv,hμvrep⟩,hμvmass⟩ := hscaled
  let : IsLocallyFiniteMeasure μv := hμvloc
  have hμvreg : Measure.Regular μv := by
    let : LocallyCompactSpace V := hV.locallyCompactSpace
    let : SigmaCompactSpace V := inferInstance
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μv
  have hcontV : ContinuousOn v V := by
    refine continuousOn_const.mul (hcont.comp hTcont.continuousOn ?_)
    intro z hz
    have hz' : z ∈ T ⁻¹' Ω := by rw [hC']; exact hz
    exact hz'
  have hvbound (z : V) : 0 ≤ v z.val ∧ v z.val ≤ 1 := by
    have hz' : z.val ∈ T ⁻¹' Ω := by rw [hC']; exact z.property
    have hzΩ : T z.val ∈ Ω := hz'
    obtain ⟨h0,h1⟩ := hbound (T z.val) hzΩ
    refine ⟨mul_nonneg (inv_nonneg.mpr ha.le) h0,?_⟩
    calc
      v z.val = a⁻¹*u (T z.val) := rfl
      _ ≤ a⁻¹*a := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have hvcanon (z : V) : PParabolic.essLiminf V v z = (v z.val : EReal) := by
    apply PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt V hV v z
    exact hcontV.continuousAt (hV.mem_nhds z.property)
  have hμae : ∀ᵐ z ∂μ, z.val ∈ d.compactSet := by
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact hμsupport hz
  have hμnull : μ {z : Ω | z.val ∉ d.compactSet} = 0 := ae_iff.mp hμae
  let F : Set (PParabolic.Space n × ℝ) := V \ d'.compactSet
  have hF : MeasurableSet F := hV.measurableSet.diff d'.isCompact.isClosed.measurableSet
  have hFV : F ⊆ V := Set.sdiff_subset
  have himageOutside : T '' F ⊆ d.compactSetᶜ := by
    rintro z ⟨y,hy,rfl⟩
    intro hzK
    have hyK : y ∈ d'.compactSet := by rw [hK']; exact hzK
    exact hy.2 hyK
  have hμoutside : μ (Subtype.val ⁻¹' (T '' F)) = 0 := by
    apply measure_mono_null _ hμnull
    intro z hz
    exact himageOutside hz
  have hμvzero : μv (Subtype.val ⁻¹' F) = 0 := by
    rw [hμvmass F hF hFV]
    change ENNReal.ofReal ((a*(1:ℝ)^n)⁻¹) * μ (Subtype.val ⁻¹' (T '' F)) = 0
    rw [hμoutside,mul_zero]
  have hμvnull : μv {z : V | z.val ∉ d'.compactSet} = 0 := by
    have heq : {z : V | z.val ∉ d'.compactSet} = (Subtype.val ⁻¹' F : Set V) := by
      ext z
      change z.val ∉ d'.compactSet ↔ (z.val ∈ V ∧ z.val ∉ d'.compactSet)
      exact ⟨fun hz => ⟨z.property,hz⟩, fun hz => hz.2⟩
    rw [heq]
    exact hμvzero
  have hμvsupport : μv.support ⊆ {z : V | z.val ∈ d'.compactSet} := by
    intro z hz
    by_contra hzK
    have hopen : IsOpen {z : V | z.val ∉ d'.compactSet} :=
      d'.isCompact.isClosed.isOpen_compl.preimage continuous_subtype_val
    have hnhds : {z : V | z.val ∉ d'.compactSet} ∈ 𝓝 z := hopen.mem_nhds hzK
    exact (Measure.notMem_support_iff_exists.mpr ⟨_,hnhds,hμvnull⟩) hz
  obtain ⟨_,_,_,_,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hV v hv.1
  have hrepV (φ : PParabolic.Analysis.smoothTestSubmodule V) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ.val) (volume.restrict V) ∧
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ.val z) = ∫ z : V, φ.val z.val ∂μv := by
    refine ⟨(huniq Gv hGv.1 hGv.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2 |>.1,?_⟩
    exact hμvrep φ
  have hunit := compact_unit_capacity_canonical_source_bound hn p hp d'
  dsimp only at hunit
  rw [hUpdate] at hunit
  have hunitBound := hunit μv hμvloc hμvreg hμvsupport v hvbound hv hvcanon Gv hGv hrepV
  have hKcont : d'.compactSet ⊆ V := by
    intro z hz
    have hzQ := d'.subset hz
    change z.1 ∈ PParabolic.euclideanBall d'.radius ∧ z.2 ∈ Ioo d'.bottom d'.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d'.radius ∧ d'.bottom < z.2
    exact ⟨hzQ.1,hzQ.2.1⟩
  have himage : T '' d'.compactSet = d.compactSet := by
    rw [hK']
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hz
      refine ⟨e.symm z,?_,?_⟩
      · change T (e.symm z) ∈ d.compactSet
        rw [hT]
        simpa using hz
      · rw [hT]
        exact e.apply_symm_apply z
  have hmassV : μv (Subtype.val ⁻¹' d'.compactSet) =
      ENNReal.ofReal a⁻¹ * μ (Subtype.val ⁻¹' d.compactSet) := by
    have hm := hμvmass d'.compactSet d'.isCompact.isClosed.measurableSet hKcont
    simpa only [T,s,one_pow,mul_one,himage] using hm
  have hcap' : (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
      (Subtype.val ⁻¹' d'.compactSet) = ENNReal.ofReal a⁻¹ *
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) := by
    simpa only [one_pow,mul_one] using hcap
  rw [hmassV,hcap'] at hunitBound
  have hmul : ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * μ (Subtype.val ⁻¹' d.compactSet)) ≤
      ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ *
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet)) := by
    gcongr
  simpa only [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul] using hmul

/-- A source density vanishing off the compact set gives the same height-capacity bound. -/
private theorem compact_height_capacity_off_source_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (u : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn u (PParabolic.Capacity.continuation d))
    (hbound : ∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ u z ∧ u z ≤ d.height)
    (hu : PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) u G)
    (μ : Measure (PParabolic.Capacity.continuation d)) (hμloc : IsLocallyFiniteMeasure μ)
    (hμreg : Measure.Regular μ)
    (hμrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfoff : ∀ z ∈ PParabolic.Capacity.continuation d, z ∉ d.compactSet → f z = 0)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
      (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in PParabolic.Capacity.continuation d, f z * φ.val z) :
    μ (Subtype.val ⁻¹' d.compactSet) ≤
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) := by
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  have hΩ : IsOpen (PParabolic.Capacity.continuation d) :=
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hoff (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
      (hφ : tsupport φ.val ⊆ PParabolic.Capacity.continuation d \ d.compactSet) :
      (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = 0 := by
    rw [hsource φ]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    by_cases hzK : z ∈ d.compactSet
    · have hzero : φ.val z = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hφ ht).2 hzK)
      simp [hzero]
    · rw [hfoff z hz hzK]
      simp
  have hsupp := PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation p hn
    (PParabolic.Capacity.continuation d) hΩ u G μ (fun φ => (hμrep φ).2)
    d.compactSet d.isCompact.isClosed hoff
  exact compact_height_capacity_continuous_source_bound hn p hp d u hcont hbound hu
    G hG μ hμloc hμreg hsupp hμrep


end Wiener.Capacity

namespace Wiener.Necessity

open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem removal_ae_sections_cylinder {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hg : AEStronglyMeasurable g (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hfg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val)) :
    f =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] g := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hfm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hf
  have hgm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hg
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => f (y.1,y.2.val)) (fun y => g (y.1,y.2.val)) hfm hgm
    (hfg.mono fun _ h => h.mono fun _ hx => hx.le)
  have hprod' := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => g (y.1,y.2.val)) (fun y => f (y.1,y.2.val)) hgm hfm
    (hfg.mono fun _ h => h.mono fun _ hx => hx.ge)
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (by
    filter_upwards [hprod,hprod'] with y hy hy'
    exact le_antisymm hy hy')

private theorem removal_raw_energy_congr_ae_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u J)
    (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v J := by
  refine ⟨h.1.congr huv, h.2.1, ?_⟩
  intro D hD hDc a t hat hDU
  have hC : PParabolic.spaceTimeCylinder D a t ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t] v :=
    huv.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.2.2 D hD hDc a t hat hDU)) hAE EventuallyEq.rfl)

private theorem removal_coherent_gradient_congr_ae_open {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (u v : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u J)
    (huv : u =ᵐ[volume.restrict U] v) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v J := by
  have hAE : u =ᵐ[volume.restrict U] v := huv
  refine ⟨hJ.1,?_⟩
  intro D hD a t hat hcompact hsub
  have hC : PParabolic.spaceTimeCylinder D a t ⊆ U := by
    intro z hz
    exact hsub (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hEq := huv.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hJ.2 D hD a t hat hcompact hsub)) hEq EventuallyEq.rfl)

/-- The actual continuous-obstacle penalty reaction has a represented measure
supported by the added obstacle and bounded by its height capacity. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_actual_penalty_reaction_capacity_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hφa : ∀ z, 0 ≤ φ z ∧ φ z ≤ a) (j : ℕ) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z ∧ u z ≤ a) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u ∧
      (∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ path : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
            (path T hT)) ∧
        (∀ T (hT : b < T),
          ContinuousOn u (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (path T hT) t : PParabolic.Space n → ℝ))) ∧
      ∃ μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b) u J ∧
          ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J η.val)
              (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J η.val z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val z.val ∂μ) ∧
        μ.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ tsupport φ} ∧
        μ (Subtype.val ⁻¹' tsupport φ) ≤
          PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p
            (Or.inr hp2) ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
            (Subtype.val ⁻¹' tsupport φ) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
            ((j+1:ℕ):ℝ)*max (φ z-u z) 0 * η.val z) =
            ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val z.val ∂μ) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q (T : ℝ) : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let d : PParabolic.CapacityDatum n :=
    ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
  have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    have hn' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hcrit : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
      nlinarith
    exact hcrit.trans hp2
  have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inr hp2
  obtain ⟨hpA,pathsA,uA,hsolA,hcontA,hboundsA,hrepA,hactualA,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_actual_reaction_all_horizons_source
      hn p hpRange R hR b c a hbc ha.le φ hφ hcφ hsφ hφa
      (by intro hlt; exact False.elim ((not_lt_of_gt hp2) hlt))
  obtain ⟨hpB,pathsB,hsolB,uB,hcontB,hweakB,hboundsB,_hmonoB,hrepB,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_supremum_from_original_sequence_source
      hn p hpRange R hR b c a hbc ha.le φ hφ hcφ hsφ hφa
      (by intro hlt; exact False.elim ((not_lt_of_gt hp2) hlt))
  obtain ⟨hpC,pathsC,_U,hsolC,huniqueC,_hcompatC,_hglueC,_hsourceBoundsC,_hzeroC,_hoffC⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation
      n hn p hpc R hR b c hbc a ha.le φ hφ hcφ hsφ hφa
  have hpath :
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ path : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
            (path T hT)) ∧
        (∀ T (hT : b < T),
          ContinuousOn (uB j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => uB j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (path T hT) t : PParabolic.Space n → ℝ)) :=
    ⟨hpB, pathsB j, (fun T hT => hsolB j T hT), (fun T hT => hrepB j T hT)⟩
  refine ⟨uB j,hcontB j,hboundsB j,hweakB j,hpath,?_⟩
  have hQopen (T : ℝ) (hT : b < T) : IsOpen (Q T) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hKΩ : tsupport φ ⊆ Ω :=
    hsφ.trans (by intro z hz; exact ⟨hz.1,hz.2.1⟩)
  have hpointwise (T : ℝ) (hT : b < T) (j : ℕ) :
      EqOn (uA j) (uB j) (Q T) := by
    have hpathA := huniqueC (j+1) T hT (pathsA j T hT) (hsolA j T hT)
    have hpathB := huniqueC (j+1) T hT (pathsB j T hT) (hsolB j T hT)
    have hpath : pathsA j T hT = pathsB j T hT := hpathA.trans hpathB.symm
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => uA j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => uB j (x,t.val)) := by
      filter_upwards [(hrepA j T hT).2,(hrepB j T hT).2] with t hA hB
      calc
        (fun x => uA j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsA j T hT) t : PParabolic.Space n → ℝ) := hA
        _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsB j T hT) t : PParabolic.Space n → ℝ) := by rw [hpath]
        _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => uB j (x,t.val)) := hB.symm
    have hclosed : Q T ⊆ closure D ×ˢ Icc b T := by
      intro z hz
      exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hcontAQ : ContinuousOn (uA j) (Q T) := (hrepA j T hT).1.mono hclosed
    have hcontBQ : ContinuousOn (uB j) (Q T) := (hrepB j T hT).1.mono hclosed
    have hmeasA : AEStronglyMeasurable (uA j) (volume.restrict (Q T)) :=
      hcontAQ.aestronglyMeasurable (hQopen T hT).measurableSet
    have hmeasB : AEStronglyMeasurable (uB j) (volume.restrict (Q T)) :=
      hcontBQ.aestronglyMeasurable (hQopen T hT).measurableSet
    have hae := Wiener.Necessity.removal_ae_sections_cylinder D b T (uA j) (uB j) hmeasA hmeasB hsections
    exact Measure.eqOn_open_of_ae_eq hae (hQopen T hT) hcontAQ hcontBQ
  have hpcase : ∀ (η : PParabolic.Analysis.smoothTestSubmodule Ω),
      ∃ T, b < T ∧ c < T ∧ tsupport η.val ⊆ Q T := by
    intro η
    obtain ⟨B,hB⟩ := η.property.2.1.bddAbove_image continuous_snd.continuousOn
    let T : ℝ := max (c+1) (B+1)
    have hT : b < T := lt_of_lt_of_le (lt_trans hbc (by linarith)) (le_max_left _ _)
    have hcT : c < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨T,hT,hcT,?_⟩
    intro z hz
    have hzΩ := η.property.2.2 hz
    have hzB : z.2 ≤ B := hB ⟨z,hz,rfl⟩
    exact ⟨hzΩ.1,hzΩ.2,lt_of_le_of_lt hzB (lt_of_lt_of_le (by linarith) (le_max_right _ _))⟩
  have hGlobalSource (j : ℕ) (η : PParabolic.Analysis.smoothTestSubmodule Ω)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (uB j) G) :
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) G η.val z) =
        ∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0 * η.val z := by
    obtain ⟨T,hT,hcT,hηT⟩ := hpcase η
    let ηT : PParabolic.Analysis.smoothTestSubmodule (Q T) :=
      ⟨η.val,η.property.1,η.property.2.1,hηT⟩
    obtain ⟨hsol,raw,J,hrawEq,hraw,hsrc,_⟩ := hactualA j T hT
    have hrawEqB : raw =ᵐ[volume.restrict (Q T)] (uB j) := by
      filter_upwards [hrawEq,ae_restrict_mem (hQopen T hT).measurableSet] with z hz hzQ
      exact hz.trans (hpointwise T hT j hzQ)
    have hQΩ : Q T ⊆ Ω := by
      intro z hz
      exact ⟨hz.1,hz.2.1⟩
    have hrawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Q T) raw J := hraw.1
    have hJraw : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q T) raw J := by
      refine ⟨hrawEnergy.2.1,?_⟩
      intro E hE a₁ b₁ hab hcompact hsub
      have hclosure : closure (PParabolic.spaceTimeCylinder E a₁ b₁) =
          closure E ×ˢ Icc a₁ b₁ := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
      have hcompact' : IsCompact (closure E) := by
        have hcompact'' := hcompact.image continuous_fst
        simpa [hclosure, fst_image_prod, nonempty_Icc.mpr hab.le] using hcompact''
      rw [hclosure] at hsub
      exact hrawEnergy.2.2 E hE hcompact' a₁ b₁ hab hsub
    have hJforU : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q T) (uB j) J :=
      Wiener.Necessity.removal_coherent_gradient_congr_ae_open p (Q T) (hQopen T hT)
        raw (uB j) J hJraw hrawEqB
    have hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (Q T) (uB j) := by
      refine ⟨(hweakB j).1.1.mono_measure (Measure.restrict_mono hQΩ le_rfl),?_⟩
      intro E hE a₁ b₁ hab hcompact hsub
      exact (hweakB j).1.2 E hE a₁ b₁ hab hcompact (hsub.trans hQΩ)
    have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q T) (uB j) G := by
      refine ⟨hG.1.mono_measure (Measure.restrict_mono hQΩ le_rfl),?_⟩
      intro E hE a₁ b₁ hab hcompact hsub
      exact hG.2 E hE a₁ b₁ hab hcompact (hsub.trans hQΩ)
    have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
      p (Q T) (hQopen T hT) (uB j) hLocal G J hGQ hJforU ηT
    have hφQ : tsupport φ ⊆ Q T := by
      intro z hz
      obtain ⟨hx,htime,htop⟩ := hsφ hz
      exact ⟨hx,htime,htop.trans hcT⟩
    have hglobalToQ : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) G η.val z) =
        ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) G η.val z := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) G η.val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
            PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (uB j) G η.val (fun hm => hz (η.property.2.2 hm)))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
            PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (uB j) G η.val (fun hm => hz (hηT hm)))).symm
    have hrawToU : (∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) G η.val z) =
        ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw J ηT.val z := by
      exact hpair.trans (integral_congr_ae (by
        filter_upwards [hrawEqB] with z hz
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]))
    have hsourceTransport : (∫ z in Q T,
        ((j+1:ℕ):ℝ)*max (φ z-max (raw z) 0) 0*ηT.val z) =
        ∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0*η.val z := by
      calc
        _ = ∫ z in Q T, ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0*η.val z := by
          exact integral_congr_ae (by
            filter_upwards [hrawEqB,ae_restrict_mem (hQopen T hT).measurableSet] with z hz hzQ
            have hnonneg := hboundsB j z (hQΩ hzQ)
            simp [ηT, hz, max_eq_left hnonneg.1])
        _ = ∫ z, ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0*η.val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (by
            intro z hz
            have hzK : z ∉ tsupport φ := fun hm => hz (hφQ hm)
            have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hzK
            rw [hφzero]
            have hreaction : max (0-max (uB j z) 0) 0 = 0 := by
              apply max_eq_right
              exact sub_nonpos.mpr (le_max_right (uB j z) 0)
            rw [hreaction]
            simp)
        _ = ∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0*η.val z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (by
            intro z hz
            have hzK : z ∉ tsupport φ := fun hm => hz (hKΩ hm)
            have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hzK
            rw [hφzero]
            have hreaction : max (0-max (uB j z) 0) 0 = 0 := by
              apply max_eq_right
              exact sub_nonpos.mpr (le_max_right (uB j z) 0)
            rw [hreaction]
            simp)).symm
    calc
      _ = ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) G η.val z := hglobalToQ
      _ = ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw J ηT.val z := hrawToU
      _ = ∫ z in Q T, ((j+1:ℕ):ℝ)*max (φ z-max (raw z) 0) 0*ηT.val z := hsrc ηT
      _ = _ := hsourceTransport
  have hKclosed : IsClosed (tsupport φ) := isClosed_tsupport φ
  have hKtime : ∀ z ∈ tsupport φ, z.2 < c := by
    intro z hz
    have hz' := hsφ hz
    exact hz'.2.2
  have hO : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  let hRiesz := PParabolic.existsUnique_rieszMeasure p Ω hO (uB j) (hweakB j)
  let μ : Measure Ω := Classical.choose hRiesz
  have hμspec := Classical.choose_spec hRiesz
  obtain ⟨hμloc,hμreg,Gμ,hGμ,hμrep⟩ := hμspec.1
  have hoff (η : PParabolic.Analysis.smoothTestSubmodule Ω)
      (hη : tsupport η.val ⊆ Ω \ tsupport φ) :
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) Gμ η.val z) = 0 := by
    rw [hGlobalSource j η Gμ hGμ]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    by_cases hzK : z ∈ tsupport φ
    · have hηzero : η.val z = 0 := image_eq_zero_of_notMem_tsupport (fun hm => (hη hm).2 hzK)
      simp [hηzero]
    · have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hzK
      rw [hφzero]
      have huNonneg := hboundsB j z hz
      have hreaction : max (0 - max (uB j z) 0) 0 = 0 := by
        apply max_eq_right
        exact sub_nonpos.mpr (le_max_right (uB j z) 0)
      rw [hreaction]
      simp
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  have hμsupport : μ.support ⊆ {z : Ω | z.val ∈ tsupport φ} :=
    PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation p hn Ω hO (uB j) Gμ μ
      (fun η => (hμrep η).2) (tsupport φ) hKclosed hoff
  have hcap := Wiener.Capacity.compact_height_capacity_off_source_bound hn p hpRange d (uB j)
    (hcontB j) (hboundsB j) (hweakB j) Gμ hGμ μ hμloc hμreg hμrep
    (fun z => ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0)
    (by
      intro z hz hzK
      have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hzK
      rw [hφzero]
      have hreaction : max (0-max (uB j z) 0) 0 = 0 := by
        apply max_eq_right
        exact sub_nonpos.mpr (le_max_right (uB j z) 0)
      rw [hreaction]
      simp)
    (by intro η; exact hGlobalSource j η Gμ hGμ)
  refine ⟨μ,hμloc,hμreg,⟨Gμ,hGμ,hμrep⟩,hμsupport,hcap,?_⟩
  intro η
  have hactualReaction :
      (∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-uB j z) 0*η.val z) =
        ∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0*η.val z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    have hnonneg := hboundsB j z hz
    rw [max_eq_left hnonneg.1]
  calc
    (∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-uB j z) 0*η.val z) =
        ∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-max (uB j z) 0) 0*η.val z := hactualReaction
    _ = ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (uB j) Gμ η.val z := (hGlobalSource j η Gμ hGμ).symm
    _ = ∫ z : Ω, η.val z.val ∂μ := (hμrep η).2

/-- The total added-penalty reaction on its compact source is bounded by the
finite-height capacity for a continuous potential represented by zero-data
penalty solutions on every horizon. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_actual_penalty_source_capacity_mass_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hφa : ∀ z, 0 ≤ φ z ∧ φ z ≤ a) (j : ℕ) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z ∧ u z ≤ a) ∧
      (∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ path : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
          (∀ T (hT : b < T),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) (path T hT)) ∧
          (∀ T (hT : b < T),
            ContinuousOn u (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
              (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (path T hT) t : PParabolic.Space n → ℝ)) ∧
        (∫⁻ z, ENNReal.ofReal
          (((j+1:ℕ):ℝ)*max (φ z-max (u z) 0) 0)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) ≤
          PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2)
            ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
            (Subtype.val ⁻¹' tsupport φ)) := by
  classical
  obtain ⟨u,hcont,hbound,hweak,hpath,hμdata⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_actual_penalty_reaction_capacity_bound hn p hp2 R b c a hR hbc ha
      φ hφ hcφ hsφ hφa j
  rcases hpath with ⟨hpE,path,hsol,hrep⟩
  rcases hμdata with ⟨μ,hμloc,hμreg,_hgradient,hμsupport,hcap,hsource⟩
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b c
  let K : Set Ω := Subtype.val ⁻¹' tsupport φ
  have hO : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo
  have hKΩ : tsupport φ ⊆ Ω := hsφ.trans (by intro z hz; exact ⟨hz.1,hz.2.1⟩)
  have hKQ : tsupport φ ⊆ Q := hsφ
  have hKcompact : IsCompact K :=
    (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hcφ
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKΩ)
  let f : Ω → ℝ := fun z => ((j+1:ℕ):ℝ)*max (φ z.val-u z.val) 0
  have hfcont : Continuous f := by
    dsimp [f]
    have hucont : Continuous (fun z : Ω => u z.val) :=
      hcont.comp_continuous continuous_subtype_val (fun z => z.property)
    exact continuous_const.mul (((hφ.comp continuous_subtype_val).sub hucont).max continuous_const)
  have hfoff (z : Ω) (hz : z ∉ K) : f z = 0 := by
    have hφzero : φ z.val = 0 := image_eq_zero_of_notMem_tsupport (by
      simpa only [K, Set.mem_preimage, Subtype.coe_eta] using hz)
    have huNonneg := hbound z.val z.property
    have hreact : max (0-u z.val) 0 = 0 := by
      apply max_eq_right
      exact sub_nonpos.mpr huNonneg.1
    change ((j+1:ℕ):ℝ)*max (φ z.val-u z.val) 0 = 0
    rw [hφzero,hreact]
    simp
  have hfsupp : tsupport f ⊆ K := by
    apply closure_minimal ?_ hKcompact.isClosed
    intro z hz
    change f z ≠ 0 at hz
    by_contra hzK
    exact hz (hfoff z hzK)
  let fC : C_c(Ω, ℝ) :=
    ⟨⟨f, hfcont⟩, hKcompact.of_isClosed_subset isClosed_closure hfsupp⟩
  let F : C_c(PParabolic.Space n × ℝ, ℝ) := PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hO fC
  have hFsupport : tsupport (F : PParabolic.Space n × ℝ → ℝ) ⊆ tsupport φ := by
    rw [show (F : PParabolic.Space n × ℝ → ℝ) = PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hO fC by rfl,
      PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest]
    rintro z ⟨w, hw, rfl⟩
    change w ∈ tsupport f at hw
    have hwK := hfsupp hw
    simpa [K] using hwK
  have hFoff (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) : (F : PParabolic.Space n × ℝ → ℝ) z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzF
    exact hz (hKΩ (hFsupport hzF))
  have hFΩ (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (F : PParabolic.Space n × ℝ → ℝ) z = f ⟨z,hz⟩ := by
    change (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hO fC) z = f ⟨z,hz⟩
    rw [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hO fC z hz]
    rfl
  have hFint : Integrable (F : PParabolic.Space n × ℝ → ℝ) volume :=
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hFnonneg : ∀ᵐ z ∂volume, 0 ≤ (F : PParabolic.Space n × ℝ → ℝ) z := by
    apply ae_of_all
    intro z
    by_cases hz : z ∈ Ω
    · rw [hFΩ z hz]
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    · simp [hFoff z hz]
  obtain ⟨χ,hχ01,hχone⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hO hcφ hKΩ
  have hχK (z : Ω) (hz : z ∈ K) : χ.val z.val = 1 :=
    (subset_of_mem_nhdsSet hχone) (by simpa [K] using hz)
  have hμae : ∀ᵐ z ∂μ, z ∈ K := by
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact hμsupport hz
  have hμfull : μ Set.univ = μ K := by
    apply measure_congr
    filter_upwards [hμae] with z hz
    exact iff_of_true (Set.mem_univ z) hz
  have hμfinite : μ Set.univ < ⊤ := by
    rw [hμfull]
    exact hKcompact.measure_lt_top
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  let : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hχint : Integrable (fun z : Ω => χ.val z.val) μ :=
    PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ χ
  have hχmass : (∫ z : Ω, χ.val z.val ∂μ) = (μ Set.univ).toReal := by
    calc
      _ = ∫ _ : Ω, (1:ℝ) ∂μ := integral_congr_ae
        (hμae.mono fun z hz => hχK z hz)
      _ = _ := by rw [integral_const]; simp [measureReal_def]
  have hsourceSub :
      (∫ z in Ω, (F : PParabolic.Space n × ℝ → ℝ) z * χ.val z ∂volume) =
        ∫ z : Ω, χ.val z.val ∂μ := by
    calc
      _ = ∫ z in Ω, ((j+1:ℕ):ℝ)*max (φ z-u z) 0*χ.val z ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
        rw [hFΩ z hz]
      _ = ∫ z : Ω, χ.val z.val ∂μ := hsource χ
  have hsourceIntegral :
      (∫ z in Ω, (F : PParabolic.Space n × ℝ → ℝ) z ∂volume) = (μ Set.univ).toReal := by
    calc
      _ = ∫ z in Ω, (F : PParabolic.Space n × ℝ → ℝ) z * χ.val z ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
        by_cases hzφ : z ∈ tsupport φ
        · have hK : (⟨z,hz⟩ : Ω) ∈ K := by simpa [K] using hzφ
          rw [hχK ⟨z,hz⟩ hK]
          ring
        · have hnotK : (⟨z,hz⟩ : Ω) ∉ K := by simpa [K] using hzφ
          have hfzero := hfoff ⟨z,hz⟩ hnotK
          rw [hFΩ z hz]
          simp [hfzero]
      _ = (μ Set.univ).toReal := hsourceSub.trans hχmass
  have hsourceGlobal :
      (∫ z, (F : PParabolic.Space n × ℝ → ℝ) z ∂volume) = (μ Set.univ).toReal := by
    calc
      _ = ∫ z in Ω, (F : PParabolic.Space n × ℝ → ℝ) z ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hFoff).symm
      _ = _ := hsourceIntegral
  have hlinGlobal :
      (∫⁻ z, ENNReal.ofReal ((F : PParabolic.Space n × ℝ → ℝ) z) ∂volume) = μ Set.univ := by
    calc
      _ = ENNReal.ofReal (∫ z, (F : PParabolic.Space n × ℝ → ℝ) z ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hFint hFnonneg).symm
      _ = ENNReal.ofReal ((μ Set.univ).toReal) := congrArg ENNReal.ofReal hsourceGlobal
      _ = μ Set.univ := ENNReal.ofReal_toReal (ne_of_lt hμfinite)
  let fAmbient : PParabolic.Space n × ℝ → ℝ := fun z =>
    ((j+1:ℕ):ℝ)*max (φ z-max (u z) 0) 0
  have hfaoff (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport φ) : fAmbient z = 0 := by
    have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [fAmbient,hφzero]
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  have hFQ (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      (F : PParabolic.Space n × ℝ → ℝ) z = fAmbient z := by
    have hzΩ := hQΩ hz
    have hu := hbound z hzΩ
    calc
      (F : PParabolic.Space n × ℝ → ℝ) z = f ⟨z,hzΩ⟩ := hFΩ z hzΩ
      _ = fAmbient z := by simp [f, fAmbient, max_eq_left hu.1]
  have hlinQ :
      (∫⁻ z in Q, ENNReal.ofReal (fAmbient z) ∂volume) =
        ∫⁻ z, ENNReal.ofReal ((F : PParabolic.Space n × ℝ → ℝ) z) ∂volume := by
    rw [← lintegral_indicator hQ]
    apply lintegral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ Q
    · simp [hz, hFQ z hz]
    · have hFz : (F : PParabolic.Space n × ℝ → ℝ) z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzF
        exact hz (hKQ (hFsupport hzF))
      simp [hz, hFz]
  have hμc : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c = volume.restrict Q := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Q,PParabolic.spaceTimeCylinder,
      Measure.volume_eq_prod,← Measure.prod_restrict]
  have hcapMass :
      (∫⁻ z, ENNReal.ofReal (fAmbient z)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) ≤
        PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2)
          ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
          (Subtype.val ⁻¹' tsupport φ) := by
    calc
      _ = ∫⁻ z in Q, ENNReal.ofReal (fAmbient z) ∂volume := by rw [hμc]
      _ = ∫⁻ z, ENNReal.ofReal ((F : PParabolic.Space n × ℝ → ℝ) z) ∂volume := hlinQ
      _ = μ Set.univ := hlinGlobal
      _ = μ K := hμfull
      _ ≤ _ := hcap
  exact ⟨u,hcont,hbound,⟨hpE,path,hsol,hrep,hcapMass⟩⟩

/-- Transfer the actual added-penalty source mass bound to any raw energy
representative of the same zero-data evolution path. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a) (j : ℕ)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hz : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z)
    (Z : PParabolic.Space n × ℝ → ℝ) (GZ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEZ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T Z GZ)
    (hZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (z.interior t : PParabolic.Space n → ℝ)) :
    (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) ≤
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩ := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    have hn' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hcrit : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
      nlinarith
    exact hcrit.trans hp2
  obtain ⟨u,hcont,_hbound,hpE',path,hsol,hrep,hcap⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_actual_penalty_source_capacity_mass_bound hn p hp2 R b T a hR hbT ha
      φ hφ hcφ hsφ hφa j
  obtain ⟨_hp,paths,_pathsU,_hsols,huniq,_rest⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation
      n hn p hpc R hR b T hbT a ha.le φ hφ hcφ hsφ hφa
  have hpath : z = path T hbT := by
    exact (huniq (j+1) T hbT z hz).trans
      ((huniq (j+1) T hbT (path T hbT) (hsol T hbT)).symm)
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) := by
    filter_upwards [hZ,(hrep T hbT).2] with t hzt hut
    calc
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) := hzt
      _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((path T hbT).interior t : PParabolic.Space n → ℝ) := by rw [hpath]
      _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) := hut.symm
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Q,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hZm : AEStronglyMeasurable Z (volume.restrict Q) := by
    rw [← hμ]
    exact hEZ.value_memLp.aestronglyMeasurable
  have hum : AEStronglyMeasurable u (volume.restrict Q) :=
    (hcont.mono hQΩ).aestronglyMeasurable hQopen.measurableSet
  have hZu : Z =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u := by
    rw [hμ]
    exact Wiener.Necessity.removal_ae_sections_cylinder D b T Z u hZm hum hsections
  have hr : (fun y => ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T]
      (fun y => ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (u y) 0) 0)) := by
    filter_upwards [hZu] with y hy
    rw [hy]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (u y) 0) 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := lintegral_congr_ae hr
    _ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩ := hcap

end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- The three actual zero-data penalty paths exist on the prescribed ball.
Their literal reactions satisfy the source ordering, including after the
added obstacle ends. The retained obstacle has no time-support restriction. -/
private theorem removal_penalty_path_reaction_order
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbt : b < T) (ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (N : ℕ) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun y => max (ψ y) (φ y))) v ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        u.interior t x ≤ v.interior t x ∧ z.interior t x ≤ v.interior t x ∧
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun y => max (ψ y) (φ y)) x t (v.interior t x) ≤
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) +
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ x t (z.interior t x) ∧
        (tstar < t.val →
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun y => max (ψ y) (φ y)) x t (v.interior t x) ≤
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hc : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2
      nlinarith
    exact hc.trans hp2
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχbounds (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨(hψbounds y).1.trans (le_max_left _ _), max_le (hψbounds y).2 (hφbounds y).2⟩
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  have huReact := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a ha ψ hψ hψbounds
  have hzReact := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a ha φ hφ hφbounds
  have hvReact := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a ha χ hχ hχbounds
  obtain ⟨u, hu, _, _⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
    n hn p hpE D (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    b T hbt ((N : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) huReact 0
  obtain ⟨z, hz, _, _⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
    n hn p hpE D (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    b T hbt ((N : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) hzReact 0
  obtain ⟨v, hv, _, _⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
    n hn p hpE D (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    b T hbt ((N : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N χ) hvReact 0
  have huv := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE b T hbt N
    a a ha ha ψ χ hψ hχ hψbounds hχbounds 0 le_rfl
    (fun y => by simpa only [add_zero, χ] using le_max_left (ψ y) (φ y)) u v hu hv
  have hzv := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE b T hbt N
    a a ha ha φ χ hφ hχ hφbounds hχbounds 0 le_rfl
    (fun y => by simpa only [add_zero, χ] using le_max_right (ψ y) (φ y)) z v hz hv
  refine ⟨hpE,u,z,v,hu,hz,hv,?_⟩
  intro t
  filter_upwards [huv (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hzv (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hux hzx
  have huvx : u.interior t x ≤ v.interior t x := by
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed, add_zero] using hux
  have hzvx : z.interior t x ≤ v.interior t x := by
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed, add_zero] using hzx
  refine ⟨huvx,hzvx,?_,?_⟩
  · simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    have h₁ : max (ψ (x,t.val) - max (v.interior t x) 0) 0 ≤
        max (ψ (x,t.val) - max (u.interior t x) 0) 0 :=
      max_le_max (sub_le_sub_left (max_le_max huvx le_rfl) _) le_rfl
    have h₂ : max (φ (x,t.val) - max (v.interior t x) 0) 0 ≤
        max (φ (x,t.val) - max (z.interior t x) 0) 0 :=
      max_le_max (sub_le_sub_left (max_le_max hzvx le_rfl) _) le_rfl
    have hnN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases le_total (ψ (x,t.val)) (φ (x,t.val)) with h | h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg hnN (le_max_right (ψ (x,t.val) - max (u.interior t x) 0) 0)]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg hnN (le_max_right (φ (x,t.val) - max (z.interior t x) 0) 0)]
  · intro ht
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    rw [hend (x,t.val) ht, max_eq_left (hψbounds (x,t.val)).1]
    exact mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left (max_le_max huvx le_rfl) _) le_rfl)
      (Nat.cast_nonneg N)

/-- The source ordering holds for raw energy representatives of the same
three actual penalty paths, whose weak equations carry their literal reactions. -/
private theorem removal_penalty_raw_reaction_order
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbt : b < T) (ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (N : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y) =
          ∫ y in Q, (N : ℝ) * max (ψ y - max (U y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Z GZ η y) =
          ∫ y in Q, (N : ℝ) * max (φ y - max (Z y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y) =
          ∫ y in Q, (N : ℝ) * max (max (ψ y) (φ y) - max (V y) 0) 0 * η.val y) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        U (x,t.val) ≤ V (x,t.val) ∧ Z (x,t.val) ≤ V (x,t.val) ∧
        (N : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
          (N : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0 +
          (N : ℝ) * max (φ (x,t.val) - max (Z (x,t.val)) 0) 0 ∧
        (tstar < t.val →
          (N : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
            (N : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0) := by
  dsimp only
  obtain ⟨hpE,u,z,v,hu,hz,hv,horder⟩ :=
    removal_penalty_path_reaction_order hn p hp2 R b T a tstar hR hbt ha
      ψ φ hψ hφ hψbounds hφbounds hend N
  have hχ : Continuous (fun y => max (ψ y) (φ y)) := hψ.max hφ
  have hχbounds (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨(hψbounds y).1.trans (le_max_left _ _), max_le (hψbounds y).2 (hφbounds y).2⟩
  obtain ⟨U,GU,hEU,_hrawU,hshareU,heqU⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt N a ha ψ hψ hψbounds u hu
  obtain ⟨Z,GZ,hEZ,_hrawZ,hshareZ,heqZ⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt N a ha φ hφ hφbounds z hz
  obtain ⟨V,GV,hEV,_hrawV,hshareV,heqV⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt N a ha (fun y => max (ψ y) (φ y))
      hχ hχbounds v hv
  refine ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,?_,heqU,heqZ,heqV,?_⟩
  · filter_upwards [hshareU,hshareZ,hshareV] with t hU hZ hV
    exact ⟨hU,hZ,hV⟩
  · filter_upwards [hshareU,hshareZ,hshareV] with t hU hZ hV
    filter_upwards [hU,hZ,hV,horder t] with x hxU hxZ hxV hx
    rcases hx with ⟨hUV,hZV,hreactions,hlate⟩
    rw [← hxU, ← hxV] at hUV
    rw [← hxZ, ← hxV] at hZV
    rw [← hxU, ← hxZ, ← hxV] at hreactions
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty] at hreactions
    refine ⟨hUV,hZV,hreactions,?_⟩
    intro ht
    have hh := hlate ht
    rw [← hxU, ← hxV] at hh
    simpa only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty] using hh

private theorem removal_cylinder_order_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod


private theorem removal_ordered_reactions_unforced_difference
    {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : Bornology.IsBounded D)
    (b T tstar : ℝ) (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequ : ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, g y * η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (heqv : ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, tstar < y.2 → f y ≤ g y)
    (η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (hη : ∀ y, 0 ≤ η.val y)
    (hηtime : ∀ y ∈ tsupport η.val, tstar < y.2) :
    (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hηlp : MemLp η.val 1 μ :=
    η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
  have hfi : Integrable (fun y => f y * η.val y) μ := hf.integrable_mul hηlp
  have hgi : Integrable (fun y => g y * η.val y) μ := hg.integrable_mul hηlp
  have hvi : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val) μ :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hv) hD η.property.1 η.property.2.1)
  have hui : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val) μ :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hu) hD η.property.1 η.property.2.1)
  have hle : (∫ y, f y * η.val y ∂μ) ≤ ∫ y, g y * η.val y ∂μ := by
    apply integral_mono_ae hfi hgi
    filter_upwards [horder] with y hy
    by_cases ht : tstar < y.2
    · exact mul_le_mul_of_nonneg_right (hy ht) (hη y)
    · have hzero : η.val y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hmem => ht (hηtime y hmem))
      simp only [hzero,mul_zero,le_refl]
  have hid : (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) ∂μ) =
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y ∂μ) -
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y ∂μ := by
    rw [← integral_sub hvi hui]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
    ring
  rw [hid,heqv η,hequ η]
  linarith



theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbt : b < T) (ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (N : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y) =
          ∫ y in Q, (N : ℝ) * max (ψ y - max (U y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Z GZ η y) =
          ∫ y in Q, (N : ℝ) * max (φ y - max (Z y) 0) 0 * η.val y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y) =
          ∫ y in Q, (N : ℝ) * max (max (ψ y) (φ y) - max (V y) 0) 0 * η.val y) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        U (x,t.val) ≤ V (x,t.val) ∧ Z (x,t.val) ≤ V (x,t.val) ∧
        (N : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
          (N : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0 +
          (N : ℝ) * max (φ (x,t.val) - max (Z (x,t.val)) 0) 0 ∧
        (tstar < t.val →
          (N : ℝ) * max (max (ψ (x,t.val)) (φ (x,t.val)) - max (V (x,t.val)) 0) 0 ≤
            (N : ℝ) * max (ψ (x,t.val) - max (U (x,t.val)) 0) 0) ) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      MemLp (fun y => (N : ℝ) * max (φ y-max (Z y) 0) 0)
        (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ (N : ℝ) * max (φ y-max (Z y) 0) 0) ∧
      MemLp (fun y => (N : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
        (N : ℝ) * max (ψ y-max (U y) 0) 0) p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        (N : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
          (N : ℝ) * max (ψ y-max (U y) 0) 0 ≤
            (N : ℝ) * max (φ y-max (Z y) 0) 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, ((N : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0 -
          (N : ℝ) * max (ψ y-max (U y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) := by
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hμ : μ = volume.restrict Q := by
    simp only [μ, Q, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,heqU,heqZ,heqV,hsource⟩ :=
    Wiener.Necessity.removal_penalty_raw_reaction_order hn p hp2 R b T a tstar hR hbt ha
      ψ φ hψ hφ hψbounds hφbounds hend N
  let rU : PParabolic.Space n × ℝ → ℝ := fun y => (N : ℝ) * max (ψ y-max (U y) 0) 0
  let rZ : PParabolic.Space n × ℝ → ℝ := fun y => (N : ℝ) * max (φ y-max (Z y) 0) 0
  let rV : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N : ℝ) * max (max (ψ y) (φ y)-max (V y) 0) 0
  have hχ : Continuous (fun y => max (ψ y) (φ y)) := hψ.max hφ
  have hχbounds (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨(hψbounds y).1.trans (le_max_left _ _), max_le (hψbounds y).2 (hφbounds y).2⟩
  have hrUmeas : AEStronglyMeasurable rU μ := by
    dsimp only [rU]
    exact (aemeasurable_const.mul ((hψ.aemeasurable.sub
      (hEU.value_memLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hrVmeas : AEStronglyMeasurable rV μ := by
    dsimp only [rV]
    exact (aemeasurable_const.mul ((hχ.aemeasurable.sub
      (hEV.value_memLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hrZmeas : AEStronglyMeasurable rZ μ := by
    dsimp only [rZ]
    exact (aemeasurable_const.mul ((hφ.aemeasurable.sub
      (hEZ.value_memLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hrUbound (y : PParabolic.Space n × ℝ) : ‖rU y‖ ≤ (N : ℝ)*a := by
    dsimp only [rU]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hψbounds y).2) ha) (Nat.cast_nonneg N)
  have hrVbound (y : PParabolic.Space n × ℝ) : ‖rV y‖ ≤ (N : ℝ)*a := by
    dsimp only [rV]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hχbounds y).2) ha) (Nat.cast_nonneg N)
  have hrZbound (y : PParabolic.Space n × ℝ) : ‖rZ y‖ ≤ (N : ℝ)*a := by
    dsimp only [rZ]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hφbounds y).2) ha) (Nat.cast_nonneg N)
  have hrU : MemLp rU (⊤ : ℝ≥0∞) μ := MemLp.of_bound hrUmeas _ (ae_of_all _ hrUbound)
  have hrV : MemLp rV (⊤ : ℝ≥0∞) μ := MemLp.of_bound hrVmeas _ (ae_of_all _ hrVbound)
  have hrZ : MemLp rZ (⊤ : ℝ≥0∞) μ := MemLp.of_bound hrZmeas _ (ae_of_all _ hrZbound)
  have hrZ0 : ∀ᵐ y ∂μ, 0 ≤ rZ y :=
    ae_of_all _ (fun y => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))
  have hrSigned : MemLp (fun y => rV y-rU y) p.dual.q μ :=
    (hrV.sub hrU).mono_exponent le_top
  have hUQ : AEStronglyMeasurable U (volume.restrict Q) := by
    rw [← hμ]
    exact hEU.value_memLp.aestronglyMeasurable
  have hVQ : AEStronglyMeasurable V (volume.restrict Q) := by
    rw [← hμ]
    exact hEV.value_memLp.aestronglyMeasurable
  have hUVsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U (x,t.val) ≤ V (x,t.val) := by
    filter_upwards [hsource] with t ht
    exact ht.mono fun _ hx => hx.1
  have hUV := Wiener.Necessity.removal_cylinder_order_of_sections D b T U V hUQ hVQ hUVsections
  rw [← hμ] at hUV
  have hpositive : ∀ᵐ y ∂μ, 0 ≤ V y-U y := hUV.mono fun _ hy => sub_nonneg.mpr hy
  have hrVQ : AEStronglyMeasurable rV (volume.restrict Q) := by rw [← hμ]; exact hrVmeas
  have hrUZQ : AEStronglyMeasurable (fun y => rU y+rZ y) (volume.restrict Q) := by
    rw [← hμ]
    exact hrUmeas.add hrZmeas
  have hsectionsAll : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rV (x,t.val) ≤ rU (x,t.val)+rZ (x,t.val) := by
    filter_upwards [hsource] with t ht
    filter_upwards [ht] with x hx
    exact hx.2.2.1
  have hglobal := Wiener.Necessity.removal_cylinder_order_of_sections D b T rV (fun y => rU y+rZ y)
    hrVQ hrUZQ hsectionsAll
  rw [← hμ] at hglobal
  have hmassSource : ∀ᵐ y ∂μ, rV y-rU y ≤ rZ y := by
    filter_upwards [hglobal] with y hy
    linarith
  let S : Set (PParabolic.Space n × ℝ) := {y | tstar < y.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  let rUlate := S.indicator rU
  let rVlate := S.indicator rV
  have hrUlate : AEStronglyMeasurable rUlate (volume.restrict Q) := by
    rw [← hμ]
    exact hrUmeas.indicator hS
  have hrVlate : AEStronglyMeasurable rVlate (volume.restrict Q) := by
    rw [← hμ]
    exact hrVmeas.indicator hS
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rVlate (x,t.val) ≤ rUlate (x,t.val) := by
    filter_upwards [hsource] with t ht
    filter_upwards [ht] with x hx
    by_cases htime : tstar < t.val
    · have hmem : (x,t.val) ∈ S := htime
      simpa only [rVlate,rUlate,indicator_of_mem hmem,rU,rV] using
        hx.2.2.2 htime
    · simp [rVlate,rUlate,S,htime]
  have hlate := Wiener.Necessity.removal_cylinder_order_of_sections D b T rVlate rUlate
    hrVlate hrUlate hsections
  rw [← hμ] at hlate
  have hlate' : ∀ᵐ y ∂μ, tstar < y.2 → rV y ≤ rU y := by
    filter_upwards [hlate] with y hy ht
    have hmem : y ∈ S := ht
    simpa only [rVlate,rUlate,indicator_of_mem hmem] using hy
  have hequ (η : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y ∂μ) = ∫ y, rU y*η.val y ∂μ := by
    rw [hμ]
    exact heqU η
  have heqv (η : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y ∂μ) = ∫ y, rV y*η.val y ∂μ := by
    rw [hμ]
    exact heqV η
  refine ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,heqU,heqZ,heqV,
    hsource,hpositive,hrZ,hrZ0,hrSigned,hmassSource,?_,?_⟩
  · intro η
    have hηlp : MemLp η.val 1 μ :=
      η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
    have hriU : Integrable (fun y => rU y*η.val y) μ := hrU.integrable_mul hηlp
    have hriV : Integrable (fun y => rV y*η.val y) μ := hrV.integrable_mul hηlp
    have hiU := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hEU) (PParabolic.Analysis.isBounded_euclideanBall R)
      η.property.1 η.property.2.1)
    have hiV := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hEV) (PParabolic.Analysis.isBounded_euclideanBall R)
      η.property.1 η.property.2.1)
    calc
      _ = (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y ∂μ) -
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y ∂μ := by
        rw [← integral_sub hiV hiU]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
        ring
      _ = (∫ y, rV y*η.val y ∂μ) - ∫ y, rU y*η.val y ∂μ := by rw [heqv η,hequ η]
      _ = _ := by
        rw [← integral_sub hriV hriU]
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp only [rV,rU]
        ring
  · intro η hη hηtime
    exact Wiener.Necessity.removal_ordered_reactions_unforced_difference p D (PParabolic.Analysis.isBounded_euclideanBall R)
      b T tstar U V GU GV hEU hEV rV rU hrV hrU hequ heqv hlate' η hη hηtime

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity

/-- A signed forcing bounded above by a nonnegative source obeys the same cap estimate. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_cap_endpoint
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
    (gSource : PParabolic.Space n × ℝ → ℝ)
    (hgSource : MemLp gSource p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hgf : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, gSource y ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, gSource y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)))
    (k : ℝ) (hk : 0 < k) :
    let U := PParabolic.spaceTimeCylinder D b T
    let W := U.indicator (fun y => u y-v y)
    let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
    let E := U.indicator (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
      (if 0 < u y-v y ∧ u y-v y < k then Gu y-Gv y else 0))
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, P t ≤ k*(∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      Integrable E volume ∧ (∫ y, E y) ≤ k*(∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let U := PParabolic.spaceTimeCylinder D b T
  let V := fun y : PParabolic.Space n × ℝ => u y-v y
  let K := fun y : PParabolic.Space n × ℝ => Gu y-Gv y
  let F := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let W := U.indicator V
  let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
  let E := U.indicator (fun y => inner ℝ (F y)
    (if 0 < V y ∧ V y < k then K y else 0))
  let B := U.indicator (fun y => gSource y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))
  let Q := U.indicator f
  let d := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (∫ x, B (x,t.val))-(∫ x, E (x,t.val))
  let g := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => k*(∫ x, Q (x,t.val))
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hU : MeasurableSet U := ho.measurableSet.prod measurableSet_Ioo
  have hμ : μ = volume.restrict U := by
    simp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hu) ho hb hv)
  have hF : MemLp F p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hL := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  have hV2 : MemLp V 2 μ := hL.1.sub hL.2
  obtain ⟨P,hrep,hP0,hweak,hinc⟩ := PParabolic.Boundary.Internal.Necessity.original_bounded_mixed_cap_zero_initial hn p D ho hb hbt
    V K F gSource hV hV2 htrace hpositive hF hgSource hequation hinitial k hk
  have hdist := PParabolic.Boundary.Internal.LocalEnergy.Weak.AveragedResidual.original_bounded_mixed_cap_distribution hn p D ho hb hbt
    V K F gSource hV htrace hpositive hF hgSource hequation k hk
  have hJid : J = U.indicator (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)) := by
    funext y
    by_cases hy : y ∈ U
    · simp [J,W,hy]
    · simp [J,W,hy,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hk.le (le_refl 0)]
  have hJ : Integrable J volume := by
    rw [hJid,integrable_indicator_iff hU]
    change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)) (volume.restrict U)
    rw [← hμ]
    exact hdist.1
  have hEint : Integrable E volume := by
    dsimp only [E]
    rw [integrable_indicator_iff hU]
    change Integrable (fun y => inner ℝ (F y)
      (if 0 < V y ∧ V y < k then K y else 0)) (volume.restrict U)
    rw [← hμ]
    exact hdist.2.1
  have hBint : Integrable B volume := by
    dsimp only [B]
    rw [integrable_indicator_iff hU]
    change Integrable (fun y => gSource y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y)) (volume.restrict U)
    rw [← hμ]
    exact hdist.2.2.1
  have hfi : Integrable f μ := hf.integrable le_top
  have hQ : Integrable Q volume := by
    dsimp only [Q]
    rw [integrable_indicator_iff hU]
    change Integrable f (volume.restrict U)
    rw [← hμ]
    exact hfi
  have hfglobal : ∀ᵐ y ∂volume, y ∈ U → 0 ≤ f y :=
    (ae_restrict_iff' hU).mp (by rw [← hμ]; exact hf0)
  have hQ0 : ∀ᵐ y ∂volume, 0 ≤ Q y := by
    filter_upwards [hfglobal] with y hy
    by_cases hyU : y ∈ U
    · simpa only [Q,indicator_of_mem hyU] using hy hyU
    · simp only [Q,indicator_of_notMem hyU,le_refl]
  have hgfglobal : ∀ᵐ y ∂volume, y ∈ U → gSource y ≤ f y :=
    (ae_restrict_iff' hU).mp (by rw [← hμ]; exact hgf)
  have hBQ : ∀ᵐ y ∂volume, B y ≤ k*Q y := by
    filter_upwards [hfglobal,hgfglobal] with y hy hgy
    by_cases hyU : y ∈ U
    · simp only [B,Q,indicator_of_mem hyU]
      have hc : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y) ≤ k := min_le_left _ _
      have hc0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y) := by
        change 0 ≤ min k (max (V y) 0)
        exact le_min hk.le (le_max_right _ _)
      have hm := mul_le_mul_of_nonneg_left hc (hy hyU)
      have hs := mul_le_mul_of_nonneg_right (hgy hyU) hc0
      nlinarith only [hm,hs]
    · simp only [B,Q,indicator_of_notMem hyU,mul_zero,le_refl]
  have hE0 (y : PParabolic.Space n × ℝ) : 0 ≤ E y := by
    by_cases hyU : y ∈ U
    · simp only [E,indicator_of_mem hyU]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p (Gu y) (Gv y)
      · simp
    · simp [E,hyU]
  have hJprod : Integrable J ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hJ
  have hEprod : Integrable E ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hEint
  have hBprod : Integrable B ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hBint
  have hQprod : Integrable Q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hQ
  have hQ0prod : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod volume, 0 ≤ Q y := by
    simpa only [← Measure.volume_eq_prod] using hQ0
  have hBQprod : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod volume, B y ≤ k*Q y := by
    simpa only [← Measure.volume_eq_prod] using hBQ
  have hQ0s := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hQ0prod)
  have hBQs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hBQprod)
  have hdreal : Integrable (fun t : ℝ => (∫ x, B (x,t))-(∫ x, E (x,t))) volume :=
    hBprod.integral_prod_right.sub hEprod.integral_prod_right
  have hgreal : Integrable (fun t : ℝ => k*(∫ x, Q (x,t))) volume :=
    hQprod.integral_prod_right.const_mul k
  have hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hdreal.integrableOn))
  have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hgreal.integrableOn))
  have hderiv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, d t ≤ g t := by
    dsimp only [d,g]
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T)
      (P := fun t => (∫ x, B (x,t))-(∫ x, E (x,t)) ≤ k*(∫ x, Q (x,t)))).mpr
    apply ae_restrict_of_ae
    filter_upwards [hBprod.prod_left_ae,hEprod.prod_left_ae,hQprod.prod_left_ae,hBQs] with t hBt hEt hQt hineq
    have hi := integral_mono_ae hBt (hQt.const_mul k) hineq
    rw [integral_const_mul] at hi
    have hpos : 0 ≤ ∫ x, E (x,t) := integral_nonneg fun x => hE0 (x,t)
    linarith
  have hgnonnegReal : ∀ᵐ t ∂volume, 0 ≤ k*(∫ x, Q (x,t)) := by
    filter_upwards [hQ0s] with t ht
    exact mul_nonneg hk.le (integral_nonneg_of_ae ht)
  have hgnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ g t :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (ae_restrict_of_ae hgnonnegReal)
  have hQint : (∫ y, Q y) = ∫ y, f y ∂μ := by
    dsimp only [Q]
    rw [integral_indicator hU,← hμ]
  have hG : (∫ t, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ k*(∫ y, f y ∂μ) := by
    calc
      _ = ∫ t in Ioo b T, k*(∫ x, Q (x,t)) := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
      _ ≤ ∫ t, k*(∫ x, Q (x,t)) :=
        integral_mono_measure Measure.restrict_le_self hgnonnegReal hgreal
      _ = k*(∫ y, Q y) := by rw [integral_const_mul,← integral_prod_symm Q hQprod,← Measure.volume_eq_prod]
      _ = _ := by rw [hQint]
  have hUtime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hJprod.integral_prod_right.integrableOn))
  have hbound := PParabolic.Boundary.Internal.Evolution.continuous_scalar_distributional_primitive_endpoint_bound hbt
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) d g P hUtime hd hg hweak hrep hP0
    hderiv hgnonneg (k*(∫ y, f y ∂μ)) hG
  let Pplus : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨fun t => max (P t) 0, P.continuous.max continuous_const⟩
  have hPP : P = Pplus := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt P Pplus (by
    filter_upwards [hrep] with t ht
    have hn : 0 ≤ P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      rw [← ht]
      exact integral_nonneg fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hk.le _
    change P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = max (P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
    exact (max_eq_left hn).symm)
  have hPt0 : 0 ≤ P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
    have he := congrArg (fun A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T,ℝ) => A (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) hPP
    change P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) 0 at he
    exact (le_max_right _ _).trans_eq he.symm
  have htimeIntegral (A : PParabolic.Space n × ℝ → ℝ) (hA : Integrable A volume)
      (hAzero : ∀ y, y.2 ∉ Ioo b T → A y = 0) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, A (x,t.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ y, A y := by
    have hAp : Integrable A ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hA
    calc
      _ = ∫ t in Ioo b T, ∫ x, A (x,t) := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
      _ = ∫ t, ∫ x, A (x,t) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        exact integral_eq_zero_of_ae (ae_of_all _ fun x => hAzero (x,t) ht)
      _ = _ := (integral_prod_symm A hAp).symm
  have hEtotal := htimeIntegral E hEint (by
    intro y hy
    have hny : y ∉ U := fun h => hy h.2
    simp [E,hny])
  have hBtotal := htimeIntegral B hBint (by
    intro y hy
    have hny : y ∉ U := fun h => hy h.2
    simp [B,hny])
  have hBT : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, B (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hBprod.integral_prod_right.integrableOn))
  have hET : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, E (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hEprod.integral_prod_right.integrableOn))
  have hfullslice : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
      ext t
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,mem_ofPred_eq,mem_univ,iff_true]
      exact ⟨t.property.1,t.property.2.le⟩
    simp only [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure,hs,Measure.restrict_univ]
  have hterminal := hinc (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
  rw [hP0,sub_zero,hfullslice,integral_sub hBT hET,hEtotal,hBtotal] at hterminal
  have hforcing : (∫ y, B y) ≤ k*(∫ y, f y ∂μ) := by
    calc
      _ ≤ ∫ y, k*Q y := integral_mono_ae hBint (hQ.const_mul k) hBQ
      _ = _ := by rw [integral_const_mul,hQint]
  have henergy : (∫ y, E y) ≤ k*(∫ y, f y ∂μ) := by linarith
  exact ⟨P,hrep,hbound,hEint,henergy⟩


/-- The signed forcing version of the bounded-domain slice-mass estimate. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_slice_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
    (gSource : PParabolic.Space n × ℝ → ℝ)
    (hgSource : MemLp gSource p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hgf : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, gSource y ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, gSource y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x in D, ENNReal.ofReal (u (x,t)-v (x,t))) ≤
        ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let M : ℝ := ∫ y, f y ∂μ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hfi : Integrable f μ := hf.integrable le_top
  have hM : 0 ≤ M := integral_nonneg_of_ae hf0
  have hMext : ENNReal.ofReal M = ∫⁻ y, ENNReal.ofReal (f y) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfi hf0
  have hcap (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t)-v (x,t))) ≤
        PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M := by
    have he : 0 < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
    obtain ⟨P,hrep,hbound,_hE,_henergy⟩ := PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_cap_endpoint hn p D ho hb hbt
      u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 gSource hgSource hgf hequation hinitial (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) he
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T) (P := fun t =>
      (∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t)-v (x,t))) ≤
        PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M)).mp
    filter_upwards [hrep] with t ht
    have hJ : (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
        ((PParabolic.spaceTimeCylinder D b T).indicator (fun y => u y-v y) (x,t.val))) =
        D.indicator (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t.val)-v (x,t.val))) := by
      funext x
      by_cases hx : x ∈ D
      · have hy : (x,t.val) ∈ PParabolic.spaceTimeCylinder D b T := ⟨hx,t.property⟩
        simp [hy,hx]
      · have hy : (x,t.val) ∉ PParabolic.spaceTimeCylinder D b T := fun h => hx h.1
        simp [hy,hx,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos he.le (le_refl 0)]
    calc
      _ = ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
          ((PParabolic.spaceTimeCylinder D b T).indicator (fun y => u y-v y) (x,t.val)) := by
        rw [hJ,integral_indicator ho.measurableSet]
      _ = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := ht
      _ ≤ PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M := hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  obtain ⟨C,hL2s⟩ := hL2
  have hprimitive (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b T),
      Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) (volume.restrict D) ∧
      (∫ x in D, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) ≤ M := by
    filter_upwards [hcap j,hL2s] with t ht h2
    have he : 0 < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
    have hVint : Integrable (fun x => u (x,t)-v (x,t)) (volume.restrict D) :=
      (h2.1.sub h2.2.1).integrable (by norm_num)
    have hJ : Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
        (u (x,t)-v (x,t))) (volume.restrict D) := by
      simpa only [Pi.neg_apply,zero_sub,neg_neg] using
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable hVint.neg 0 (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) he.le)
    refine ⟨by simpa only [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive] using hJ.const_mul (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹, ?_⟩
    simp only [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive,integral_const_mul]
    calc
      _ ≤ (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹*(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M) :=
        mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr he.le)
      _ = M := by rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul]
  have hall : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ j : ℕ,
      Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) (volume.restrict D) ∧
      (∫ x in D, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) ≤ M := ae_all_iff.mpr hprimitive
  have horders := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpositive)
  filter_upwards [hall,hL2s,horders] with t ht h2 horder
  have hfatou := PParabolic.Boundary.Internal.Necessity.source_sign_primitives_bound_extended_mass (volume.restrict D)
    (fun x => u (x,t)-v (x,t)) (h2.1.sub h2.2.1).aestronglyMeasurable M hM ht
  have heq : (∫⁻ x in D, ENNReal.ofReal (u (x,t)-v (x,t))) =
      ∫⁻ x in D, ENNReal.ofReal (max (u (x,t)-v (x,t)) 0) := by
    apply lintegral_congr_ae
    filter_upwards [horder] with x hx
    change 0 ≤ u (x,t)-v (x,t) at hx
    rw [max_eq_left hx]
  rw [heq]
  exact hfatou.trans_eq hMext


/-- Two actual weak equations with ordered reactions after a time give the
unforced inequality for the difference with its literal difference flux. -/
private theorem ordered_reactions_unforced_difference
    {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : Bornology.IsBounded D)
    (b T tstar : ℝ) (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequ : ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, g y * η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (heqv : ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, tstar < y.2 → f y ≤ g y)
    (η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (hη : ∀ y, 0 ≤ η.val y)
    (hηtime : ∀ y ∈ tsupport η.val, tstar < y.2) :
    (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hηlp : MemLp η.val 1 μ :=
    η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
  have hfi : Integrable (fun y => f y * η.val y) μ := hf.integrable_mul hηlp
  have hgi : Integrable (fun y => g y * η.val y) μ := hg.integrable_mul hηlp
  have hvi : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val) μ :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hv) hD η.property.1 η.property.2.1)
  have hui : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val) μ :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hu) hD η.property.1 η.property.2.1)
  have hle : (∫ y, f y * η.val y ∂μ) ≤ ∫ y, g y * η.val y ∂μ := by
    apply integral_mono_ae hfi hgi
    filter_upwards [horder] with y hy
    by_cases ht : tstar < y.2
    · exact mul_le_mul_of_nonneg_right (hy ht) (hη y)
    · have hzero : η.val y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hmem => ht (hηtime y hmem))
      simp only [hzero,mul_zero,le_refl]
  have hid : (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) ∂μ) =
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y ∂μ) -
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y ∂μ := by
    rw [← integral_sub hvi hui]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
    ring
  rw [hid,heqv η,hequ η]
  linarith

end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem removal_integral_sq_eq_Lp_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp

theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_hpath_uniform_L2_slices {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T : ℝ} (hbt : b < T)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U V : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (v.interior t : PParabolic.Space n → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => U (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      MemLp (fun x => V (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∫ x in D, |U (x,t)|^2) + (∫ x in D, |V (x,t)|^2) ≤ C := by
  obtain ⟨Cu,hCu⟩ := (isCompact_range u.continuous).isBounded.exists_norm_le
  obtain ⟨Cv,hCv⟩ := (isCompact_range v.continuous).isBounded.exists_norm_le
  have hCu0 : 0 ≤ Cu := by
    let t : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨(b+T)/2, by linarith, by linarith⟩
    have h := hCu (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (Set.mem_range_self _)
    exact le_trans (norm_nonneg _) h
  have hCv0 : 0 ≤ Cv := by
    let t : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨(b+T)/2, by linarith, by linarith⟩
    have h := hCv (v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (Set.mem_range_self _)
    exact le_trans (norm_nonneg _) h
  let C : ℝ := Cu^2 + Cv^2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hU,hV] with t hUt hVt
  have hmemU : MemLp (fun x => U (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (memLp_congr_ae hUt).2 (Lp.memLp (u.interior t))
  have hmemV : MemLp (fun x => V (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (memLp_congr_ae hVt).2 (Lp.memLp (v.interior t))
  have htoU : ((Lp.memLp (u.interior t)).toLp (u.interior t : PParabolic.Space n → ℝ)) =
      u.interior t := by
    apply Lp.ext
    exact (Lp.memLp (u.interior t)).coeFn_toLp
  have htoV : ((Lp.memLp (v.interior t)).toLp (v.interior t : PParabolic.Space n → ℝ)) =
      v.interior t := by
    apply Lp.ext
    exact (Lp.memLp (v.interior t)).coeFn_toLp
  have hIU : (∫ x in D, |U (x,t.val)|^2) = ‖u.interior t‖^2 := by
    calc
      _ = ∫ x, (U (x,t.val))^2 ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        simp [PParabolic.FunctionSpaces.spatialMeasure]
      _ = ∫ x, ((u.interior t : PParabolic.Space n → ℝ) x)^2 ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [hUt] with x hx
        rw [hx]
      _ = ‖(Lp.memLp (u.interior t)).toLp (u.interior t : PParabolic.Space n → ℝ)‖^2 :=
        Wiener.Necessity.removal_integral_sq_eq_Lp_norm_sq (Lp.memLp (u.interior t))
      _ = ‖u.interior t‖^2 := by rw [htoU]
  have hIV : (∫ x in D, |V (x,t.val)|^2) = ‖v.interior t‖^2 := by
    calc
      _ = ∫ x, (V (x,t.val))^2 ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        simp [PParabolic.FunctionSpaces.spatialMeasure]
      _ = ∫ x, ((v.interior t : PParabolic.Space n → ℝ) x)^2 ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [hVt] with x hx
        rw [hx]
      _ = ‖(Lp.memLp (v.interior t)).toLp (v.interior t : PParabolic.Space n → ℝ)‖^2 :=
        Wiener.Necessity.removal_integral_sq_eq_Lp_norm_sq (Lp.memLp (v.interior t))
      _ = ‖v.interior t‖^2 := by rw [htoV]
  have hnormU : ‖u.interior t‖ ≤ Cu :=
    hCu (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (Set.mem_range_self _)
  have hnormV : ‖v.interior t‖ ≤ Cv :=
    hCv (v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (Set.mem_range_self _)
  refine ⟨hmemU,hmemV,?_⟩
  rw [hIU,hIV]
  dsimp [C]
  have hsqU : ‖u.interior t‖^2 ≤ Cu^2 :=
    (sq_le_sq₀ (norm_nonneg _) hCu0).2 hnormU
  have hsqV : ‖v.interior t‖^2 ≤ Cv^2 :=
    (sq_le_sq₀ (norm_nonneg _) hCv0).2 hnormV
  linarith

end Wiener.Necessity

public section
noncomputable section

open MeasureTheory Set Filter Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Evolution.Penalty
open scoped ENNReal Topology

namespace Wiener.Necessity

open Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- An actual penalty solution yields raw energy representatives tied to both
components of its original full Sobolev profile and to its literal reaction. -/
private theorem removal_penalty_path_full_raw_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (hbt : b < T) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y, (N : ℝ) * max (ψ y - max (U y) 0) 0 * φ.val y
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  obtain ⟨z,d,hw⟩ := hu.2
  obtain ⟨w,F,hrep,_hwLp,hFLp⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u z hw.1
  let zS : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (w y)
  have hfm : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp [f, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    exact (aemeasurable_const.mul
      (((hψ.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).aemeasurable.sub
        (hrep.1.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ (N : ℝ) * a := by
    apply Eventually.of_forall
    intro y
    rw [abs_of_nonneg (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hψa y.1 y.2 (w y)).1]
    exact (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hψa y.1 y.2 (w y)).2.1
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zS d := by
    filter_upwards [hw.2.2.2.2,hrep.2.2] with t ht hs
    intro q
    change d t q +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (q.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [ht q]
    apply integral_congr_ae
    filter_upwards [hs.1] with x hx
    change PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp x) =
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (w (x,t)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp x)
    rw [hx]
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zS d := hw.toFullEnergyWitness hp
  obtain ⟨U,G,hE,hshare,hjoint⟩ :=
    PParabolic.Regularity.Internal.Reception.Singular.exists_raw_of_forced_fullEnergy hn p ho hb hp hbt u zS d f
      ((N : ℝ) * a) hfull heq hfm hfb
  have hprofile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((zS t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((zS t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hshare,hfull.2.2.1] with t hs ht
    exact ⟨hs.1.trans ht.symm,hs.2⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    rw [← hμ]
    exact hE.value_memLp.aestronglyMeasurable
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      w (x,t) = U (x,t.val) := by
    filter_upwards [hrep.2.2,hshare] with t hw' hU'
    filter_upwards [hw'.1,hU'.1] with x hx hxU
    exact hx.trans hxU.symm
  have hle := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
    (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) w
    (fun y => U (y.1,y.2.val)) hrep.1 hvm
    (hsec.mono fun _ hs => hs.mono fun _ hx => hx.le)
  have hge := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
    (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => U (y.1,y.2.val))
    w hvm hrep.1 (hsec.mono fun _ hs => hs.mono fun _ hx => hx.ge)
  have hwU : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, w y = U (y.1,y.2.val) := by
    filter_upwards [hle,hge] with y hy hy'
    exact le_antisymm hy hy'
  have hEq (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, (N : ℝ) * max (ψ y - max (U y) 0) 0 * φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [hjoint φ]
    calc
      _ = ∫ y, (N : ℝ) * max
          (ψ (y.1,y.2.val) - max (U (y.1,y.2.val)) 0) 0 *
          φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_congr_ae
        filter_upwards [hwU] with y hy
        simp only [f,PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,hy]
      _ = _ := by
        simpa using PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
          (fun y => (N : ℝ) * max (ψ y - max (U y) 0) 0 * φ.val y)
  refine ⟨z,d,U,G,hw,hE,hprofile,hEq⟩

/-- For the same two actual penalty raw paths carrying the source reactions,
their difference has an original-profile zero trace. -/
private theorem removal_penalty_pair_raw_difference_zero_trace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (hbt : b < T) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) v) :
    ∃ (zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (U V : PParabolic.Space n × ℝ → ℝ) (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u zu du ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) v zv dv ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => GV (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y, (N : ℝ) * max (ψ y - max (U y) 0) 0 * η.val y
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y, (N : ℝ) * max (φ y - max (V y) 0) 0 * η.val y
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => U (x,t)-V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => (GU (x,t)-GV (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad) := by
  obtain ⟨zu,du,U,GU,hwu,hEU,hshareU,heqU⟩ :=
    removal_penalty_path_full_raw_data hn p ho hb hp hbt N a ha ψ hψ hψa u hu
  obtain ⟨zv,dv,V,GV,hwv,hEV,hshareV,heqV⟩ :=
    removal_penalty_path_full_raw_data hn p ho hb hp hbt N a ha φ hφ hφa v hv
  have hfullU : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)) du :=
    hwu.toFullEnergyWitness hp
  have hfullV : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)) dv :=
    hwv.toFullEnergyWitness hp
  have hlat : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u := by
    refine ⟨fun t => zv t - zu t, hwv.1.sub hwu.1, ?_⟩
    filter_upwards [hwv.2.2.1,hwu.2.2.1] with t ht hs
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht, hs]
  have htrace := PParabolic.Regularity.Internal.Necessity.raw_difference_zero_trace hn p ho hb hp hfullU hfullV hlat
    U V GU GV hshareU hshareV
  exact ⟨zu,zv,du,dv,U,V,GU,GV,hwu,hwv,hEU,hEV,hshareU,hshareV,heqU,heqV,htrace⟩

/-- Compactly supported penalty obstacles give one common initial interval on
which both actual zero-data paths vanish. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_penalty_pair_initial_zero_strip
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (hbt : b < T) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Ioo b T)
    (hsφ : tsupport φ ⊆ D ×ˢ Ioo b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) v) :
    ∃ δ : ℝ, 0 < δ ∧ b + 2 * δ < T ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b + 2 * δ → u t = 0 ∧ v t = 0 := by
  obtain ⟨δu,hδu,hδuT,_hzeroU,hzeroU⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip hn p D ho hb hp b T hbt N a ha ψ hψ hcψ hsψ
      hψa u hu
  obtain ⟨δv,hδv,hδvT,_hzeroV,hzeroV⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip hn p D ho hb hp b T hbt N a ha φ hφ hcφ hsφ
      hφa v hv
  let δ := min δu δv
  have hδ : 0 < δ := lt_min hδu hδv
  have hδT : b + 2 * δ < T := by
    exact lt_of_le_of_lt (by dsimp [δ]; nlinarith [min_le_left δu δv]) hδuT
  refine ⟨δ,hδ,hδT,?_⟩
  intro t ht
  have htu : t.val ≤ b + 2 * δu := by
    have hle : δ ≤ δu := min_le_left δu δv
    dsimp only [δ] at ht ⊢
    nlinarith
  have htv : t.val ≤ b + 2 * δv := by
    have hle : δ ≤ δv := min_le_right δu δv
    dsimp only [δ] at ht ⊢
    nlinarith
  exact ⟨hzeroU t htu,hzeroV t htv⟩

/-- A raw difference that vanishes on a genuine initial time collar has the
exact zero averaged L2 trace used by the signed source-mass estimate. -/
private theorem removal_initial_l2_limit_of_raw_zero_collar
    {n : ℕ} (D : Set (PParabolic.Space n)) (ho : IsOpen D) {b T : ℝ}
    (U V : PParabolic.Space n × ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      y.2 < b + ε → U y - V y = 0) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((U y-V y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
  let S : ℝ → Set (PParabolic.Space n × ℝ) := fun δ => D ×ˢ Ioo b (b+δ)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [hsmall] with δ hδε
  have hzeroInt : (∫⁻ y in S δ, ENNReal.ofReal ((U y-V y)^2)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    have hS : MeasurableSet (S δ) := ho.measurableSet.prod measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hS] with y hy hyS
    have htime : y.2 < b + δ := hyS.2.2
    have hbound : b + δ < b + ε := by linarith
    rw [hy (lt_trans htime hbound)]
    simp
  change 0 = ENNReal.ofReal (1/δ) *
    (∫⁻ y in S δ, ENNReal.ofReal ((U y-V y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  rw [hzeroInt]
  simp

/-- Actual raw representatives tied to two H paths inherit the exact initial
L2 trace from a common initial path collar. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_initial_l2_limit_from_path_zero_strip
    {n : ℕ} {p : PParabolic.Exponent} (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {b T : ℝ}
    (U V : PParabolic.Space n × ℝ → ℝ) (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU) (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hstrip : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b + 2*δ → u t = 0 ∧ v t = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (1/ε) *
      (∫⁻ y in D ×ˢ Ioo b (b+ε), ENNReal.ofReal ((U y-V y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
  let q : Set (PParabolic.FunctionSpaces.Evolution.Time b T) := {t | t.val < b+δ}
  let S : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) := Set.univ ×ˢ q
  have hq : MeasurableSet q := measurableSet_Iio.preimage measurable_subtype_coe
  have hS : MeasurableSet S := MeasurableSet.univ.prod hq
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hProdRestrict : (PParabolic.FunctionSpaces.spatialMeasure D).prod ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict q) =
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict S := by
    rw [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, ← Measure.prod_restrict]
    simp [q]
  have hμle : (PParabolic.FunctionSpaces.spatialMeasure D).prod ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict q) ≤
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    rw [hProdRestrict]
    exact Measure.restrict_le_self
  have hUmeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact hEU.value_memLp.aestronglyMeasurable
  have hVmeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact hEV.value_memLp.aestronglyMeasurable
  have hUmeasQ := hUmeas.mono_measure hμle
  have hVmeasQ := hVmeas.mono_measure hμle
  have hUsec : ∀ᵐ t ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict q,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae hU, ae_restrict_mem hq] with t ht htq
    have htq' : t.val < b+δ := htq
    have hclosed : (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val ≤ b+2*δ := by
      simp only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val]
      linarith
    have hu0 : PParabolic.FunctionSpaces.Evolution.HPath.interior u t = 0 := by
      change u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0
      exact (hstrip (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) hclosed).1
    have hu0ae : (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      filter_upwards [Lp.ext_iff.mp hu0, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
      exact hx.trans hz
    filter_upwards [ht,hu0ae] with x hx hz
    exact hx.trans hz
  have hVsec : ∀ᵐ t ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict q,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae hV, ae_restrict_mem hq] with t ht htq
    have htq' : t.val < b+δ := htq
    have hclosed : (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val ≤ b+2*δ := by
      simp only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val]
      linarith
    have hv0 : PParabolic.FunctionSpaces.Evolution.HPath.interior v t = 0 := by
      change v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0
      exact (hstrip (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) hclosed).2
    have hv0ae : (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      filter_upwards [Lp.ext_iff.mp hv0, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
      exact hx.trans hz
    filter_upwards [ht,hv0ae] with x hx hz
    exact hx.trans hz
  have hUzero := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hUmeasQ aestronglyMeasurable_const hUsec
  have hVzero := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hVmeasQ aestronglyMeasurable_const hVsec
  have hUzeroRestr : ∀ᵐ y ∂(PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict S,
      U (y.1,y.2.val) = 0 := by
    rw [← hProdRestrict]
    exact hUzero
  have hVzeroRestr : ∀ᵐ y ∂(PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict S,
      V (y.1,y.2.val) = 0 := by
    rw [← hProdRestrict]
    exact hVzero
  have hUimp : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      y.2.val < b+δ → U (y.1,y.2.val) = 0 := by
    have hqmem (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : y.2.val < b+δ ↔ y ∈ S := by
      change (y.2.val < b+δ) ↔ (y.1 ∈ Set.univ ∧ y.2 ∈ q)
      simp [q]
    have h := (ae_restrict_iff' hS).mp hUzeroRestr
    filter_upwards [h] with y hy
    intro hyq
    exact hy ((hqmem y).mp hyq)
  have hVimp : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      y.2.val < b+δ → V (y.1,y.2.val) = 0 := by
    have hqmem (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : y.2.val < b+δ ↔ y ∈ S := by
      change (y.2.val < b+δ) ↔ (y.1 ∈ Set.univ ∧ y.2 ∈ q)
      simp [q]
    have h := (ae_restrict_iff' hS).mp hVzeroRestr
    filter_upwards [h] with y hy
    intro hyq
    exact hy ((hqmem y).mp hyq)
  have hUraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      y.2 < b+δ → U y = 0 :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (P := fun y : PParabolic.Space n × ℝ => y.2 < b+δ → U y = 0)).mp hUimp
  have hVraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      y.2 < b+δ → V y = 0 :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (P := fun y : PParabolic.Space n × ℝ => y.2 < b+δ → V y = 0)).mp hVimp
  have hzero : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      y.2 < b+δ → U y-V y=0 := by
    filter_upwards [hUraw,hVraw] with y hu hv hy
    rw [hu hy,hv hy]
    simp
  exact Wiener.Necessity.removal_initial_l2_limit_of_raw_zero_collar D ho U V δ hδ hzero

/-- An evolution witness identifies a Dirichlet profile with the same actual
H path; together with the raw profile section, this gives the raw path section. -/
private theorem removal_raw_section_eq_hpath_of_evolution_witness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ}
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.fst : PParabolic.Space n → ℝ)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) := by
  filter_upwards [hU,hw.2.2.1] with t hUt htrace
  have hscalar : (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (z t).scalarLp := by
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] using hUt
  have hpath : ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) := by
    exact ((PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)).symm.trans
      (Lp.ext_iff.mp htrace))
  exact hscalar.trans hpath

/-- The exact averaged initial L2 trace follows from the original source
profiles, their evolution witnesses, and the common actual path collar. -/
private theorem removal_initial_l2_limit_from_original_raw_profiles
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ}
    (gU gV : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (dU dV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hwU : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp gU u zU dU)
    (hwV : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp gV v zV dV)
    (U V : PParabolic.Space n × ℝ → ℝ) (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU) (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zU t)).val.fst : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zV t)).val.fst : PParabolic.Space n → ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hstrip : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b + 2*δ → u t = 0 ∧ v t = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (1/ε) *
      (∫⁻ y in D ×ˢ Ioo b (b+ε), ENNReal.ofReal ((U y-V y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
  have hUpath := removal_raw_section_eq_hpath_of_evolution_witness
    hn p ho hb hp gU u zU dU hwU U hU
  have hVpath := removal_raw_section_eq_hpath_of_evolution_witness
    hn p ho hb hp gV v zV dV hwV V hV
  exact PParabolic.Boundary.Internal.Necessity.removal_initial_l2_limit_from_path_zero_strip D ho hb U V GU GV
    hEU hEV u v hUpath hVpath δ hδ hstrip

/-- The same initial-L2 limit for the union and retained obstacles, with the
source raw paths, energy classes, and reactions all returned from the actual
penalty solutions. -/
private theorem removal_penalty_original_pair_initial_l2_limit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (χ ψ φ : PParabolic.Space n × ℝ → ℝ)
    (hχ : χ = fun y => max (ψ y) (φ y))
    (hχcont : Continuous χ) (hψcont : Continuous ψ)
    (hχc : HasCompactSupport χ) (hψc : HasCompactSupport ψ)
    (hsχ : tsupport χ ⊆ D ×ˢ Ioo b T)
    (hsψ : tsupport ψ ⊆ D ×ˢ Ioo b T)
    (hχa : ∀ y, 0 ≤ χ y ∧ χ y ≤ a)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N χ) u)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v) :
    ∃ δ : ℝ, 0 < δ ∧ b+2*δ<T ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → u t = 0 ∧ v t = 0) ∧
    ∃ zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    ∃ dU dV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
    ∃ U V : PParabolic.Space n × ℝ → ℝ,
    ∃ GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N χ) u zU dU ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v zV dV ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zU t)).val.fst : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zV t)).val.fst : PParabolic.Space n → ℝ)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y, (N:ℝ)*max (χ y-max (U y) 0) 0*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y, (N:ℝ)*max (ψ y-max (V y) 0) 0*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      Tendsto (fun ε : ℝ => ENNReal.ofReal (1/ε) *
        (∫⁻ y in D ×ˢ Ioo b (b+ε), ENNReal.ofReal ((U y-V y)^2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
        (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) ∧
      χ = fun y => max (ψ y) (φ y) := by
  obtain ⟨δ,hδ,hδT,hstrip⟩ := PParabolic.Boundary.Internal.Necessity.removal_penalty_pair_initial_zero_strip
    hn p ho hb hp hbt N a ha χ ψ hχcont hψcont hχc hψc hsχ hsψ hχa hψa u v hu hv
  obtain ⟨zU,dU,U,GU,hwU,hEU,hprofileU,heqU⟩ :=
    removal_penalty_path_full_raw_data hn p ho hb hp hbt N a ha χ hχcont hχa u hu
  obtain ⟨zV,dV,V,GV,hwV,hEV,hprofileV,heqV⟩ :=
    removal_penalty_path_full_raw_data hn p ho hb hp hbt N a ha ψ hψcont hψa v hv
  have hprofileUValue := hprofileU.mono fun _ h => h.1
  have hprofileVValue := hprofileV.mono fun _ h => h.1
  have hinit := removal_initial_l2_limit_from_original_raw_profiles
    hn p ho hb hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N χ) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u v zU zV dU dV
      hwU hwV U V GU GV hEU hEV hprofileUValue hprofileVValue δ hδ hstrip
  exact ⟨δ,hδ,hδT,hstrip,zU,zV,dU,dV,U,V,GU,GV,
    hwU,hwV,hEU,hEV,hprofileUValue,hprofileVValue,heqU,heqV,hinit,hχ⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem removal_raw_path_representatives_agree {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (b T : ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U V : PParabolic.Space n × ℝ → ℝ) (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU) (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ)) :
    U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] V ∧ GU =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] GV := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hUm : AEStronglyMeasurable U (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
    rw [← hμ]
    exact hEU.value_memLp.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
    rw [← hμ]
    exact hEV.value_memLp.aestronglyMeasurable
  have hUVs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val) := by
    filter_upwards [hU,hV] with t hu hv
    exact hu.trans hv.symm
  have hUV : U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] V := by
    rw [hμ]
    exact removal_ae_sections_cylinder D b T U V hUm hVm hUVs
  have hGU := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEU) hUV EventuallyEq.rfl)
  have hgrad := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p ho ho V GU GV hGU hEV).1
  exact ⟨hUV,by simpa only [inter_self,max_self,min_self] using hgrad⟩

/-- The raw representatives already chosen for the actual two penalty paths
inherit the zero trace from their original full Sobolev profiles. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_actual_raw_pair_zero_trace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbT : b < T)
    (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) v)
    (U V : PParabolic.Space n × ℝ → ℝ) (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU) (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => U (x,t)-V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
      (fun x i => (GU (x,t)-GV (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad := by
  obtain ⟨zu,zv,du,dv,U',V',GU',GV',hwu,hwv,hEU',hEV',hU',hV',_,_,htrace⟩ :=
    Wiener.Necessity.removal_penalty_pair_raw_difference_zero_trace hn p ho hb hp hbT N a ha
      ψ φ hψ hφ hψa hφa u v hu hv
  have hUpath := Wiener.Necessity.removal_raw_section_eq_hpath_of_evolution_witness hn p ho hb hp
    (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u zu du hwu U' (hU'.mono fun _ h => h.1)
  have hVpath := Wiener.Necessity.removal_raw_section_eq_hpath_of_evolution_witness hn p ho hb hp
    (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) v zv dv hwv V' (hV'.mono fun _ h => h.1)
  obtain ⟨hUeq,hGUeq⟩ := Wiener.Necessity.removal_raw_path_representatives_agree p D ho b T u
    U U' GU GU' hEU hEU' hU hUpath
  obtain ⟨hVeq,hGVeq⟩ := Wiener.Necessity.removal_raw_path_representatives_agree p D ho b T v
    V V' GV GV' hEV hEV' hV hVpath
  have hUs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUeq
  have hVs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVeq
  have hGUs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hGUeq
  have hGVs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hGVeq
  filter_upwards [htrace,hUs,hVs,hGUs,hGVs] with t ht hut hvt hgut hgvt
  obtain ⟨w,hw,hgw⟩ := ht
  refine ⟨w,?_,?_⟩
  · filter_upwards [hut,hvt,hw] with x hu' hv' hw'
    exact (congrArg₂ (fun r s : ℝ => r-s) hu' hv').trans hw'
  · filter_upwards [hgut,hgvt,hgw] with x hu' hv' hw'
    funext i
    exact (congrArg (fun z : PParabolic.HilbertVec n => z i)
      (congrArg₂ (fun r s : PParabolic.HilbertVec n => r-s) hu' hv')).trans (congrFun hw' i)

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- On the prescribed ball, the same actual penalty paths carry the late source
order, its unforced difference inequality, and the capacity L1 bound. -/
private theorem removal_penalty_raw_capacity_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => V (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => U (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |V (x,t)|^2)+(∫ x in D, |U (x,t)|^2) ≤ C) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => V (x,t)-U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => (GV (x,t)-GU (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
  have hχsupp : tsupport χ ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
    intro y hy
    change χ y ≠ 0 at hy
    by_contra hnot
    have hp : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
    have hq : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
    exact hy (by simp [χ,hp,hq])
  have hcχ : HasCompactSupport χ :=
    (hcψ.union hcφ).of_isClosed_subset isClosed_closure hχsupp
  have hsχ : tsupport χ ⊆ PParabolic.spaceTimeCylinder D b T := hχsupp.trans (union_subset hsψ hsφ)
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,
      _heqU,_heqZ,_heqV,horder,hpositive,hf,hf0,hg,hgf,heq,hunforced⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 R b T a tstar hR hbT ha.le
      ψ φ hψ hφ hψa hφa hend (j+1)
  have hUsec := hshare.mono fun _ h => h.1
  have hZsec := hshare.mono fun _ h => h.2.1
  have hVsec := hshare.mono fun _ h => h.2.2
  obtain ⟨C,_hC,hL2⟩ := PParabolic.Boundary.Internal.Necessity.removal_hpath_uniform_L2_slices hbT v u V U hVsec hUsec
  have htrace := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_pair_zero_trace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT (j+1) a ha.le χ ψ hχ hψ hχa hψa
    v u hv hu V U GV GU hEV hEU hVsec hUsec
  obtain ⟨δ,hδ,_hδT,hstrip⟩ := PParabolic.Boundary.Internal.Necessity.removal_penalty_pair_initial_zero_strip hn p
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT (j+1) a ha.le
    χ ψ hχ hψ hcχ hcψ hsχ hsψ hχa hψa v u hv hu
  have hinitial := PParabolic.Boundary.Internal.Necessity.removal_initial_l2_limit_from_path_zero_strip D (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) V U GV GU hEV hEU v u hVsec hUsec δ hδ hstrip
  have hcap := PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound hn p hp2 R b T a hR hbT ha
    φ hφ hcφ hsφ hφa j hpE z hz Z GZ hEZ hZsec
  have hmass := PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_slice_mass hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hbT V U GV GU hEV hEU
    ⟨C,hL2⟩ htrace hpositive
    (fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) hf hf0
    (fun y => ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-max (V y) 0) 0 -
      ((j+1:ℕ):ℝ)*max (ψ y-max (U y) 0) 0) hg hgf heq hinitial
  have hlate : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      tstar < t.val →
        ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
        ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0 := by
    filter_upwards [horder] with t ht
    filter_upwards [ht] with x hx
    exact hx.2.2.2
  have hmasscap := hmass.mono fun _ ht => ht.trans hcap
  exact ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,hlate,hpositive,
    hunforced,⟨C,hL2⟩,htrace,hmasscap⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- Every raw representative of the actual zero-data penalty path has the
source obstacle's pointwise bounds almost everywhere. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_actual_raw_penalty_bounds {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a) (N : ℕ)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hz : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) z)
    (Z : PParabolic.Space n × ℝ → ℝ) (GZ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEZ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T Z GZ)
    (hZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (z.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T, 0 ≤ Z y ∧ Z y ≤ a := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    have hn' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hcrit : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
      nlinarith
    exact hcrit.trans hp2
  obtain ⟨_hp,paths,_pathsU,_hsols,huniq,_hcompat,_hglue,hbounds,_hrest⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation
      n hn p hpc R hR b T hbT a ha φ hφ hcφ hsφ hφa
  have hpath : z = paths N T hbT := huniq N T hbT z hz
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ Z (x,t.val) ∧ Z (x,t.val) ≤ a := by
    filter_upwards [hZ] with t ht
    have hbt := hbounds N T hbT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [ht,hbt] with x hx hbnd
    rw [hx,hpath]
    exact hbnd
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Q,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hZm : AEStronglyMeasurable Z (volume.restrict Q) := by
    rw [← hμ]
    exact hEZ.value_memLp.aestronglyMeasurable
  have hzero := Wiener.Necessity.removal_cylinder_order_of_sections D b T (fun _ => 0) Z
    aestronglyMeasurable_const hZm (hsections.mono fun _ ht => ht.mono fun _ hx => hx.1)
  have htop := Wiener.Necessity.removal_cylinder_order_of_sections D b T Z (fun _ => a)
    hZm aestronglyMeasurable_const (hsections.mono fun _ ht => ht.mono fun _ hx => hx.2)
  rw [← hμ] at hzero htop
  filter_upwards [hzero,htop] with y hy hz'
  exact ⟨hy,hz'⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem removal_late_unforced_restrict {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b tstar T : ℝ) (hbt : b ≤ tstar)
    (U V : PParabolic.Space n × ℝ → ℝ) (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ η.val y) →
      (∀ y ∈ tsupport η.val, tstar < y.2) →
      (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) :
    ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D tstar T), (∀ y, 0 ≤ η.val y) →
      (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D tstar T) ≤ 0 := by
  intro η hη
  have hsub : PParabolic.spaceTimeCylinder D tstar T ⊆ PParabolic.spaceTimeCylinder D b T := by
    intro y hy
    exact ⟨hy.1,hbt.trans_lt hy.2.1,hy.2.2⟩
  let η₀ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨η.val,η.property.1,η.property.2.1,η.property.2.2.trans hsub⟩
  have htime : ∀ y ∈ tsupport η₀.val, tstar < y.2 := by
    intro y hy
    exact (η.property.2.2 hy).2.1
  let H : PParabolic.Space n × ℝ → ℝ := fun y => -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
    inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
  have hH (y : PParabolic.Space n × ℝ) : H y =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU η.val y := by
    simp only [H,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
    ring
  have hoff (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) : H y = 0 := by
    rw [hH,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V GV η.val hy,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U GU η.val hy]
    simp
  have hμ₁ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D tstar T = volume.restrict (PParabolic.spaceTimeCylinder D tstar T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hμ₀ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have heq : (∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D tstar T) =
      ∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [hμ₁,hμ₀]
    calc
      _ = ∫ y, H y ∂volume := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => hoff y (fun hy' => hy (η.property.2.2 hy')))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => hoff y (fun hy' => hy (hsub (η.property.2.2 hy'))))).symm
  have hbase : (∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := h η₀ hη htime
  exact heq.le.trans hbase

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- On a prescribed ball, after an interior last-source time, the actual
penalty difference obeys the source order, capacity mass bound, and smoothing
estimate with a constant depending only on dimension and exponent. -/
private theorem removal_penalty_ball_capacity_smoothing {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_hbt : b ≤ tstar) (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo tstar T), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*(cap.toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  classical
  obtain ⟨C,hC,hSmooth⟩ := PParabolic.difference_smoothing_degenerate hn p hp2
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha hbt htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  let d : PParabolic.CapacityDatum n := ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
  let cap : ℝ≥0∞ := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
  have hχsupp : tsupport χ ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
    intro y hy
    change χ y ≠ 0 at hy
    by_contra hnot
    have hp : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
    have hq : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
    exact hy (by simp [χ,hp,hq])
  have hcχ : HasCompactSupport χ :=
    (hcψ.union hcφ).of_isClosed_subset isClosed_closure hχsupp
  have hsχ : tsupport χ ⊆ PParabolic.spaceTimeCylinder D b T := hχsupp.trans (union_subset hsψ hsφ)
  obtain ⟨hpE,u,z,v,U,Z,V,GU,_GZ,GV,hu,hz,hv,hEU,_hEZ,hEV,hshare,hlate,hpositive,
      hunforced,⟨B,hL2⟩,htrace,hmass⟩ :=
    removal_penalty_raw_capacity_mass hn p hp2 R b T a tstar hR hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  have hUsec := hshare.mono fun _ h => h.1
  have hVsec := hshare.mono fun _ h => h.2.2
  have hUb := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_penalty_bounds hn p hp2 R b T a hR hbT ha.le
    ψ hψ hcψ hsψ hψa (j+1) hpE u hu U GU hEU hUsec
  have hVb := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_penalty_bounds hn p hp2 R b T a hR hbT ha.le
    χ hχ hcχ hsχ hχa (j+1) hpE v hv V GV hEV hVsec
  have hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y ∧ V y-U y ≤ a := by
    filter_upwards [hpositive,hUb,hVb] with y hy hu' hv'
    exact ⟨hy,by linarith [hu'.1,hv'.2]⟩
  have hI : Ioo tstar T ⊆ Ioo b T := by
    intro t ht
    exact ⟨hbt.trans_lt ht.1,ht.2⟩
  have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D tstar T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl) hI
  have hEU' := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEU) (Subset.rfl) hI)
  have hEV' := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEV) (Subset.rfl) hI)
  have hL2' : ∃ B' : ℝ, ∀ᵐ t ∂volume.restrict (Ioo tstar T),
      MemLp (fun x => U (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => V (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |U (x,t)|^2)+(∫ x in D, |V (x,t)|^2) ≤ B' := by
    refine ⟨B,?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hI le_rfl) hL2] with t ht
    exact ⟨ht.2.1,ht.1,by linarith [ht.2.2]⟩
  have htrace' := ae_mono (Measure.restrict_mono hI le_rfl) htrace
  have hres := removal_late_unforced_restrict p D b tstar T hbt U V GU GV hunforced
  have hfinite : cap < ⊤ := by
    exact (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization
      hn p (Or.inr hp2) d).2.2.2.2.1
  have hcapReal : ENNReal.ofReal cap.toReal = cap := ENNReal.ofReal_toReal (ne_of_lt hfinite)
  have hmass' : ∀ᵐ t ∂volume.restrict (Ioo tstar T),
      (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ ENNReal.ofReal cap.toReal := by
    filter_upwards [ae_mono (Measure.restrict_mono hI le_rfl) hmass] with t ht
    exact ht.trans_eq hcapReal.symm
  have hsmooth := hSmooth D (PParabolic.Analysis.isOpen_euclideanBall R) tstar T htT U V GU GV
    hEU' hEV' hL2' ⟨a,ae_mono hμle hbounded⟩ htrace' hres cap.toReal
    ENNReal.toReal_nonneg hmass'
  exact ⟨hpE,u,z,v,U,Z,V,GU,GV,hu,hz,hv,hEU,hEV,hshare,hlate,hpositive,hunforced,
    hmass,hsmooth.1⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- The finite-ball removal paragraph on all original continuous obstacle data,
including the case where the added obstacle ends before the reference starts. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_penalty_ball_capacity_smoothing_all {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*(cap.toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  classical
  obtain ⟨C,hC,hBall⟩ := Wiener.Necessity.removal_penalty_ball_capacity_smoothing hn p hp2
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let d : PParabolic.CapacityDatum n := ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
  let cap : ℝ≥0∞ := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d
  have hsT : max b tstar < T := max_lt hbT htT
  have hend' : ∀ y : PParabolic.Space n × ℝ, max b tstar < y.2 → φ y = 0 := by
    intro y hy
    exact hend y ((le_max_right b tstar).trans_lt hy)
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GV,hu,hz,hv,hEU,hEV,hshare,hlate,hpositive,hunforced,hmass,hsmooth⟩ :=
    hBall R b T a (max b tstar) hR hbT ha (le_max_left b tstar) hsT
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend' j
  have hlate' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      tstar < t.val →
        ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
        ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0 := by
    filter_upwards [hlate] with t ht
    filter_upwards [ht] with x hx
    intro htstar
    exact hx (max_lt t.property.1 htstar)
  have hunforced' : ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ η.val y) →
      (∀ y ∈ tsupport η.val, tstar < y.2) →
      (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
    intro η hη htime
    apply hunforced η hη
    intro y hy
    exact max_lt (η.property.2.2 hy).2.1 (htime y hy)
  have hsmooth' : ∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T),
      ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*(cap.toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    by_cases hbt : b ≤ tstar
    · simpa only [max_eq_right hbt] using hsmooth
    · have hstar : tstar < b := lt_of_not_ge hbt
      have hφzero (y : PParabolic.Space n × ℝ) : φ y = 0 := by
        by_cases hy : y ∈ tsupport φ
        · exact hend y (hstar.trans (hsφ hy).2.1)
        · exact image_eq_zero_of_notMem_tsupport hy
      have hχeq : (fun y => max (ψ y) (φ y)) = ψ := by
        funext y
        rw [hφzero y,max_eq_left (hψa y).1]
      have hv' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) v := by
        simpa only [hχeq] using hv
      have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
        have hn' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
        have hcrit : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
          apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
          nlinarith
        exact hcrit.trans hp2
      obtain ⟨_hp,paths,_pathsU,_hsols,huniq,_rest⟩ :=
        PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation
          n hn p hpc R hR b T hbT a ha.le ψ hψ hcψ hsψ hψa
      have huv : u = v := (huniq (j+1) T hbT u hu).trans
        ((huniq (j+1) T hbT v hv').symm)
      have heqtime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          V (x,t.val) = U (x,t.val) := by
        filter_upwards [hshare] with t ht
        filter_upwards [ht.1,ht.2.2] with x hxU hxV
        rw [huv] at hxU
        exact hxV.trans hxU.symm
      have heqreal : ∀ᵐ t ∂volume.restrict (Ioo b T),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, V (x,t) = U (x,t) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp heqtime
      rw [max_eq_left hstar.le]
      filter_upwards [heqreal,ae_restrict_mem measurableSet_Ioo] with t ht htime
      filter_upwards [ht] with x hx
      rw [hx,sub_self]
      have htpos : 0 < t-tstar := by linarith [htime.1]
      have hcap0 : 0 ≤ cap.toReal := ENNReal.toReal_nonneg
      positivity
  exact ⟨hpE,u,z,v,U,Z,V,GU,GV,hu,hz,hv,hEU,hEV,hshare,hlate',hpositive,hunforced',hmass,hsmooth'⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

theorem removal_euclideanBall_subset {n : ℕ} {L L' : ℝ} (h : L ≤ L') :
    PParabolic.euclideanBall (n := n) L ⊆ PParabolic.euclideanBall L' := by
  intro x hx
  change PParabolic.spatialLength x < L at hx
  change PParabolic.spatialLength x < L'
  exact hx.trans_le h

/-- On a smaller ball, the energy representatives of a path and its zero extension
from a larger ball agree almost everywhere, as do their raw gradients. -/
private theorem removal_zero_extension_raw_gradient_agree {n : ℕ} (p : PParabolic.Exponent)
    (L L' b T : ℝ) (hLL' : L ≤ L') (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (U U' : PParabolic.Space n × ℝ → ℝ) (G G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T U G)
    (hEU' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' G')
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ))
    (hU' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
        ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
          (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)) :
    U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
      G' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] G := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  let D' : Set (PParabolic.Space n) := PParabolic.euclideanBall L'
  have hsub : D ⊆ D' := removal_euclideanBall_subset hLL'
  have hsp : PParabolic.FunctionSpaces.spatialMeasure D ≤ PParabolic.FunctionSpaces.spatialMeasure D' := Measure.restrict_mono hsub le_rfl
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) := by
    filter_upwards [hU,hU'] with t hu hu'
    have hout := hu'.filter_mono (ae_mono hsp)
    have hext : ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D'] D.indicator (u.interior t : PParabolic.Space n → ℝ) := by
      exact PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL') (u.interior t)
    have hext' := hext.filter_mono (ae_mono hsp)
    filter_upwards [hout,hext',hu,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet]
      with x hxout hxext hxin hxD
    have hval : D.indicator (u.interior t : PParabolic.Space n → ℝ) x = (u.interior t : PParabolic.Space n → ℝ) x := by
      simp [hxD]
    exact hxout.trans (hxext.trans (hval.trans hxin.symm))
  have hEU'inner := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEU') hsub Subset.rfl)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hU'm : AEStronglyMeasurable U' (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
    rw [← hμ]
    exact hEU'inner.value_memLp.aestronglyMeasurable
  have hUm : AEStronglyMeasurable U (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
    rw [← hμ]
    exact hEU.value_memLp.aestronglyMeasurable
  have hUeq : U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] U := by
    rw [hμ]
    exact removal_ae_sections_cylinder D b T U' U hU'm hUm hsec
  have hEeq := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEU'inner) hUeq EventuallyEq.rfl)
  have hG := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p
    (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isOpen_euclideanBall L) U G' G hEeq hEU).1
  exact ⟨hUeq,by simpa only [inter_self,max_self,min_self] using hG⟩

private theorem removal_zero_extension_raw_outside {n : ℕ} (p : PParabolic.Exponent)
    (L L' b T : ℝ) (hLL' : L ≤ L') (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (U' : PParabolic.Space n × ℝ → ℝ) (G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' G')
    (hU' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
        ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
          (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
      y.1 ∉ PParabolic.euclideanBall L → U' y = 0 ∧ G' y = 0 := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  let D' : Set (PParabolic.Space n) := PParabolic.euclideanBall L'
  let O : Set (PParabolic.Space n × ℝ) := {y | y.1 ∉ D}
  let W : PParabolic.Space n × ℝ → ℝ := O.indicator U'
  have hO : MeasurableSet O := (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet.compl.preimage measurable_fst
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' b T = volume.restrict (PParabolic.spaceTimeCylinder D' b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hWm : AEStronglyMeasurable W (volume.restrict (PParabolic.spaceTimeCylinder D' b T)) := by
    rw [← hμ]
    exact hEU'.value_memLp.aestronglyMeasurable.indicator hO
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D'] (fun _ => 0) := by
    filter_upwards [hU'] with t ht
    have hext : ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D'] D.indicator (u.interior t : PParabolic.Space n → ℝ) := by
      exact PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL') (u.interior t)
    filter_upwards [ht,hext] with x hx he
    by_cases hxD : x ∈ D
    · simp [W,O,hxD]
    · have hu0 : U' (x,t.val) = 0 := by
        rw [hx,he]
        simp [hxD]
      simp [W,O,hxD,hu0]
  have hWzero := removal_ae_sections_cylinder D' b T W (fun _ => 0)
    hWm aestronglyMeasurable_const hsec
  rw [← hμ] at hWzero
  have hGzero := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hEU') (PParabolic.Analysis.isOpen_euclideanBall L')
    (PParabolic.Analysis.isBounded_euclideanBall L') 0)
  filter_upwards [hWzero,hGzero] with y hw hg
  intro hy
  have hu0 : U' y = 0 := by
    have hh : y.1 ∉ D → U' y = 0 := by simpa [W,O] using hw
    exact hh hy
  exact ⟨hu0,hg hu0⟩

private theorem removal_whole_capacity_stabilized_ball_with {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (capWS : ℝ → Set (PParabolic.Space n × ℝ) → ℝ≥0∞)
    (hWS1 : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
      ∃ L₀ : ℝ,
        ∀ (K : Set (PParabolic.Space n × ℝ)) (t₁ : ℝ) (hK : IsCompact K)
          (_hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
          (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
          (hL : 0 < L) (hbc : b < c) (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
          capWS a K = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
            ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩)
    (C : ℝ) (_hC : 0 < C) (_hBall : ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*(cap.toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) :
    ∀ (R b T t₁ t₂ a tstar : ℝ) (_hR : 0 < R) (hbt₁ : b < t₁)
      (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T) (_ha : 0 < a) (_htstarT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (_hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (_hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    ∃ L : ℝ, R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L ∧
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T, 0 ≤ V y-U y) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂volume,
        0 ≤ (PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x ∧
        (tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-
            max ((PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-
            max ((PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x) 0) 0)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x, ENNReal.ofReal ((PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x)) ≤ capWS a (tsupport φ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume,
        (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x ≤
          C*(capWS a (tsupport φ)).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL'))) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        ∃ (L' : ℝ) (hLL' : L ≤ L'),
        tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T ∧
        ∃ (U' V' : PParabolic.Space n × ℝ → ℝ) (GU' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' GU' ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T V' GV' ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) ∧
            (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)) ∧
          U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
          V' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] V ∧
          GU' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GU ∧
          GV' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GV ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
            U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
            V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
            GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
            GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
            -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
          -((PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 -
            (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
            PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) := by
  classical
  have hC := _hC
  have hBall := _hBall
  intro R b T t₁ t₂ a tstar hR hbt₁ ht₁t₂ ht₂T ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  obtain ⟨L₀,hWS⟩ := hWS1 R b t₂ a hR ha
  let P : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T
  let L : ℝ := max (max (L₀+1) (R+1)) (P+3)
  have hL₀L : L₀ ≤ L := by
    dsimp [L]
    linarith [le_max_left (L₀+1) (R+1),le_max_left (max (L₀+1) (R+1)) (P+3)]
  have hRL : R < L := by
    dsimp [L]
    linarith [le_max_right (L₀+1) (R+1),le_max_left (max (L₀+1) (R+1)) (P+3)]
  have hL : 0 < L := hR.trans hRL
  have hprop : P+2 < L := by
    dsimp [L]
    linarith [le_max_right (max (L₀+1) (R+1)) (P+3)]
  have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have hsψL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    obtain ⟨hx,ht⟩ := hsψ hy
    exact ⟨hx.trans hRL,hbt₁.trans_le ht.1,ht.2.trans_lt ht₂T⟩
  have hsφL : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    obtain ⟨hx,ht⟩ := hsφ hy
    exact ⟨hx.trans hRL,hbt₁.trans_le ht.1,ht.2.trans_lt ht₂T⟩
  have hcap := hWS (tsupport φ) t₁ hcφ hsφ L T hL₀L ht₂T hL hbT hsφL
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GV,hu,hz,hv,hEU,hEV,hshare,hlate,hpositive,hunforced,hmass,hsmooth⟩ :=
    hBall L b T a tstar hL hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψL hsφL hψa hφa hend j
  rw [← hcap] at hmass hsmooth
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  have hD : MeasurableSet D := (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet
  have hextmass (t : ℝ) :
      (∫⁻ x, ENNReal.ofReal (D.indicator (fun x => V (x,t)) x -
        D.indicator (fun x => U (x,t)) x)) =
      ∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t)) := by
    rw [← lintegral_indicator hD]
    apply lintegral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ D <;> simp [hx]
  have hglobalMass : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x, ENNReal.ofReal (D.indicator (fun x => V (x,t)) x -
        D.indicator (fun x => U (x,t)) x)) ≤ capWS a (tsupport φ) := by
    filter_upwards [hmass] with t ht
    exact (hextmass t).le.trans ht
  have hglobalSmooth : ∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume,
      D.indicator (fun x => V (x,t)) x - D.indicator (fun x => U (x,t)) x ≤
        C*(capWS a (tsupport φ)).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    filter_upwards [hsmooth,ae_restrict_mem measurableSet_Ioo] with t ht htI
    have ht' := (ae_restrict_iff' hD).mp ht
    filter_upwards [ht'] with x hx
    by_cases hxD : x ∈ D
    · simpa [hxD] using hx hxD
    · have htpos : 0 < t-tstar := by linarith [lt_of_le_of_lt (le_max_right b tstar) htI.1]
      have hcap0 : 0 ≤ (capWS a (tsupport φ)).toReal := ENNReal.toReal_nonneg
      have hrhs : 0 ≤ C*(capWS a (tsupport φ)).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by positivity
      simpa [hxD] using hrhs
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
  have hχsupp : tsupport χ ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
    intro y hy
    change χ y ≠ 0 at hy
    by_contra hnot
    have hp : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
    have hq : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
    exact hy (by simp [χ,hp,hq])
  have hsχ : tsupport χ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ :=
    hχsupp.trans (union_subset hsψ hsφ)
  have hglobalOrder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂volume,
      0 ≤ D.indicator (fun x => V (x,t.val)) x - D.indicator (fun x => U (x,t.val)) x ∧
      (tstar < t.val →
        ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-
          max (D.indicator (fun x => V (x,t.val)) x) 0) 0 ≤
        ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-
          max (D.indicator (fun x => U (x,t.val)) x) 0) 0) := by
    have hpos := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hpositive)
    filter_upwards [hpos,hlate] with t ht hlt
    have ht' := (ae_restrict_iff' hD).mp ht
    have hlt' := (ae_restrict_iff' hD).mp hlt
    filter_upwards [ht',hlt'] with x hx hlateX
    by_cases hxD : x ∈ D
    · simpa [hxD] using And.intro (hx hxD) (hlateX hxD)
    · have hp0 : ψ (x,t.val) = 0 := image_eq_zero_of_notMem_tsupport (by
        intro hm
        exact hxD ((hsψ hm).1.trans hRL))
      have hq0 : φ (x,t.val) = 0 := image_eq_zero_of_notMem_tsupport (by
        intro hm
        exact hxD ((hsφ hm).1.trans hRL))
      simp [hxD,hp0,hq0]
  have hstable (L' : ℝ) (hLL' : L ≤ L') :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
        (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
        (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) χ)
        (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) := by
    have hstab (obs : PParabolic.Space n × ℝ → ℝ) (hobs : Continuous obs)
        (hobsa : ∀ y, 0 ≤ obs y ∧ obs y ≤ a)
        (hsobs : tsupport obs ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
        (q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
        (hq : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) obs) q) :
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) obs)
          (q.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) := by
      have hw := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp2⟩ R L L' a b t₁ t₂ T
        hR hbt₁ ht₁t₂ ht₂T hprop hLL' obs hobs hobsa hsobs
      obtain ⟨q',hq',hq'ext,_⟩ := hw.2.1 (((j+1:ℕ):ℝ)) (Nat.cast_nonneg _)
      have hq'' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) obs) q' := by
        exact hq'
      have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L) (b := b) (T := T)
        (j+1) a ha.le obs hobs hobsa
      have heq : q' = q := hq''.eq hpE hbT hg hq
      have hext : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) obs)
          (q'.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) := by
        exact hq'ext
      simpa only [heq] using hext
    exact ⟨hstab ψ hψ hψa hsψ u hu,hstab φ hφ hφa hsφ z hz,
      hstab χ hχ hχa hsχ v hv⟩
  have hglobalTest (η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T))
      (hη : ∀ y, 0 ≤ η.val y) (htime : ∀ y ∈ tsupport η.val, tstar < y.2) :
      ∃ (L' : ℝ) (hLL' : L ≤ L'),
        tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T ∧
        ∃ (U' V' : PParabolic.Space n × ℝ → ℝ) (GU' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' GU' ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T V' GV' ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) ∧
            (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)) ∧
          U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
          V' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] V ∧
          GU' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GU ∧
          GV' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GV ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
            U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
            V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
            GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
            GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
            -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
    have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
      have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
          (PParabolic.HilbertVec.ofVecL n).continuous.norm
      exact hc.comp continuous_fst
    obtain ⟨B,hB⟩ := η.property.2.1.bddAbove_image hlen.continuousOn
    let L' : ℝ := max L (B+1)
    have hLL' : L ≤ L' := le_max_left _ _
    have hL' : 0 < L' := hL.trans_le hLL'
    have hηsup : tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
      intro y hy
      have hyB : PParabolic.spatialLength y.1 ≤ B := hB ⟨y,hy,rfl⟩
      have hyT := η.property.2.2 hy
      exact ⟨lt_of_le_of_lt hyB (lt_of_lt_of_le (by linarith) (le_max_right L (B+1))),hyT.2⟩
    let η₀ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) :=
      ⟨η.val,η.property.1,η.property.2.1,hηsup⟩
    obtain ⟨hpE',u',_z',v',U',_Z',V',GU',_GZ',GV',hu',_hz',hv',hEU',_hEZ',hEV',hshare',
      _heqU,_heqZ,_heqV,_horder,_hpositive,_hf,_hf0,_hg,_hgf,_heq,hunforced'⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 L' b T a tstar hL' hbT ha.le
        ψ φ hψ hφ hψa hφa hend (j+1)
    obtain ⟨huExt,_hzExt,hvExt⟩ := hstable L' hLL'
    have hgψ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
      (j+1) a ha.le ψ hψ hψa
    have hgχ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
      (j+1) a ha.le χ hχ hχa
    have huEq : u' = u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL') := hu'.eq hpE' hbT hgψ huExt
    have hvEq : v' = v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL') := hv'.eq hpE' hbT hgχ hvExt
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) := by
      filter_upwards [hshare'] with t ht
      constructor
      · rw [← huEq]
        exact ht.1
      · rw [← hvEq]
        exact ht.2.2
    have hUsec := hshare.mono fun _ h => h.1
    have hVsec := hshare.mono fun _ h => h.2.2
    have hU'sec := hsections.mono fun _ h => h.1
    have hV'sec := hsections.mono fun _ h => h.2
    obtain ⟨hUeq,hGUeq⟩ := removal_zero_extension_raw_gradient_agree p L L' b T hLL' u
      U U' GU GU' hEU hEU' hUsec hU'sec
    obtain ⟨hVeq,hGVeq⟩ := removal_zero_extension_raw_gradient_agree p L L' b T hLL' v
      V V' GV GV' hEV hEV' hVsec hV'sec
    have hUout := removal_zero_extension_raw_outside p L L' b T hLL' u U' GU' hEU' hU'sec
    have hVout := removal_zero_extension_raw_outside p L L' b T hLL' v V' GV' hEV' hV'sec
    have hQopen : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
    have hQ'open : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hμinner : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hμouter : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hident : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
        U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
        V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
        GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
        GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1 := by
      rw [hμinner] at hUeq hVeq hGUeq hGVeq
      rw [hμouter] at hUout hVout ⊢
      have hUi := (ae_restrict_iff' hQopen.measurableSet).mp hUeq
      have hVi := (ae_restrict_iff' hQopen.measurableSet).mp hVeq
      have hGUi := (ae_restrict_iff' hQopen.measurableSet).mp hGUeq
      have hGVi := (ae_restrict_iff' hQopen.measurableSet).mp hGVeq
      filter_upwards [ae_restrict_of_ae hUi,ae_restrict_of_ae hVi,
        ae_restrict_of_ae hGUi,ae_restrict_of_ae hGVi,hUout,hVout,
        ae_restrict_mem hQ'open.measurableSet] with y hu hv hgu hgv huout hvout hy
      by_cases hyD : y.1 ∈ PParabolic.euclideanBall L
      · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := ⟨hyD,hy.2⟩
        simpa only [indicator_of_mem hyD] using
          And.intro (hu hyQ) (And.intro (hv hyQ) (And.intro (hgu hyQ) (hgv hyQ)))
      · obtain ⟨hu0,hgu0⟩ := huout hyD
        obtain ⟨hv0,hgv0⟩ := hvout hyD
        simp [hyD,hu0,hv0,hgu0,hgv0]
    let H : PParabolic.Space n × ℝ → ℝ := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    have hH (y : PParabolic.Space n × ℝ) : H y =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V' GV' η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U' GU' η.val y := by
      simp only [H,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
      ring
    have hoff (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) : H y = 0 := by
      rw [hH,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V' GV' η.val hy,
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U' GU' η.val hy]
      simp
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have heq : (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, H y) =
        ∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T := by
      rw [hμ]
      calc
        _ = ∫ y, H y ∂volume := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hoff y (fun hy' => hy (η.property.2.2 hy')))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hoff y (fun hy' => hy (hηsup hy')))).symm
    have hbase : (∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T) ≤ 0 :=
      hunforced' η₀ hη htime
    exact ⟨L',hLL',hηsup,U',V',GU',GV',hEU',hEV',hsections,hUeq,hVeq,hGUeq,hGVeq,hident,heq.le.trans hbase⟩
  have hglobalFixed : ∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
      (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
      (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
        -(D.indicator (fun x => V (x,y.2)) y.1 - D.indicator (fun x => U (x,y.2)) y.1)*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (D.indicator (fun x => GV (x,y.2)) y.1) -
          PParabolic.Equation.pFlux p (D.indicator (fun x => GU (x,y.2)) y.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
    intro η hη htime
    obtain ⟨L',_hLL',hηsup,U',V',GU',GV',_hEU',_hEV',_hsections,_hUeq,_hVeq,
      _hGUeq,_hGVeq,hident,hineq⟩ := hglobalTest η hη htime
    let U₀ : PParabolic.Space n × ℝ → ℝ := fun y => D.indicator (fun x => U (x,y.2)) y.1
    let V₀ : PParabolic.Space n × ℝ → ℝ := fun y => D.indicator (fun x => V (x,y.2)) y.1
    let GU₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => D.indicator (fun x => GU (x,y.2)) y.1
    let GV₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => D.indicator (fun x => GV (x,y.2)) y.1
    let H₀ : PParabolic.Space n × ℝ → ℝ := fun y => -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV₀ y)-PParabolic.Equation.pFlux p (GU₀ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    let H' : PParabolic.Space n × ℝ → ℝ := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    have hoff (f g : PParabolic.Space n × ℝ → ℝ) (F G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) :
        -(g y-f y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (F y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) = 0 := by
      have he : -(g y-f y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (F y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) =
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g G η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f F η.val y := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
        ring
      rw [he,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p g G η.val hy,
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p f F η.val hy]
      simp
    have hQ'open : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hμ' : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    rw [hμ'] at hident
    have hidentImp := (ae_restrict_iff' hQ'open.measurableSet).mp hident
    have hHae : H₀ =ᵐ[volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)] H' := by
      filter_upwards [ae_restrict_of_ae hidentImp] with y hy
      by_cases hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T
      · obtain ⟨hu,hv,hgu,hgv⟩ := hy hyQ
        dsimp only [H₀,H',U₀,V₀,GU₀,GV₀,D]
        rw [hu,hv,hgu,hgv]
      · have hyη : y ∉ tsupport η.val := fun hm => hyQ (hηsup hm)
        exact (hoff U₀ V₀ GU₀ GV₀ y hyη).trans (hoff U' V' GU' GV' y hyη).symm
    have hbound : (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, H₀ y) ≤ 0 :=
      (integral_congr_ae hHae).le.trans hineq
    exact hbound
  exact ⟨L,hRL,hprop,hpE,u,z,v,U,Z,V,GU,GV,hu,hz,hv,hEU,hEV,hshare,hlate,hpositive,hglobalOrder,hunforced,
    hglobalMass,hglobalSmooth,hstable,hglobalTest,hglobalFixed⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.LocalEnergy.Weak

private theorem removal_compact_obstacles_common_slab {n : ℕ}
    (b T : ℝ) (hbT : b < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T) :
    ∃ R t₁ t₂ : ℝ, 0 < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < T ∧
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ ∪ tsupport φ
  have hK : IsCompact K := hcψ.union hcφ
  have hKsub : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T := union_subset hsψ hsφ
  have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hc.comp continuous_fst
  by_cases hne : K.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hne hlen.continuousOn
    obtain ⟨l,hl,hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨v,hv,htop⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    have hbl : b < l.2 := (hKsub hl).2.1
    have hvT : v.2 < T := (hKsub hv).2.2
    have hlv : l.2 ≤ v.2 := htop hl
    let R : ℝ := PParabolic.spatialLength z.1+1
    let t₁ : ℝ := (b+l.2)/2
    let t₂ : ℝ := (v.2+T)/2
    have hlen0 : 0 ≤ PParabolic.spatialLength z.1 := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
    have hR : 0 < R := by dsimp [R]; linarith
    have hbt₁ : b < t₁ := by dsimp [t₁]; linarith
    have ht₁t₂ : t₁ ≤ t₂ := by dsimp [t₁,t₂]; linarith
    have ht₂T : t₂ < T := by dsimp [t₂]; linarith
    have hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
      intro y hy
      have hsp := hmax hy
      have hlo := hmin hy
      have hhi := htop hy
      change PParabolic.spatialLength y.1 ≤ PParabolic.spatialLength z.1 at hsp
      change l.2 ≤ y.2 at hlo
      change y.2 ≤ v.2 at hhi
      refine ⟨?_,?_,?_⟩
      · change PParabolic.spatialLength y.1 < R
        dsimp [R]
        linarith
      · dsimp [t₁]
        linarith
      · dsimp [t₂]
        linarith
    exact ⟨R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂T,
      subset_union_left.trans hKslab,subset_union_right.trans hKslab⟩
  · let t₁ : ℝ := (2*b+T)/3
    let t₂ : ℝ := (b+2*T)/3
    have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hsψ' : tsupport ψ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have : y ∈ K := Or.inl hy
      simp [hKempty] at this
    have hsφ' : tsupport φ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have : y ∈ K := Or.inr hy
      simp [hKempty] at this
    refine ⟨1,t₁,t₂,by norm_num,by dsimp [t₁]; linarith,
      by dsimp [t₁,t₂]; linarith,by dsimp [t₂]; linarith,?_,?_⟩
    · rw [hsψ']
      exact empty_subset _
    · rw [hsφ']
      exact empty_subset _

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- Assuming `capWS` satisfies the whole-space capacity characterization `hWS1`,
whole-space penalty removal holds for the original compactly supported obstacles. -/
private theorem removal_whole_capacity_smoothing_with {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (capWS : ℝ → Set (PParabolic.Space n × ℝ) → ℝ≥0∞)
    (hWS1 : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
      ∃ L₀ : ℝ,
        ∀ (K : Set (PParabolic.Space n × ℝ)) (t₁ : ℝ) (hK : IsCompact K)
          (_hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
          (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
          (hL : 0 < L) (hbc : b < c) (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
          capWS a K = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
            ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩)
    (C : ℝ) (_hC : 0 < C) (_hBall : ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*(cap.toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) :
    ∀ (b T a tstar : ℝ) (_hbT : b < T) (_ha : 0 < a) (_htstarT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (_hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
      (_hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    ∃ (R t₁ t₂ : ℝ) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T),
      0 < R ∧ tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    ∃ L : ℝ, R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L ∧
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T, 0 ≤ V y-U y) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂volume,
        0 ≤ (PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x ∧
        (tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-
            max ((PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-
            max ((PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x) 0) 0)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x, ENNReal.ofReal ((PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x)) ≤ capWS a (tsupport φ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume,
        (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x ≤
          C*(capWS a (tsupport φ)).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL'))) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        ∃ (L' : ℝ) (hLL' : L ≤ L'),
        tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T ∧
        ∃ (U' V' : PParabolic.Space n × ℝ → ℝ) (GU' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' GU' ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T V' GV' ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) ∧
            (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)) ∧
          U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
          V' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] V ∧
          GU' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GU ∧
          GV' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GV ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
            U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
            V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
            GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
            GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
            -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
          -((PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 -
            (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
            PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) := by
  classical
  have hWhole := removal_whole_capacity_stabilized_ball_with hn p hp2 capWS hWS1 C _hC _hBall
  intro b T a tstar hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  obtain ⟨R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂T,hsψ',hsφ'⟩ :=
    removal_compact_obstacles_common_slab b T hbT ψ φ hcψ hcφ hsψ hsφ
  refine ⟨R,t₁,t₂,hbt₁,ht₁t₂,ht₂T,hR,hsψ',hsφ',?_⟩
  exact hWhole R b T t₁ t₂ a tstar hR hbt₁ ht₁t₂ ht₂T ha htstarT
    ψ φ hψ hφ hcψ hcφ hsψ' hsφ' hψa hφa hend j

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- Assuming `capWS` satisfies the whole-space capacity characterization `hWS1`,
the retained-obstacle penalty estimate holds for the original ball and whole-space data. -/
private theorem removal_retained_obstacle_finite_horizon {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (capWS : ℝ → Set (PParabolic.Space n × ℝ) → ℝ≥0∞)
    (hWS1 : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
      ∃ L₀ : ℝ,
        ∀ (K : Set (PParabolic.Space n × ℝ)) (t₁ : ℝ) (hK : IsCompact K)
          (_hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
          (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
          (hL : 0 < L) (hbc : b < c) (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
          capWS a K = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
            ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩) :
    ∃ C : ℝ, 0 < C ∧
    (∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*(cap.toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
    (∀ (b T a tstar : ℝ) (_hbT : b < T) (_ha : 0 < a) (_htstarT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (_hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
      (_hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    ∃ (R t₁ t₂ : ℝ) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T),
      0 < R ∧ tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    ∃ L : ℝ, R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L ∧
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T, 0 ≤ V y-U y) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂volume,
        0 ≤ (PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x ∧
        (tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-
            max ((PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-
            max ((PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x) 0) 0)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x, ENNReal.ofReal ((PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x)) ≤ capWS a (tsupport φ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume,
        (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x ≤
          C*(capWS a (tsupport φ)).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL'))) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        ∃ (L' : ℝ) (hLL' : L ≤ L'),
        tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T ∧
        ∃ (U' V' : PParabolic.Space n × ℝ → ℝ) (GU' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' GU' ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T V' GV' ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) ∧
            (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)) ∧
          U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
          V' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] V ∧
          GU' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GU ∧
          GV' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GV ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
            U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
            V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
            GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
            GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
            -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
          -((PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 -
            (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
            PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0)) := by
  obtain ⟨C,hC,hBall⟩ := PParabolic.Boundary.Internal.Necessity.removal_penalty_ball_capacity_smoothing_all hn p hp2
  have hWhole := removal_whole_capacity_smoothing_with hn p hp2 capWS hWS1 C hC hBall
  exact ⟨C,hC,hBall,hWhole⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem removal_compact_capacity_top_independent {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c S a : ℝ) (K : Set (PParabolic.Space n × ℝ))
    (hR : 0 < R) (hbc : b < c) (hbS : b < S) (ha : 0 < a)
    (hK : IsCompact K) (hKc : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hKS : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S) :
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R,b,c,a,K,hR,hbc,ha,hK,hKc⟩ =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R,b,S,a,K,hR,hbS,ha,hK,hKS⟩ := by
  classical
  let d₁ : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKc⟩
  let d₂ : PParabolic.CapacityDatum n := ⟨R,b,S,a,K,hR,hbS,ha,hK,hKS⟩
  have h₁ := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₁
  have h₂ := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₂
  dsimp only at h₁ h₂
  rcases h₁ with ⟨_hsource₁,huniq₁,_hQ₁,_hmap₁,_hf₁,hmass₁,_huniqQ₁⟩
  rcases h₂ with ⟨hsource₂,_huniq₂,_hQ₂,_hmap₂,_hf₂,hmass₂,_huniqQ₂⟩
  have heq : Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₂) =
      Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₁) :=
    (huniq₁ _).mp hsource₂
  change (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
      (Subtype.val ⁻¹' K) =
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₂)
      (Subtype.val ⁻¹' K)
  rw [hmass₁,hmass₂,heq]
  rfl

private theorem removal_compact_obstacles_later_horizon {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T c : ℝ) (hbT : b < T) (_hbc : b < c)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Ioi b) (hsφ : tsupport φ ⊆ D ×ˢ Ioi b) :
    ∃ S : ℝ, T < S ∧ c < S ∧ b < S ∧
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder D b S ∧ tsupport φ ⊆ PParabolic.spaceTimeCylinder D b S := by
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ ∪ tsupport φ
  have hK : IsCompact K := hcψ.union hcφ
  obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_snd.continuousOn
  let S : ℝ := max (max (T+1) (c+1)) (B+1)
  have hTS : T < S := by dsimp [S]; linarith [le_max_left (T+1) (c+1),le_max_left (max (T+1) (c+1)) (B+1)]
  have hcS : c < S := by dsimp [S]; linarith [le_max_right (T+1) (c+1),le_max_left (max (T+1) (c+1)) (B+1)]
  have hBS : B < S := by dsimp [S]; linarith [le_max_right (max (T+1) (c+1)) (B+1)]
  refine ⟨S,hTS,hcS,hbT.trans hTS,?_,?_⟩
  · intro y hy
    have hyK : y ∈ K := Or.inl hy
    exact ⟨(hsψ hy).1,(hsψ hy).2,lt_of_le_of_lt (hB ⟨y,hyK,rfl⟩) hBS⟩
  · intro y hy
    have hyK : y ∈ K := Or.inr hy
    exact ⟨(hsφ hy).1,(hsφ hy).2,lt_of_le_of_lt (hB ⟨y,hyK,rfl⟩) hBS⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

/-- Assuming `capWS` satisfies the whole-space capacity characterization `hWS1`,
the retained-obstacle penalty estimate holds for the original ball and whole-space continuation data. -/
private theorem removal_retained_obstacle_after_source_composition {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    (∀ (R b c T a tstar : ℝ) (hR : 0 < R) (hbc : b < c) (_hbT : b < T)
      (ha : 0 < a) (_htstarT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioi b)
      (hsφc : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
      ∃ (S : ℝ) (hbS : b < S), T < S ∧ c < S ∧
        tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S ∧
        tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S ∧
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b S
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφc⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b S),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) S), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*(cap.toReal)^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
    (∀ (capWS : ℝ → Set (PParabolic.Space n × ℝ) → ℝ≥0∞)
    (_hWS1 : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
      ∃ L₀ : ℝ,
        ∀ (K : Set (PParabolic.Space n × ℝ)) (t₁ : ℝ) (hK : IsCompact K)
          (_hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
          (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
          (hL : 0 < L) (hbc : b < c) (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
          let d : PParabolic.CapacityDatum n := ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩
          capWS a K = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d ∧
          (∀ (c' : ℝ) (hbc' : b < c') (_ht₂c' : t₂ < c')
            (hKQ' : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c'),
            PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d =
              PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
                ⟨L,b,c',a,K,hL,hbc',ha,hK,hKQ'⟩) ∧
          (let P : PParabolic.Space n × ℝ → ℝ := fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
          ∃ μ : Measure (PParabolic.Capacity.continuation d),
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) P G ∧
              ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G η.val)
                  (volume.restrict (PParabolic.Capacity.continuation d)) ∧
                (∫ z in PParabolic.Capacity.continuation d,
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G η.val z) =
                  ∫ z : PParabolic.Capacity.continuation d, η.val z.val ∂μ) ∧
            μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ K})),
    ∀ (b T a tstar : ℝ) (_hbT : b < T) (_ha : 0 < a) (_htstarT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (_hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
      (_hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
      ∃ (S : ℝ) (_hbS : b < S), T < S ∧
        tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S ∧
        tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S ∧
    ∃ (R t₁ t₂ : ℝ) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂S : t₂ < S),
      0 < R ∧ tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    ∃ L : ℝ, R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b S U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b S V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S, 0 ≤ V y-U y) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, ∀ᵐ x ∂volume,
        0 ≤ (PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x ∧
        (tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-
            max ((PParabolic.euclideanBall L).indicator (fun x => V (x,t.val)) x) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-
            max ((PParabolic.euclideanBall L).indicator (fun x => U (x,t.val)) x) 0) 0)) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S) ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b S),
        (∫⁻ x, ENNReal.ofReal ((PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x)) ≤ capWS a (tsupport φ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) S), ∀ᵐ x ∂volume,
        (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) x -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) x ≤
          C*(capWS a (tsupport φ)).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL'))) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        ∃ (L' : ℝ) (hLL' : L ≤ L'),
        tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b S ∧
        ∃ (U' V' : PParabolic.Space n × ℝ → ℝ) (GU' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S U' GU' ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S V' GV' ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) ∧
            (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)) ∧
          U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S] U ∧
          V' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S] V ∧
          GU' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S] GU ∧
          GV' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S] GV ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b S,
            U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
            V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
            GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
            GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
            -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
        (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
          -((PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 -
            (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
            PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0)) := by
  classical
  obtain ⟨C,hC,hBall⟩ := PParabolic.Boundary.Internal.Necessity.removal_penalty_ball_capacity_smoothing_all hn p hp2
  refine ⟨C,hC,?_,?_⟩
  · intro R b c T a tstar hR hbc hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφc hψa hφa hend j
    have hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Ioi b := by
      intro y hy
      exact ⟨(hsφc hy).1,(hsφc hy).2.1⟩
    obtain ⟨S,hTS,hcS,hbS,hsψS,hsφS⟩ :=
      removal_compact_obstacles_later_horizon (PParabolic.euclideanBall R) b T c hbT hbc
        ψ φ hcψ hcφ hsψ hsφ
    refine ⟨S,hbS,hTS,hcS,hsψS,hsφS,?_⟩
    have hcap := removal_compact_capacity_top_independent hn p (Or.inr hp2)
      R b c S a (tsupport φ) hR hbc hbS ha hcφ hsφc hsφS
    have hresult := hBall R b S a tstar hR hbS ha (htstarT.trans hTS)
      ψ φ hψ hφ hcψ hcφ hsψS hsφS hψa hφa hend j
    simpa only [hcap] using hresult
  · intro capWS hWS1
    have hWS1eq : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
      ∃ L₀ : ℝ,
        ∀ (K : Set (PParabolic.Space n × ℝ)) (t₁ : ℝ) (hK : IsCompact K)
          (_hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
          (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
          (hL : 0 < L) (hbc : b < c) (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
          capWS a K = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
            ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩ := by
      intro R b t₂ a hR ha
      obtain ⟨L₀, hL₀⟩ := hWS1 R b t₂ a hR ha
      refine ⟨L₀, ?_⟩
      intro K t₁ hK hKslab L c hL₀L ht₂c hL hbc hKQ
      exact (hL₀ K t₁ hK hKslab L c hL₀L ht₂c hL hbc hKQ).1
    have hWhole := removal_whole_capacity_smoothing_with hn p hp2 capWS hWS1eq C hC hBall
    intro b T a tstar hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
    obtain ⟨S,hTS,_hcS,hbS,hsψS,hsφS⟩ :=
      removal_compact_obstacles_later_horizon (univ : Set (PParabolic.Space n)) b T T hbT hbT
        ψ φ hcψ hcφ hsψ hsφ
    refine ⟨S,hbS,hTS,hsψS,hsφS,?_⟩
    exact hWhole b S a tstar hbS ha (htstarT.trans hTS)
      ψ φ hψ hφ hcψ hcφ hsψS hsφS hψa hφa hend j

end Wiener.Necessity
