/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews
import PParabolic.GeneralReference.Balayage
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricCutoffProfile
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricSmoothTests
import PParabolic.Equation.Weak.Testing.PairingLimits
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.FunctionSpaces.Lp.NormConvergence
import PParabolic.Analysis.EnergyDiagonal
import PParabolic.Capacity.Capacity.ReductionRieszSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! Signed weak-pairing limits for the capacity-height comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology Convolution

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem tendsto_integral_of_uniformOn_compact_support
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [Measure.Regular μ] (K : Set X) (hK : IsCompact K)
    (hμK : μ K < ⊤) (hsupport : μ.support ⊆ K)
    (v : X → ℝ) (hv : ContinuousOn v K) (vs : ℕ → X → ℝ)
    (hvs : ∀ j, AEStronglyMeasurable (vs j) μ)
    (hlim : TendstoUniformlyOn vs v atTop K) :
    μ univ < ⊤ ∧
      Tendsto (fun j => ∫ z, vs j z ∂μ) atTop (𝓝 (∫ z, v z ∂μ)) := by
  have hs : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae_of_regular
  have hae : ∀ᵐ z ∂μ, z ∈ K := by
    filter_upwards [hs] with z hz
    exact hsupport hz
  have hfinite : μ univ < ⊤ :=
    (measure_mono_ae (hae.mono fun _ hz _ => hz)).trans_lt hμK
  let : IsFiniteMeasure μ := ⟨hfinite⟩
  have hc : IsCompact ((fun z => |v z|) '' K) :=
    hK.image_of_continuousOn (continuous_abs.comp_continuousOn hv)
  obtain ⟨C, hC⟩ := hc.bddAbove
  have hC' : ∀ z ∈ K, |v z| ≤ C := fun z hz => hC ⟨z, hz, rfl⟩
  have hunif := (Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one
  have hdom : ∀ᶠ j : ℕ in atTop, ∀ᵐ z ∂μ, ‖vs j z‖ ≤ C + 1 := by
    filter_upwards [hunif] with j hj
    filter_upwards [hae] with z hz
    have hd : |vs j z - v z| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hj z hz
    rw [Real.norm_eq_abs]
    have hb := abs_le.mp (hC' z hz)
    rcases abs_lt.mp hd with ⟨hdlo, hdhi⟩
    exact abs_le.mpr ⟨by linarith [hdlo, hb.1], by linarith [hdhi, hb.2]⟩
  have hlim' : ∀ᵐ z ∂μ, Tendsto (fun j => vs j z) atTop (𝓝 (v z)) := by
    filter_upwards [hae] with z hz
    exact hlim.tendsto_at hz
  refine ⟨hfinite, ?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C + 1)
    (Eventually.of_forall hvs) hdom (integrable_const _) hlim'


/-- On a prescribed finite slab, build one smooth-test sequence,
identify the literal continuation measure as the Riesz measure for the fixed
raw gradient, and pass both signed pairings to their limits. The arbitrary
height is handled by a unit-bound normalization and its explicit scalar
L²-correction. -/
theorem symmetric_signed_pairing {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκeven : ∀ t, κ (-t) = κ t) (hκnonneg : ∀ t, 0 ≤ κ t)
    (hκmass : ∫ t, κ t = 1) (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (H : Space n × ℝ → HilbertVec n)
    (f : ℝ → FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
      d.domain.geometry.2.2.1)
    (hraw : IsWeakSupersolutionWith p
      (GeneralReference.continuation d.domain d.bottom)
      (PParabolic.GeneralReference.compactBalayageToReal p d) H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)))
    (hf : MemLp f p.q volume)
    (hprofile : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      (((f t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier]
          fun x => PParabolic.GeneralReference.compactBalayageToReal p d (x,t)) ∧
      (((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => H (x,t)))
    (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a c)
    (hθone : ∀ z ∈ d.compactSet, θ z.2 = 1) :
    let D := d.domain.carrier
    let U := GeneralReference.continuation d.domain d.bottom
    let Q := D ×ˢ Ioo a c
    let K_U : Set U := Subtype.val ⁻¹' d.compactSet
    let P : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
    let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V_k : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E (z.1,u))
    let J_k : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    let A_k : Space n × ℝ → HilbertVec n := fun z =>
      ∫ v : ℝ, κ (z.2-v) •
        (∫ u : ℝ, κ (v-u) • (if d.bottom < u then H (z.1,u) else 0))
    let F_θ : Space n × ℝ → ℝ := fun z => θ z.2 * V_k z
    let G_θ : Space n × ℝ → HilbertVec n := fun z => θ z.2 • A_k z
    let L_θ : Space n × ℝ → ℝ := fun z => deriv θ z.2 * V_k z + θ z.2 * J_k z
    let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
    ∃ ψ : ℕ → Analysis.smoothTestSubmodule U,
      ∃ α' β' : ℝ, a < α' ∧ α' < β' ∧ β' < c ∧
        (∀ j, tsupport (ψ j).val ⊆ D ×ˢ Icc α' β') ∧
        (∀ j, MemLp (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val)
          2 (volume.restrict Q)) ∧
        (∀ j, MemLp (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val)
          p.q (volume.restrict Q)) ∧
        Tendsto (fun j => eLpNorm (fun z => (ψ j).val z - F_θ z)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z - G_θ z)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z - L_θ z)
          2 (volume.restrict Q)) atTop (𝓝 0) ∧
        (∀ W, IsCompact W → W ⊆ Q →
          TendstoUniformlyOn (fun j => (ψ j).val) F_θ atTop W) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        μ.support ⊆ K_U ∧ μ univ < ⊤ ∧
        Integrable (fun z : U => V_k z.val) μ ∧
        (∀ φ : Analysis.smoothTestSubmodule U,
          Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val)
            (volume.restrict U) ∧
          (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) =
            ∫ z : U, φ.val z.val ∂μ) ∧
        (∀ ν : Measure U, IsLocallyFiniteMeasure ν → Measure.Regular ν →
          (∀ φ : Analysis.smoothTestSubmodule U,
            Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val)
              (volume.restrict U) ∧
            (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) =
              ∫ z : U, φ.val z.val ∂ν) → ν = μ) ∧
        Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μ) atTop
          (𝓝 (∫ z : U, V_k z.val ∂μ)) ∧
        Tendsto (fun j => ∫ z in Q,
          Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) atTop
          (𝓝 (∫ z in Q, -P z * L_θ z +
            inner ℝ (Equation.pFlux p (H z)) (G_θ z))) ∧
        (∫ z : U, V_k z.val ∂μ) =
          ∫ z in Q, -P z * L_θ z +
            inner ℝ (Equation.pFlux p (H z)) (G_θ z) := by
  classical
  dsimp only
  let D := d.domain.carrier
  let U := GeneralReference.continuation d.domain d.bottom
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
  let K_U : Set U := Subtype.val ⁻¹' d.compactSet
  let P : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
  let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V_k : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E (z.1,u))
  let J_k : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  let A_k : Space n × ℝ → HilbertVec n := fun z =>
    ∫ v : ℝ, κ (z.2-v) •
      (∫ u : ℝ, κ (v-u) • (if d.bottom < u then H (z.1,u) else 0))
  let F_θ : Space n × ℝ → ℝ := fun z => θ z.2 * V_k z
  let G_θ : Space n × ℝ → HilbertVec n := fun z => θ z.2 • A_k z
  let L_θ : Space n × ℝ → ℝ := fun z => deriv θ z.2 * V_k z + θ z.2 * J_k z
  let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hQU : Q ⊆ U := by
    rintro z ⟨hzD, hza, _hzc⟩
    exact ⟨hzD, hba.trans hza⟩
  have hD : IsOpen D := d.domain.geometry.1
  have hDb : Bornology.IsBounded D := d.domain.geometry.2.2.1
  have hQbounded : Bornology.IsBounded Q := hDb.prod (Metric.isBounded_Ioo a c)
  have hQmeas : MeasurableSet Q := (hD.prod isOpen_Ioo).measurableSet
  haveI : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne

  have hprofile' := symmetric_cutoff_profile hn p hp d lo hi s T
    hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp
    H f hraw hEnergy hf hprofile a c hba hac hKQ θ hθ hcθ hsθ
  dsimp only at hprofile'
  rcases hprofile' with
    ⟨_hE, _hEH, hV, _hA, _hW, hVbound, _hJbound, hFcont, _hLcont,
      hF, hG, hL2, hLp, _hder, htestData⟩
  rcases htestData with ⟨α, β, hα, hαβ, hβ, hsupport, hslices, hweak⟩
  have hsupportAll : ∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
      (∀ x ∈ D, ∀ t, t ∉ Icc α β →
        F_θ (x,t) = 0 ∧ G_θ (x,t) = 0 ∧ L_θ (x,t) = 0) :=
    ⟨α, β, hα, hαβ, hβ, by
      simpa only [F_θ, G_θ, L_θ, V_k, J_k, A_k, E, P] using hsupport⟩

  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  let Kθ : ℝ := max Cθ 0
  have hKθ : 0 ≤ Kθ := le_max_right _ _
  have hθbound (t : ℝ) : ‖θ t‖ ≤ Kθ :=
    (hCθ (Set.mem_range_self t)).trans (le_max_left _ _)
  let M : ℝ := Kθ * d.height
  have hM : 0 ≤ M := mul_nonneg hKθ d.height_pos.le
  have hFbound : ∀ z ∈ Q, |F_θ z| ≤ M := by
    rintro ⟨x,t⟩ ⟨hx, _ht⟩
    have hVb : 0 ≤ V_k (x,t) ∧ V_k (x,t) ≤ d.height := by
      simpa only [V_k] using hVbound (x,t) hx
    have hθb : |θ t| ≤ Kθ := by simpa only [Real.norm_eq_abs] using hθbound t
    change |θ t * V_k (x,t)| ≤ M
    calc
      |θ t * V_k (x,t)| = |θ t| * V_k (x,t) := by
        rw [abs_mul, abs_of_nonneg hVb.1]
      _ ≤ Kθ * d.height := mul_le_mul hθb hVb.2 hVb.1 hKθ

  obtain ⟨ψ, α', β', hα', hαβ', hβ', hψsupport, hψtime2, hψgrad,
      hψvalueLimit, hψgradLimit, hψtimeLimit2, hψuniform⟩ :=
    symmetric_smooth_tests_L2 p hp hD hDb d.bottom a c hba hac
      F_θ L_θ G_θ M hM hF hG hL2 hLp hFbound hFcont _hLcont
      _hder hslices hsupportAll hweak
  
  have hKUsubset : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val, hKUsubset z.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hrange : Set.range e = K_U := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hKUcompact : IsCompact K_U := by
    rw [← hrange]
    exact @isCompact_range _ _ inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  have hmuChar := GeneralReference.continuationMeasure_characterization
    hn p (Or.inr hp) d μ
  obtain ⟨_hUchar, P0, hP0, hRiesz0⟩ := hmuChar.mpr rfl
  have hP0P : EqOn P0 P U := by
    intro z hz
    have h₁ := hP0 ⟨z, hz⟩
    have h₁' : P0 z =
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal := by
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal h₁
    have h₂ : P z =
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal := by
      dsimp [P, PParabolic.GeneralReference.compactBalayageToReal, U]
      rw [dif_pos hz]
    exact h₁'.trans h₂.symm
  have hRieszP : IsRieszMeasure p U P μ :=
    PParabolic.IsRieszMeasure.congr_on p U hU P0 P hP0P μ hRiesz0
  obtain ⟨hμloc, hμreg, J, hJ, hrepJ⟩ := hRieszP
  haveI : IsLocallyFiniteMeasure μ := hμloc
  haveI : Measure.Regular μ := hμreg
  have hHcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P H :=
    hraw.1.coherent
  have hPairH (φ : Analysis.smoothTestSubmodule U) :
      ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z =
        ∫ z : U, φ.val z.val ∂μ := by
    calc
      _ = ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z :=
        (PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
          p U hU P hraw.1.localBochnerSobolev J H hJ hHcoh φ).symm
      _ = _ := (hrepJ φ).2
  have hIntegrableH (φ : Analysis.smoothTestSubmodule U) :
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val)
        (volume.restrict U) :=
    Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_weakIntegrand
      hU hraw.1 φ
  have hRieszH : IsRieszMeasure p U P μ :=
    ⟨hμloc, hμreg, H, hHcoh, fun φ => ⟨hIntegrableH φ, hPairH φ⟩⟩

  have hprovider := PParabolic.Internal.TierC.capacitaryMeasure_continuation
    hn p (Or.inr hp) d
  have hμsupport : μ.support ⊆ K_U := hprovider.2.1
  have hμK : μ K_U < ⊤ := by
    have hμc : IsFiniteMeasureOnCompacts μ :=
      @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure U _ _ μ hμloc
    exact @IsCompact.measure_lt_top U _ _ μ hμc K_U hKUcompact
  have hsuppAE : ∀ᵐ z ∂μ, z ∈ K_U := by
    filter_upwards [Measure.support_mem_ae_of_regular] with z hz
    exact hμsupport hz
  have hμuniv : μ univ < ⊤ :=
    (measure_mono_ae (hsuppAE.mono fun _ hz _ => hz)).trans_lt hμK
  have hrestrict : μ.restrict K_U = μ := Measure.restrict_eq_self_of_ae_mem hsuppAE

  have hFV : EqOn (fun z : U => F_θ z.val) (fun z => V_k z.val) K_U := by
    intro z hz
    simp [F_θ, hθone z.val hz]
  have hFcontU : ContinuousOn (fun z : U => F_θ z.val) K_U := by
    have hcont : ContinuousOn (fun z : U => F_θ z.val) K_U := by
      apply ContinuousOn.comp hFcont
        (continuous_subtype_val.continuousOn : ContinuousOn (fun z : U => z.val) K_U)
      intro z hz
      exact ⟨(hKQ hz).1, mem_univ _⟩
    exact hcont
  have hVcontU : ContinuousOn (fun z : U => V_k z.val) K_U := hFcontU.congr hFV.symm
  have hVintK : Integrable (fun z : U => V_k z.val) (μ.restrict K_U) :=
    hVcontU.integrableOn_compact hKUcompact
  have hVint : Integrable (fun z : U => V_k z.val) μ := by
    rw [← hrestrict]
    exact hVintK

  have hψsourceUniform : TendstoUniformlyOn
      (fun j (z : U) => (ψ j).val z.val) (fun z : U => V_k z.val) atTop K_U := by
    have hKuniform := hψuniform d.compactSet d.isCompact hKQ
    rw [Metric.tendstoUniformlyOn_iff] at hKuniform ⊢
    intro δ hδ
    filter_upwards [hKuniform δ hδ] with j hj
    intro z hz
    have hv : F_θ z.val = V_k z.val := hFV hz
    simpa only [hv] using hj z.val hz
  have hψaes (j : ℕ) : AEStronglyMeasurable
      (fun z : U => (ψ j).val z.val) μ :=
    ((ψ j).property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable
  have hsourceLimit :=
    tendsto_integral_of_uniformOn_compact_support μ K_U hKUcompact hμK
      hμsupport (fun z : U => V_k z.val) hVcontU
      (fun j z => (ψ j).val z.val) hψaes hψsourceUniform

  have hPmeasU : AEStronglyMeasurable P (volume.restrict U) := hraw.1.1
  have hPmeasQ : AEStronglyMeasurable P (volume.restrict Q) :=
    hPmeasU.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hHglobal : MemLp H p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hraw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hHq : MemLp H p.q (volume.restrict Q) :=
    hHglobal.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hTimeLimit1 := PParabolic.FunctionSpaces.tendsto_eLpNorm_of_exponent_le
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
    (fun j => (hψtime2 j).aestronglyMeasurable.sub hL2.aestronglyMeasurable)
    hψtimeLimit2
  have hψtime1 (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 1
      (volume.restrict Q) := (hψtime2 j).mono_exponent (by norm_num)
  have hD1 : MemLp L_θ 1 (volume.restrict Q) := hLp.mono_exponent (by
    rw [Exponent.q]
    exact (ENNReal.one_le_ofReal).2 (by linarith [p.one_lt]))

  obtain ⟨u₀, hu₀, _hsuper, _hweak, hnonneg, hbound, _hzero, _hstrip, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  have hObstacle (z : Space n × ℝ) :
      (GeneralReference.compactObstacle d).function z ≤ d.height := by
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hPbound : ∀ z ∈ Q, P z ∈ Icc (0 : ℝ) d.height := by
    rintro ⟨x,t⟩ hzQ
    have hzU : (x,t) ∈ U := hQU hzQ
    have hreal : u₀ (x,t) = P (x,t) := by
      have hreal' : u₀ (x,t) =
          (GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) ⟨(x,t), hzU⟩).toReal := by
        simpa only [EReal.toReal_coe] using
          congrArg EReal.toReal (hu₀ ⟨(x,t), hzU⟩)
      dsimp [P, PParabolic.GeneralReference.compactBalayageToReal, U]
      rw [dif_pos hzU]
      exact hreal'
    rw [← hreal]
    exact ⟨hnonneg (x,t) hzU, hbound d.height hObstacle (x,t) hzU⟩

  let C : ℝ := max 1 d.height
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hheightC : d.height ≤ C := le_max_right _ _
  let Punit : Space n × ℝ → ℝ := fun z => C⁻¹ * P z
  have hPunitmeas : AEStronglyMeasurable Punit (volume.restrict Q) := by
    change AEStronglyMeasurable (fun z => C⁻¹ * P z) (volume.restrict Q)
    exact hPmeasQ.const_smul C⁻¹
  have hPunitbound : ∀ᵐ z ∂volume.restrict Q, Punit z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hb := hPbound z hz
    change C⁻¹ * P z ∈ Icc (0 : ℝ) 1
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hC.le) hb.1
    · have hdiv : C⁻¹ * P z = P z / C := by
        rw [div_eq_mul_inv]
        ring
      rw [hdiv, div_le_one hC]
      exact hb.2.trans hheightC

  have hP2 : MemLp P 2 (volume.restrict Q) := by
    apply MemLp.of_bound hPmeasQ d.height
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hb := hPbound z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hPunit2 : MemLp Punit 2 (volume.restrict Q) := by
    apply MemLp.of_bound hPunitmeas 1
    filter_upwards [hPunitbound] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  let Corr : Space n × ℝ → ℝ := fun z => Punit z - P z
  have hCorr2 : MemLp Corr 2 (volume.restrict Q) := by
    exact hPunit2.sub hP2
  have hCorrPair := PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    (fun _ : ℕ => hCorr2) hψtime2 hCorr2 hL2
    (by
      simpa only [sub_self, eLpNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
    hψtimeLimit2
  have hUnitPair := PParabolic.Equation.LocalEnergy.Weak.tendsto_weak_pairing_of_L1_time p Q Punit H G_θ L_θ
    (fun j => (ψ j).val) hPunitmeas hPunitbound hHq hG hD1 hψtime1
    hψgrad hTimeLimit1 hψgradLimit

  have hfluxInt (j : ℕ) : Integrable
      (fun z => inner ℝ (Equation.pFlux p (H z))
        (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z))
      (volume.restrict Q) :=
    Analysis.Internal.integrable_dual_inner p (Equation.Internal.memLp_pFlux p hHq)
      (hψgrad j)
  have htimeUnitInt (j : ℕ) : Integrable
      (fun z => -Punit z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z)
      (volume.restrict Q) := by
    have hneg := (hPunit2.integrable_mul (hψtime2 j)).neg
    have heq : -(Punit * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) =ᵐ[
        volume.restrict Q] fun z => -Punit z *
          Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z := by
      filter_upwards [] with z
      simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
    exact hneg.congr heq
  have hunitInt (j : ℕ) : Integrable
      (Equation.LocalEnergy.Weak.weakIntegrand p Punit H (ψ j).val)
      (volume.restrict Q) := by
    change Integrable
      (fun z => -Punit z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z +
        inner ℝ (Equation.pFlux p (H z))
          (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z))
      (volume.restrict Q)
    exact (htimeUnitInt j).add (hfluxInt j)
  have hCorrInt (j : ℕ) : Integrable
      (fun z => Corr z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z)
      (volume.restrict Q) := hCorr2.integrable_mul (hψtime2 j)
  have hunitFinalInt : Integrable
      (fun z => -Punit z * L_θ z + inner ℝ (Equation.pFlux p (H z)) (G_θ z))
      (volume.restrict Q) := by
    have ht := (hPunit2.integrable_mul hL2).neg
    have hg := Analysis.Internal.integrable_dual_inner p
      (Equation.Internal.memLp_pFlux p hHq) hG
    have ht' : Integrable (fun z => -Punit z * L_θ z) (volume.restrict Q) := by
      have heq : -(Punit * L_θ) =ᵐ[volume.restrict Q] fun z => -Punit z * L_θ z := by
        filter_upwards [] with z
        simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
      exact ht.congr heq
    exact ht'.add hg
  have hCorrFinalInt : Integrable (fun z => Corr z * L_θ z)
      (volume.restrict Q) := hCorr2.integrable_mul hL2
  have hactualSeq (j : ℕ) :
      (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) =
        (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p Punit H (ψ j).val z) +
          ∫ z in Q, Corr z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z := by
    have hfun : Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val =
        Equation.LocalEnergy.Weak.weakIntegrand p Punit H (ψ j).val +
          fun z => Corr z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z := by
      funext z
      simp only [Equation.LocalEnergy.Weak.weakIntegrand, Corr, Pi.add_apply]
      ring
    calc
      _ = ∫ z in Q,
          (Equation.LocalEnergy.Weak.weakIntegrand p Punit H (ψ j).val +
            fun z => Corr z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z) z := by
        rw [hfun]
      _ = _ := integral_add (hunitInt j) (hCorrInt j)
  have hLimitSum := hUnitPair.add hCorrPair
  have hfinalIntegral :
      (∫ z in Q, -Punit z * L_θ z +
        inner ℝ (Equation.pFlux p (H z)) (G_θ z)) +
        ∫ z in Q, Corr z * L_θ z =
      ∫ z in Q, -P z * L_θ z +
        inner ℝ (Equation.pFlux p (H z)) (G_θ z) := by
    rw [← integral_add hunitFinalInt hCorrFinalInt]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [Corr]
    ring
  have hweakLimit : Tendsto
      (fun j => ∫ z in Q,
        Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) atTop
      (𝓝 (∫ z in Q, -P z * L_θ z +
        inner ℝ (Equation.pFlux p (H z)) (G_θ z))) := by
    have hseq : (fun j => ∫ z in Q,
        Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) =
        fun j => (∫ z in Q,
          Equation.LocalEnergy.Weak.weakIntegrand p Punit H (ψ j).val z) +
          ∫ z in Q, Corr z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z :=
      funext hactualSeq
    rw [hseq]
    rw [← hfinalIntegral]
    exact hLimitSum

  have hRieszUnique (ν : Measure U) (hνloc : IsLocallyFiniteMeasure ν)
      (hνreg : Measure.Regular ν)
      (hνrep : ∀ φ : Analysis.smoothTestSubmodule U,
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val)
          (volume.restrict U) ∧
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) =
          ∫ z : U, φ.val z.val ∂ν) : ν = μ := by
    obtain ⟨_ρ, _hρ, huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU P
      (IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hraw))
    exact (huniq ν ⟨hνloc, hνreg, H, hHcoh, hνrep⟩).trans
      (huniq μ hRieszH).symm

  have hseqEq (j : ℕ) :
      (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) =
        ∫ z : U, (ψ j).val z.val ∂μ := by
    have hzQ (z : Space n × ℝ) (hz : z ∉ Q) :
        Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p P H (ψ j).val (fun hs => hz (by
          have htime : z.2 ∈ Icc α' β' := (hψsupport j hs).2
          exact ⟨(hψsupport j hs).1,
            hα'.trans_le htime.1, htime.2.trans_lt hβ'⟩))
    have hzU (z : Space n × ℝ) (hz : z ∉ U) :
        Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z = 0 :=
      hzQ z (fun hq => hz (hQU hq))
    calc
      _ = ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z := by
        calc
          _ = ∫ z, Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z :=
            setIntegral_eq_integral_of_forall_compl_eq_zero hzQ
          _ = ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hzU).symm
      _ = ∫ z : U, (ψ j).val z.val ∂μ := hPairH (ψ j)
  have hsourceAsWeak : Tendsto
      (fun j => ∫ z : U, (ψ j).val z.val ∂μ) atTop
      (𝓝 (∫ z in Q, -P z * L_θ z +
        inner ℝ (Equation.pFlux p (H z)) (G_θ z))) := by
    have heq : (fun j => ∫ z in Q,
        Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) =
        (fun j => ∫ z : U, (ψ j).val z.val ∂μ) := funext hseqEq
    simpa only [← heq] using hweakLimit
  have henergyIdentity := (tendsto_nhds_unique hsourceAsWeak hsourceLimit.2).symm

  refine ⟨ψ, α', β', hα', hαβ', hβ', hψsupport, hψtime2, hψgrad,
    hψvalueLimit, hψgradLimit, hψtimeLimit2, hψuniform, hμloc, hμreg,
    hμsupport, hμuniv, hVint, ?_, ?_, hsourceLimit.2, hweakLimit,
    henergyIdentity⟩
  · intro φ
    exact ⟨hIntegrableH φ, hPairH φ⟩
  · intro ν hνloc hνreg hνrep
    exact hRieszUnique ν hνloc hνreg hνrep


end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison
