/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricProfiles
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricCutoffProfile
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricSmoothTests
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricSignedPairing
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricCancellation
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricTerminalCutoff
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.BoxContact
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SpatialContinuity
import PParabolic.Equation.Weak.Testing.PairingLimits
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricSourceEnergyError
import PParabolic.Regularity.Degenerate.TraceQuarterProofSteps
import PParabolic.FunctionSpaces.TimeDependent.ZeroTraceConvolution
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof

/-! Assembly of the fixed finite-box, two-height symmetric pairing data for the parabolic capacity-height comparison. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- And 222--223:
transfers one selected potential witness to the literal real representative,
retaining its actual raw gradient and global Dirichlet profile. -/
theorem symmetric_actual_fixed_profile {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) :
    ∃ H : Space n × ℝ → HilbertVec n,
      ∃ f : ℝ → FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
        d.domain.geometry.2.2.1,
        IsWeakSupersolutionWith p
          (GeneralReference.continuation d.domain d.bottom)
          (PParabolic.GeneralReference.compactBalayageToReal p d) H ∧
        Integrable (fun z => ‖H z‖ ^ p.val)
          (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
        MemLp f p.q volume ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          (((f t).scalarLp : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier]
              fun x => PParabolic.GeneralReference.compactBalayageToReal p d (x,t)) ∧
          ((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier]
              fun x => H (x,t)) := by
  classical
  obtain ⟨u, H, hu, hraw, hEnergy, f, hf, hprofile⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.height_potential_global_profile hn p hp d
  let U := GeneralReference.continuation d.domain d.bottom
  let D := d.domain.carrier
  let P := PParabolic.GeneralReference.compactBalayageToReal p d
  have huP : EqOn u P U := by
    intro z hz
    calc
      u z = ((u z : EReal).toReal) := by simp
      _ = (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal :=
        congrArg EReal.toReal (hu ⟨z, hz⟩)
      _ = P z := by simp [P, PParabolic.GeneralReference.compactBalayageToReal, U, hz]
  have hrawP : IsWeakSupersolutionWith p U P H :=
    _root_.PParabolic.IsWeakSupersolutionWith.congr_on hraw
      ((d.domain.geometry.1.prod isOpen_Ioi).measurableSet) huP
  have hprofileP : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      (((f t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => P (x,t)) ∧
      ((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => H (x,t) := by
    filter_upwards [hprofile, ae_restrict_mem measurableSet_Ioi] with t ht htb
    rcases ht with ⟨hval, hgrad⟩
    have hvalP : (fun x => u (x,t)) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => P (x,t) := by
      filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
      exact huP ⟨hx, htb⟩
    exact ⟨hval.trans hvalP, hgrad⟩
  exact ⟨H, f, hrawP, hEnergy, hf, hprofileP⟩

/-- In:
records the literal boundedness and initial zero strip used in the terminal
cutoff passage. -/
theorem symmetric_actual_source_facts {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) :
    (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
      0 ≤ PParabolic.GeneralReference.compactBalayageToReal p d z ∧
        PParabolic.GeneralReference.compactBalayageToReal p d z ≤ d.height) ∧
    ∃ η : ℝ, 0 < η ∧
      (∀ x ∈ d.domain.carrier, ∀ t < d.bottom + η,
        (if d.bottom < t then PParabolic.GeneralReference.compactBalayageToReal p d (x,t) else 0) = 0) := by
  classical
  let U := GeneralReference.continuation d.domain d.bottom
  let D := d.domain.carrier
  let P := PParabolic.GeneralReference.compactBalayageToReal p d
  obtain ⟨u, hu, _hsuper, _hweak, hnonneg, hbound, hzero, hstrip, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  have huP : EqOn u P U := by
    intro z hz
    calc
      u z = ((u z : EReal).toReal) := by simp
      _ = (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal :=
        congrArg EReal.toReal (hu ⟨z, hz⟩)
      _ = P z := by simp [P, PParabolic.GeneralReference.compactBalayageToReal, U, hz]
  have hObstacle (z : Space n × ℝ) :
      (GeneralReference.compactObstacle d).function z ≤ d.height := by
    by_cases hz : z ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hupper := hbound d.height hObstacle
  have hpbound : ∀ z ∈ U, 0 ≤ P z ∧ P z ≤ d.height := by
    intro z hz
    rw [← huP hz]
    exact ⟨hnonneg z hz, hupper z hz⟩
  rcases hstrip with ⟨η, hη, hstrip⟩
  refine ⟨hpbound, η, hη, ?_⟩
  intro x hx t ht
  by_cases hbt : d.bottom < t
  · have htime : (x,t) ∈ spaceTimeCylinder d.domain.carrier d.bottom (d.bottom + η) := by
      simpa [spaceTimeCylinder] using And.intro hx ⟨hbt, ht⟩
    have hzU : (x,t) ∈ U := ⟨hx, hbt⟩
    have hzero' := hstrip (x,t) htime
    have hPzero : P (x,t) = 0 := (huP hzU).symm.trans hzero'
    simpa [hbt, P] using hPzero
  · simp [hbt]

private theorem symmetric_fixed_width_identity {n N : ℕ}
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
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => H (x,t))) :
    let U := GeneralReference.continuation d.domain d.bottom
    let P : (a : Space n × ℝ) → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
    let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let EH : Space n × ℝ → HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
    let V : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E (z.1,u))
    let A : Space n × ℝ → HilbertVec n := fun z =>
      ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • EH (z.1,u))
    let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
    (∫ z : U, V z.val ∂μ) =
      ∫ z in U, inner ℝ (Equation.pFlux p (H z)) (A z) := by
  classical
  dsimp only
  let U := GeneralReference.continuation d.domain d.bottom
  let D := d.domain.carrier
  let X : Measure (Space n × ℝ) := (volume.restrict D).prod volume
  let P := PParabolic.GeneralReference.compactBalayageToReal p d
  let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let EH : Space n × ℝ → HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let V : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E (z.1,u))
  let A : Space n × ℝ → HilbertVec n := fun z =>
    ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • EH (z.1,u))
  let J : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  let Vterm : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v)
  let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
  obtain ⟨hPbound, η, hη, hEzero⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_actual_source_facts hn p hp d
  have hKsubset : d.compactSet ⊆ D ×ˢ Ioi d.bottom := by
    intro z hz
    rcases d.subset hz with ⟨hx, hbt, _⟩
    exact ⟨hx, hbt⟩
  have hgeom := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_terminal_cutoff_geometry
    D d.bottom d.compactSet d.isCompact hKsubset
  rcases hgeom with ⟨⟨mgeo, hgeom⟩, _hpoint⟩
  let a : ℝ := d.bottom + (1 / ((mgeo : ℝ) + 2)) / 2
  let c : ℝ := d.bottom + (mgeo : ℝ) + 2
  let θ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t-d.bottom)/(1/((mgeo : ℝ)+2))-1) *
      Real.smoothTransition (d.bottom+(mgeo : ℝ)+1-t)
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
  have hgeom0 := hgeom mgeo le_rfl
  rcases hgeom0 with
    ⟨hQsub, hKQ, hθcompact, hθcont, hθsupp, hθrange, hθplateau⟩
  have hba : d.bottom < a := by
    dsimp [a]
    have hfrac : 0 < (1 / ((mgeo : ℝ) + 2)) / 2 := by positivity
    linarith
  have hac : a < c := by
    dsimp [a, c]
    have hm : (0:ℝ) ≤ (mgeo : ℝ) := Nat.cast_nonneg _
    have hden : 0 < (mgeo : ℝ) + 2 := by positivity
    have hsmall : (1 / ((mgeo : ℝ) + 2)) / 2 < 1 := by
      have hden' : 1 < (mgeo : ℝ) + 2 := by linarith
      have hfrac : 1 / ((mgeo : ℝ) + 2) < 1 := by
        rw [div_lt_one hden]
        linarith
      nlinarith [hfrac]
    nlinarith
  have hthetaSup : tsupport θ ⊆ Ioo a c := by
    change tsupport (fun t =>
      Real.smoothTransition ((t-d.bottom)/(1/((mgeo : ℝ)+2))-1) *
        Real.smoothTransition (d.bottom+(mgeo : ℝ)+1-t)) ⊆ Ioo a c
    simpa [a,c] using hθsupp
  have hthetaOne : ∀ z ∈ d.compactSet, θ z.2 = 1 := by
    intro z hz
    exact hθplateau z.2 (Set.mem_image_of_mem Prod.snd hz)
  have hcut := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_cutoff_profile hn p hp d lo hi s T
    hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp H f
    hraw hEnergy hf hprofile a c hba hac hKQ θ hθcont hθcompact hthetaSup
  rcases hcut with ⟨hEmem, hEHmem, hVmem, hAmem, _hzeroTrace, _hVbounds,
    _hJbounds, _hFcont, _hLcont, _hFmem, _hGmem, _hL2, _hLmem,
    _hderiv, _hsupportAndDist⟩
  have hEbound : ∀ x ∈ D, ∀ t, |E (x,t)| ≤ d.height := by
    intro x hx t
    by_cases ht : d.bottom < t
    · have hb := hPbound (x,t) ⟨hx, ht⟩
      have hbabs : |P (x,t)| ≤ d.height := by
        rw [abs_of_nonneg (by simpa [P] using hb.1)]
        simpa [P] using hb.2
      simpa [E, ht] using hbabs
    · simp [E, ht, d.height_pos.le]
  have hEsections : ∀ x ∈ D,
      AEStronglyMeasurable (fun t : ℝ => E (x,t)) volume := by
    intro x hx
    have heq : (fun t : ℝ => E (x,t)) =
        (Ioi d.bottom).indicator (fun t => P (x,t)) := by
      funext t
      by_cases ht : d.bottom < t
      · simp [E, P, PParabolic.GeneralReference.compactBalayageToReal,
          GeneralReference.continuation, ht]
      · simp [E, ht]
    rw [heq]
    exact PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.actual_zero_extended_section_measurable hn p hp d x hx
  have hterm := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_terminal_cutoff p hp D
    d.domain.geometry.1 d.domain.geometry.2.2.1 d.bottom ε η d.height
    hε hη d.height_pos.le κ hκ hcκ hκsupp hκnonneg hκmass hκeven
    E hEmem hEbound hEsections hEzero d.compactSet d.isCompact hKsubset
  dsimp only at hterm
  rcases hterm with ⟨⟨m₀, hm₀⟩, hθpoint, htimeTend⟩
  let θm : ℕ → ℝ → ℝ := fun m t =>
    Real.smoothTransition ((t-d.bottom)/(1/((m:ℝ)+2))-1) *
      Real.smoothTransition (d.bottom+(m:ℝ)+1-t)
  let Qm : ℕ → Set (Space n × ℝ) := fun m =>
    D ×ˢ Ioo (d.bottom+(1/((m:ℝ)+2))/2) (d.bottom+(m:ℝ)+2)
  let F : Space n × ℝ → ℝ := fun z =>
    inner ℝ (Equation.pFlux p (EH z)) (A z)
  have hFint : Integrable F X :=
    Equation.Internal.integrable_pFlux_inner p hEHmem hAmem
  have hFmeas : AEStronglyMeasurable F X := hFint.1
  have hθbounds (m : ℕ) (t : ℝ) : |θm m t| ≤ 1 := by
    have h₁ := Real.smoothTransition.nonneg
      ((t-d.bottom)/(1/((m:ℝ)+2))-1)
    have h₂ := Real.smoothTransition.nonneg (d.bottom+(m:ℝ)+1-t)
    have h₃ := Real.smoothTransition.le_one
      ((t-d.bottom)/(1/((m:ℝ)+2))-1)
    have h₄ := Real.smoothTransition.le_one (d.bottom+(m:ℝ)+1-t)
    rw [abs_of_nonneg (mul_nonneg h₁ h₂)]
    exact (mul_le_one₀ h₃ h₂ h₄)
  have hFmeasM (m : ℕ) : AEStronglyMeasurable
      (fun z => θm m z.2 * F z) X := by
    have hθc : Continuous (fun z : Space n × ℝ => θm m z.2) := by
      have hfirst : ContDiff ℝ (⊤ : ℕ∞) (fun z : Space n × ℝ =>
          (z.2-d.bottom)/(1/((m:ℝ)+2))-1) := by fun_prop
      have hsecond : ContDiff ℝ (⊤ : ℕ∞) (fun z : Space n × ℝ =>
          d.bottom+(m:ℝ)+1-z.2) := by fun_prop
      have hsmooth : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := by
        exact Real.smoothTransition.contDiff
      exact (hsmooth.comp hfirst).mul (hsmooth.comp hsecond) |>.continuous
    exact hθc.aestronglyMeasurable.mul hFmeas
  have hFdom (m : ℕ) : ∀ᵐ z ∂X,
      ‖θm m z.2 * F z‖ ≤ ‖F z‖ := by
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_right
      (hθbounds m z.2) (abs_nonneg (F z))
    simpa using hmul
  have hFpoint : ∀ᵐ z ∂X,
      Tendsto (fun m => θm m z.2 * F z) atTop (𝓝 (F z)) := by
    filter_upwards [] with z
    by_cases ht : d.bottom < z.2
    · have hθev := hθpoint z.2 ht
      have heq : ∀ᶠ m : ℕ in atTop, θm m z.2 = 1 := by
        simpa [θm] using hθev
      exact tendsto_const_nhds.congr' (heq.mono fun m hm => by simp [hm])
    · have hEHzero : EH z = 0 := by simp [EH, ht]
      have hFzero : F z = 0 := by simp [F, hEHzero]
      simp [hFzero]
  have hFluxTend : Tendsto (fun m => ∫ z, θm m z.2 * F z ∂X)
      atTop (𝓝 (∫ z, F z ∂X)) := by
    exact tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
      hFmeasM hFint.norm hFdom hFpoint
  have hDae : ∀ᵐ z ∂X, z.1 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae
      (d.domain.geometry.1.measurableSet.preimage measurable_fst)).2
    filter_upwards [ae_restrict_mem d.domain.geometry.1.measurableSet] with x hx
    filter_upwards with t
    exact hx
  have hVtermEq (z : Space n × ℝ) : Vterm z = V z := by
    dsimp [Vterm, V]
    apply integral_congr_ae
    filter_upwards [] with v
    have hinner : (∫ u : ℝ, E (z.1,u) * κ (v-u)) =
        ∫ u : ℝ, κ (v-u) • E (z.1,u) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp [smul_eq_mul, mul_comm]
    rw [hinner]
    simp [smul_eq_mul, mul_comm]
  have hQrestrict (m : ℕ) : X.restrict (Qm m) = volume.restrict (Qm m) := by
    dsimp [X, Qm]
    rw [← Measure.prod_restrict]
    rw [Measure.restrict_restrict d.domain.geometry.1.measurableSet, Set.inter_self]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have htimeTendTerm : Tendsto (fun m =>
      ∫ z in Qm m, E z * (deriv (θm m) z.2 * Vterm z + θm m z.2 * J z))
      atTop (𝓝 0) := by
    simpa only [Qm, Vterm, J] using htimeTend
  have htimeEq (m : ℕ) :
      (∫ z in Qm m, E z * (deriv (θm m) z.2 * Vterm z + θm m z.2 * J z)) =
      ∫ z in Qm m, E z * (deriv (θm m) z.2 * V z + θm m z.2 * J z) := by
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [hVtermEq]
  have htimeTend' : Tendsto (fun m =>
      ∫ z in Qm m, E z * (deriv (θm m) z.2 * V z + θm m z.2 * J z))
      atTop (𝓝 0) :=
    htimeTendTerm.congr' (Filter.Eventually.of_forall htimeEq)
  have hfluxSet (m : ℕ) (hm : mgeo ≤ m) :
      (∫ z in Qm m, θm m z.2 * F z) = ∫ z, θm m z.2 * F z ∂X := by
    have hmgeo := hgeom m hm
    rcases hmgeo with ⟨_, _, _, _, hθsuppm, _, _⟩
    have hQmeas : MeasurableSet (Qm m) := by
      exact d.domain.geometry.1.measurableSet.prod measurableSet_Ioo
    have hpoint : (Qm m).indicator (fun z => θm m z.2 * F z) =ᵐ[X]
        (fun z => θm m z.2 * F z) := by
      filter_upwards [hDae] with z hx
      by_cases hθz : θm m z.2 = 0
      · simp [hθz]
      · have htmem : z.2 ∈ Ioo
            (d.bottom + (1 / ((m : ℝ) + 2)) / 2)
            (d.bottom + (m : ℝ) + 2) := by
          apply hθsuppm
          exact subset_tsupport (θm m) (Function.mem_support.mpr hθz)
        have hzQ : z ∈ Qm m := ⟨hx, htmem⟩
        simp [Set.indicator, hzQ]
    calc
      _ = ∫ z in Qm m, θm m z.2 * F z ∂X := by
        rw [hQrestrict m]
      _ = ∫ z, (Qm m).indicator (fun z => θm m z.2 * F z) z ∂X :=
        (integral_indicator hQmeas).symm
      _ = ∫ z, θm m z.2 * F z ∂X := integral_congr_ae hpoint
  have hfluxInt (m : ℕ) : Integrable (fun z => θm m z.2 * F z) X := by
    have hθc : Continuous (fun z : Space n × ℝ => θm m z.2) := by
      have hfirst : ContDiff ℝ (⊤ : ℕ∞) (fun z : Space n × ℝ =>
          (z.2-d.bottom)/(1/((m:ℝ)+2))-1) := by fun_prop
      have hsecond : ContDiff ℝ (⊤ : ℕ∞) (fun z : Space n × ℝ =>
          d.bottom+(m:ℝ)+1-z.2) := by fun_prop
      have hsmooth : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
        Real.smoothTransition.contDiff
      exact (hsmooth.comp hfirst).mul (hsmooth.comp hsecond) |>.continuous
    have hprod := hFint.mul_bdd hθc.aestronglyMeasurable (by
      filter_upwards [] with z
      rw [Real.norm_eq_abs]
      exact hθbounds m z.2)
    simpa only [mul_comm] using hprod
  have htermInt (m : ℕ) (hm : m₀ ≤ m) :
      Integrable (fun z => E z *
        (deriv (θm m) z.2 * V z + θm m z.2 * J z))
        (volume.restrict (Qm m)) := by
    have htm := hm₀ m hm
    rcases htm with ⟨_, _, _, _, _, _, _, hInt, _⟩
    have hInt' : Integrable (fun z => E z *
        (deriv (θm m) z.2 * Vterm z + θm m z.2 * J z))
        (volume.restrict (Qm m)) := by
      simpa only [Qm, Vterm, J] using hInt
    exact hInt'.congr (ae_of_all _ fun z => by
      simp only [hVtermEq])
  have hfluxIntQ (m : ℕ) :
      Integrable (fun z => θm m z.2 * F z) (volume.restrict (Qm m)) := by
    rw [← hQrestrict m]
    exact (hfluxInt m).mono_measure Measure.restrict_le_self
  have hEqEventually : ∀ᶠ m : ℕ in atTop,
      (∫ z : U, V z.val ∂μ) =
        -(∫ z in Qm m, E z *
          (deriv (θm m) z.2 * V z + θm m z.2 * J z)) +
          ∫ z, θm m z.2 * F z ∂X := by
    filter_upwards [eventually_ge_atTop (max mgeo m₀)] with m hm
    have hmgeo : mgeo ≤ m := le_trans (le_max_left _ _) hm
    have hm0 : m₀ ≤ m := le_trans (le_max_right _ _) hm
    have hgeom_m := hgeom m hmgeo
    rcases hgeom_m with
      ⟨hQsubm, hKQm, hθcompactm, hθcontm, hθsuppm, hθrangem, hθplateaum⟩
    let am : ℝ := d.bottom + (1 / ((m : ℝ) + 2)) / 2
    let cm : ℝ := d.bottom + (m : ℝ) + 2
    have hba_m : d.bottom < am := by
      dsimp [am]
      have hfrac : 0 < (1 / ((m : ℝ) + 2)) / 2 := by positivity
      linarith
    have hac_m : am < cm := by
      dsimp [am, cm]
      have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hden : 0 < (m : ℝ) + 2 := by positivity
      have hden' : 1 < (m : ℝ) + 2 := by linarith
      have hfrac : 1 / ((m : ℝ) + 2) < 1 := by
        rw [div_lt_one hden]
        linarith
      have hhalf : (1 / ((m : ℝ) + 2)) / 2 < 1 := by nlinarith [hfrac]
      nlinarith
    have hpair := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_signed_pairing hn p hp d
      lo hi s T hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass
      hκsupp H f hraw hEnergy hf hprofile am cm hba_m hac_m hKQm
      (θm m) hθcontm hθcompactm hθsuppm (by
        intro z hz
        exact hθplateaum z.2 ⟨z, hz, rfl⟩)
    rcases hpair with
      ⟨ψ, α', β', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEqBundle⟩
    rcases hEqBundle with ⟨_, _, hEq⟩
    have hEq' : (∫ z : U, V z.val ∂μ) =
        ∫ z in Qm m,
          -P z * (deriv (θm m) z.2 * V z + θm m z.2 * J z) +
            θm m z.2 * inner ℝ (Equation.pFlux p (H z)) (A z) := by
      simpa only [U, Qm, V, A, J, E, P, smul_eq_mul,
        inner_smul_right] using hEq
    have hpoint : (fun z =>
        -P z * (deriv (θm m) z.2 * V z + θm m z.2 * J z) +
          θm m z.2 * inner ℝ (Equation.pFlux p (H z)) (A z)) =ᵐ[volume.restrict (Qm m)]
        (fun z =>
          -E z * (deriv (θm m) z.2 * V z + θm m z.2 * J z) +
            θm m z.2 * F z) := by
      filter_upwards [ae_restrict_mem (d.domain.geometry.1.measurableSet.prod
        measurableSet_Ioo)] with z hz
      rcases hz with ⟨hx, htlo, _⟩
      have ht : d.bottom < z.2 := by
        have hhalf : 0 < (1 / ((m : ℝ) + 2)) / 2 := by positivity
        linarith
      simp [E, ht, P, F, EH]
    have hEq'' : (∫ z : U, V z.val ∂μ) =
        -(∫ z in Qm m, E z *
          (deriv (θm m) z.2 * V z + θm m z.2 * J z)) +
          ∫ z in Qm m, θm m z.2 * F z := by
      rw [hEq', integral_congr_ae hpoint]
      calc
        _ = ∫ z in Qm m,
            (-(E z * (deriv (θm m) z.2 * V z + θm m z.2 * J z)) +
              θm m z.2 * F z) := by
          apply integral_congr_ae
          filter_upwards [] with z
          ring
        _ = (∫ z in Qm m,
              -(E z * (deriv (θm m) z.2 * V z + θm m z.2 * J z))) +
            ∫ z in Qm m, θm m z.2 * F z := by
          exact integral_add (htermInt m hm0).neg (hfluxIntQ m)
        _ = -(∫ z in Qm m,
              E z * (deriv (θm m) z.2 * V z + θm m z.2 * J z)) +
            ∫ z in Qm m, θm m z.2 * F z := by rw [integral_neg]
    rw [hfluxSet m hmgeo] at hEq''
    exact hEq''
  have hlimitR : Tendsto (fun m : ℕ =>
      -(∫ z in Qm m, E z *
        (deriv (θm m) z.2 * V z + θm m z.2 * J z)) +
        ∫ z, θm m z.2 * F z ∂X) atTop
      (𝓝 (∫ z, F z ∂X)) := by
    simpa using htimeTend'.neg.add hFluxTend
  have hseqEq : (fun m : ℕ =>
      -(∫ z in Qm m, E z *
        (deriv (θm m) z.2 * V z + θm m z.2 * J z)) +
        ∫ z, θm m z.2 * F z ∂X) =ᶠ[atTop]
      (fun _ : ℕ => ∫ z : U, V z.val ∂μ) := by
    filter_upwards [hEqEventually] with m hm
    exact hm.symm
  have hconstant : Tendsto (fun _ : ℕ => ∫ z : U, V z.val ∂μ) atTop
      (𝓝 (∫ z, F z ∂X)) := hlimitR.congr' hseqEq
  have hUrestrict : X.restrict U = volume.restrict U := by
    dsimp [X, U, GeneralReference.continuation]
    rw [← Measure.prod_restrict]
    rw [Measure.restrict_restrict d.domain.geometry.1.measurableSet, Set.inter_self]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hUmeas : MeasurableSet U := by
    exact d.domain.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
  have hFOnU : (U.indicator (fun z =>
      inner ℝ (Equation.pFlux p (H z)) (A z))) =ᵐ[X] F := by
    filter_upwards [hDae] with z hx
    by_cases ht : d.bottom < z.2
    · have hzU : z ∈ U := by exact ⟨hx, ht⟩
      rw [Set.indicator_of_mem hzU]
      simp [F, EH, ht]
    · have hznot : z ∉ U := by
        intro hz
        exact ht hz.2
      simp [Set.indicator, hznot, F, EH, ht]
  have hfluxIdent : (∫ z, F z ∂X) =
      ∫ z in U, inner ℝ (Equation.pFlux p (H z)) (A z) := by
    calc
      _ = ∫ z, U.indicator (fun z =>
          inner ℝ (Equation.pFlux p (H z)) (A z)) z ∂X := integral_congr_ae hFOnU.symm
      _ = ∫ z in U, inner ℝ (Equation.pFlux p (H z)) (A z) ∂X :=
        integral_indicator hUmeas
      _ = ∫ z in U, inner ℝ (Equation.pFlux p (H z)) (A z) := by
        rw [hUrestrict]
  have hlimit : (∫ z : U, V z.val ∂μ) = ∫ z, F z ∂X :=
    tendsto_nhds_unique tendsto_const_nhds hconstant
  exact hlimit.trans hfluxIdent

private theorem symmetric_width_family_limit {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)))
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
    (κ : ℝ → ℝ → ℝ)
    (hκ : ∀ ε, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (κ ε))
    (hcκ : ∀ ε, 0 < ε → HasCompactSupport (κ ε))
    (hκeven : ∀ ε, 0 < ε → ∀ t, κ ε (-t) = κ ε t)
    (hκnonneg : ∀ ε, 0 < ε → ∀ t, 0 ≤ κ ε t)
    (hκmass : ∀ ε, 0 < ε → ∫ t, κ ε t = 1)
    (hκsupp : ∀ ε, 0 < ε → tsupport (κ ε) ⊆ Ioo (-ε) ε) :
    let U := GeneralReference.continuation d.domain d.bottom
    let E : Space n × ℝ → ℝ := fun z =>
      if d.bottom < z.2 then PParabolic.GeneralReference.compactBalayageToReal p d z else 0
    let EH : Space n × ℝ → HilbertVec n := fun z =>
      if d.bottom < z.2 then H z else 0
    let V : ℝ → Space n × ℝ → ℝ := fun ε z =>
      ∫ v : ℝ, κ ε (z.2-v) • (∫ u : ℝ, κ ε (v-u) • E (z.1,u))
    let A : ℝ → Space n × ℝ → HilbertVec n := fun ε z =>
      ∫ v : ℝ, κ ε (z.2-v) • (∫ u : ℝ, κ ε (v-u) • EH (z.1,u))
    let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
    Tendsto (fun ε => eLpNorm (fun z => A ε z - H z) p.q
      (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun ε => ∫ z : U, V ε z.val ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in U, ‖H z‖ ^ p.val)) := by
  classical
  dsimp only
  let U := GeneralReference.continuation d.domain d.bottom
  let D := d.domain.carrier
  let P := PParabolic.GeneralReference.compactBalayageToReal p d
  let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let EH : Space n × ℝ → HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let X : Measure (Space n × ℝ) := (volume.restrict D).prod volume
  let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
  let V : ℝ → Space n × ℝ → ℝ := fun ε z =>
    ∫ v : ℝ, κ ε (z.2-v) • (∫ u : ℝ, κ ε (v-u) • E (z.1,u))
  let A : ℝ → Space n × ℝ → HilbertVec n := fun ε z =>
    ∫ v : ℝ, κ ε (z.2-v) • (∫ u : ℝ, κ ε (v-u) • EH (z.1,u))
  let Eclass := FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := d.domain.geometry.1)
    (hb := d.domain.geometry.2.2.1)
  let w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 :=
    fun t => Eclass (f t)
  have hw : MemLp w p.q (volume.restrict (Ioi d.bottom)) := by
    have hwall : MemLp w p.q volume := by
      change MemLp (fun t => Eclass (f t)) p.q volume
      exact Eclass.toContinuousLinearMap.comp_memLp' hf
    exact hwall.mono_measure Measure.restrict_le_self
  have hwval : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => P (x,t) := by
    filter_upwards [hprofile] with t ht
    rcases ht with ⟨hval, _⟩
    simpa only [w, Eclass, FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_apply,
      FunctionSpaces.DirichletSpace.scalarLp, FunctionSpaces.DirichletSpace.toClass] using hval
  have hrawD : IsWeakSupersolutionWith p (D ×ˢ Ioi d.bottom) P H := by
    simpa [U, GeneralReference.continuation, P] using hraw
  have hEnergyD : Integrable (fun z => ‖H z‖ ^ p.val)
      (volume.restrict (D ×ˢ Ioi d.bottom)) := by
    simpa [U, GeneralReference.continuation] using hEnergy
  have hLpOne := PParabolic.FunctionSpaces.Evolution.memLp_symmetric_kernel_profile p
    d.domain.geometry.1 d.bottom P H hrawD hEnergyD w hw hwval
    (κ 1) (hκ 1 one_pos) (hcκ 1 one_pos)
    (hκnonneg 1 one_pos) (hκmass 1 one_pos)
  have hEHmem : MemLp EH p.q X := by
    simpa [EH, X, D, FunctionSpaces.spatialMeasure] using hLpOne.2.1
  have hKernelSupport (ε : ℝ) (hε : 0 < ε) (t : ℝ)
      (ht : κ ε t ≠ 0) : |t| ≤ ε := by
    apply (abs_lt.mpr ?_).le
    exact hκsupp ε hε (subset_tsupport (κ ε) (Function.mem_support.mpr ht))
  have hstrongRaw :=
    PParabolic.Capacity.Internal.Necessity.double_time_convolution_strong_right
      p EH hEHmem κ
      (fun ε hε => (hκ ε hε).continuous)
      (fun ε hε => hcκ ε hε)
      (fun ε hε t => hκnonneg ε hε t)
      (fun ε hε => hκmass ε hε)
      hKernelSupport
  have hstrongX : Tendsto (fun ε => eLpNorm (fun z => A ε z - EH z) p.q X)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply hstrongRaw.congr'
    filter_upwards [] with ε
    exact eLpNorm_congr_ae (ae_of_all X fun z => by
      have hshift := congrFun
        (PParabolic.Capacity.Internal.Necessity.double_time_convolution_literal_shift
          (κ ε) EH) z
      simpa [A] using hshift.symm)
  have hUrestrict : X.restrict U = volume.restrict U := by
    dsimp [X, U, GeneralReference.continuation]
    rw [← Measure.prod_restrict]
    rw [Measure.restrict_restrict d.domain.geometry.1.measurableSet, Set.inter_self]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hUmeas : MeasurableSet U := by
    exact d.domain.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
  have hUle : volume.restrict U ≤ X := by
    rw [← hUrestrict]
    exact Measure.restrict_le_self
  have hstrongU : Tendsto (fun ε => eLpNorm (fun z => A ε z - H z) p.q
      (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstrongX
      (fun _ => zero_le)
    intro ε
    have hcongr : (fun z => A ε z - H z) =ᵐ[volume.restrict U]
        (fun z => A ε z - EH z) := by
      filter_upwards [ae_restrict_mem hUmeas] with z hz
      have hz' : z ∈ D ×ˢ Ioi d.bottom := by
        simpa [U, GeneralReference.continuation] using hz
      rcases hz' with ⟨_, ht⟩
      change d.bottom < z.2 at ht
      have hEH : EH z = H z := by simp [EH, ht]
      rw [hEH]
    change eLpNorm (fun z => A ε z - H z) p.q (volume.restrict U) ≤
      eLpNorm (fun z => A ε z - EH z) p.q X
    rw [eLpNorm_congr_ae hcongr]
    exact eLpNorm_mono_measure _ hUle
  have hHmemU : MemLp H p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hraw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hFluxmem : MemLp (fun z => Equation.pFlux p (H z)) p.dual.q
      (volume.restrict U) := Equation.Internal.memLp_pFlux p hHmemU
  have hAmemU (ε : ℝ) (hε : 0 < ε) :
      MemLp (A ε) p.q (volume.restrict U) := by
    have hLpε := PParabolic.FunctionSpaces.Evolution.memLp_symmetric_kernel_profile p
      d.domain.geometry.1 d.bottom P H hrawD hEnergyD w hw hwval
      (κ ε) (hκ ε hε) (hcκ ε hε)
      (hκnonneg ε hε) (hκmass ε hε)
    have hA_X : MemLp (A ε) p.q X := by
      simpa [A, EH, X, D, FunctionSpaces.spatialMeasure] using hLpε.2.2.2.2.2
    rw [← hUrestrict]
    exact hA_X.mono_measure Measure.restrict_le_self
  have hmemEventual : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      MemLp (fun z => Equation.pFlux p (H z)) p.dual.q (volume.restrict U) ∧
      MemLp (A ε) p.q (volume.restrict U) := by
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := by
      change ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε ∈ Ioi (0:ℝ)
      exact self_mem_nhdsWithin
    filter_upwards [hpos] with ε hε
    exact ⟨hFluxmem, hAmemU ε hε⟩
  have hzeroFlux : Tendsto (fun ε : ℝ => eLpNorm
      (fun z => Equation.pFlux p (H z) - Equation.pFlux p (H z)) p.dual.q
      (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hzero : (fun z => Equation.pFlux p (H z) - Equation.pFlux p (H z)) =
        (0 : Space n × ℝ → HilbertVec n) := by
      funext z
      simp
    rw [hzero, eLpNorm_zero]
    exact tendsto_const_nhds
  have hpairLimit :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
      p hFluxmem hHmemU hmemEventual hzeroFlux hstrongU
  have hpairEnergy : (∫ z in U,
      inner ℝ (Equation.pFlux p (H z)) (H z)) = ∫ z in U, ‖H z‖ ^ p.val := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hUmeas] with z _
    rw [real_inner_comm, Equation.Internal.inner_self_pFlux]
  have hpairEnergyLimit : Tendsto (fun ε =>
      ∫ z in U, inner ℝ (Equation.pFlux p (H z)) (A ε z))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, ‖H z‖ ^ p.val)) := by
    simpa only [hpairEnergy] using hpairLimit
  have hsourceLimit : Tendsto (fun ε => ∫ z : U, V ε z.val ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, ‖H z‖ ^ p.val)) := by
    apply hpairEnergyLimit.congr'
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := by
      change ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε ∈ Ioi (0:ℝ)
      exact self_mem_nhdsWithin
    filter_upwards [hpos] with ε hε
    exact (PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_fixed_width_identity hn p hp d lo hi s T
      hInterior hst hK ε hε (κ ε) (hκ ε hε) (hcκ ε hε)
      (hκeven ε hε) (hκnonneg ε hε) (hκmass ε hε) (hκsupp ε hε)
      H f hraw hEnergy hf hprofile).symm
  refine ⟨?_, ?_⟩
  · exact hstrongU
  · exact hsourceLimit

/-- And 222--223:
the exact full finite-slab conclusion supplied by the signed-pairing
helper, with its prescribed cutoff and the shared potential witnesses. -/
abbrev symmetricTestAdmissibilitySlabOutput {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (κ : ℝ → ℝ)
    (H : Space n × ℝ → HilbertVec n) (a c : ℝ) (θ : ℝ → ℝ) : Prop :=
    let D := d.domain.carrier
    let U := GeneralReference.continuation d.domain d.bottom
    let Q := D ×ˢ Ioo a c
    let K_U : Set U := Subtype.val ⁻¹' d.compactSet
    let P := PParabolic.GeneralReference.compactBalayageToReal p d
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
    (∀ t : ℝ, ∃ W : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
      ((W.val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => V_k (x,t)) ∧
      ((W.val.snd : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => A_k (x,t)) ∧
      FunctionSpaces.HasWeakGradientOn D (fun x => V_k (x,t))
        (fun x i => (A_k (x,t)) i)) ∧
    MemLp F_θ p.q (volume.restrict Q) ∧
    MemLp G_θ p.q (volume.restrict Q) ∧
    MemLp L_θ 2 (volume.restrict Q) ∧
    MemLp L_θ p.q (volume.restrict Q) ∧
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
        TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
          (fun z : U => V_k z.val) atTop K_U ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        μ.support ⊆ K_U ∧ μ univ < ⊤ ∧
        Integrable (fun z : U => V_k z.val) μ ∧
        (∀ φ : Analysis.smoothTestSubmodule U,
          Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val)
            (volume.restrict U) ∧
          Integrable (fun z : U => φ.val z.val) μ ∧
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
            inner ℝ (Equation.pFlux p (H z)) (G_θ z)

private theorem symmetric_slab_assembly {n N : ℕ}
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
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetricTestAdmissibilitySlabOutput hn p hp d κ H a c θ := by
  classical
  dsimp only [PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetricTestAdmissibilitySlabOutput]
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
  have hcut := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_cutoff_profile hn p hp d lo hi s T
    hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp
    H f hraw hEnergy hf hprofile a c hba hac hKQ θ hθ hcθ hsθ
  dsimp only at hcut
  rcases hcut with
    ⟨_hEmem, _hEHmem, _hVmem, _hAmem, hSlices, _hVbounds, _hJbounds,
      _hFcont, _hLcont, hFmem, hGmem, hL2, hLp, _hderiv, _hsupport⟩
  have hsigned := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_signed_pairing hn p hp d lo hi s T
    hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp
    H f hraw hEnergy hf hprofile a c hba hac hKQ θ hθ hcθ hsθ hθone
  dsimp only at hsigned
  rcases hsigned with
    ⟨ψ, α', β', hα, hαβ, hβ, hsupport, htimeMem, hgradMem,
      hValConv, hGradConv, hTimeConv, hUniform, hμloc, hμreg, hμsupport,
      hμfinite, hVint, hAll, hUnique, hsourceConv, hweakConv, heq⟩
  have hFV : EqOn (fun z : U => F_θ z.val) (fun z => V_k z.val) K_U := by
    intro z hz
    simp [F_θ, hθone z.val hz]
  have hsubuniform : TendstoUniformlyOn
      (fun j (z : U) => (ψ j).val z.val) (fun z : U => V_k z.val) atTop K_U := by
    have hKuniform := hUniform d.compactSet d.isCompact hKQ
    rw [Metric.tendstoUniformlyOn_iff] at hKuniform ⊢
    intro δ hδ
    filter_upwards [hKuniform δ hδ] with j hj
    intro z hz
    have hj' : dist (θ z.val.2 * V_k z.val) ((ψ j).val z.val) < δ := by
      change dist
        (θ z.val.2 * ∫ v : ℝ, κ (z.val.2-v) •
          (∫ u : ℝ, κ (v-u) •
            if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p d (z.val.1,u) else 0))
        ((ψ j).val z.val) < δ
      exact hj z.val hz
    have hv : θ z.val.2 * V_k z.val = V_k z.val := by
      rw [hθone z.val hz]
      simp
    rw [← hv]
    exact hj'
  have hAll' : ∀ φ : Analysis.smoothTestSubmodule U,
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val)
        (volume.restrict U) ∧
      Integrable (fun z : U => φ.val z.val) μ ∧
      (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) =
        ∫ z : U, φ.val z.val ∂μ := by
    intro φ
    rcases hAll φ with ⟨hweakInt, hidentity⟩
    exact ⟨hweakInt,
      @_root_.PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
        n U μ hμloc φ,
      hidentity⟩
  refine ⟨hSlices, hFmem, hGmem, hL2, hLp, ?_⟩
  exact ⟨ψ, α', β', hα, hαβ, hβ, hsupport, htimeMem, hgradMem,
    hValConv, hGradConv, hTimeConv, hUniform, hsubuniform, hμloc,
    hμreg, hμsupport, hμfinite, hVint, hAll', hUnique, hsourceConv,
    hweakConv, heq⟩

/-- And 222--223:
fixes one actual potential profile before all kernel and slab choices. It
assembles the prescribed-cutoff signed-test conclusion and its compact-cutoff
corollary, the full-ray identity at every admissible width, and the strong
width-family convergence to the same energy profile. -/
theorem symmetric_test_admissibility {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))) :
    ∃ H : Space n × ℝ → HilbertVec n,
      ∃ f : ℝ → FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
        d.domain.geometry.2.2.1,
        (IsWeakSupersolutionWith p
          (GeneralReference.continuation d.domain d.bottom)
          (PParabolic.GeneralReference.compactBalayageToReal p d) H ∧
        Integrable (fun z => ‖H z‖ ^ p.val)
          (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
        MemLp f p.q volume ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          (((f t).scalarLp : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier]
              fun x => PParabolic.GeneralReference.compactBalayageToReal p d (x,t)) ∧
          ((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier] fun x => H (x,t))) ∧
        let U := GeneralReference.continuation d.domain d.bottom
        let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
        (∀ (ε : ℝ) (_hε : 0 < ε) (κ : ℝ → ℝ) (_hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
          (_hcκ : HasCompactSupport κ) (_hκeven : ∀ t, κ (-t) = κ t)
          (_hκnonneg : ∀ t, 0 ≤ κ t) (_hκmass : ∫ t, κ t = 1)
          (_hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
          (a c : ℝ) (_hba : d.bottom < a) (_hac : a < c)
          (_hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c)
          (θ : ℝ → ℝ) (_hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
          (_hcθ : HasCompactSupport θ) (_hsθ : tsupport θ ⊆ Ioo a c)
          (_hθone : ∀ z ∈ d.compactSet, θ z.2 = 1),
        PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetricTestAdmissibilitySlabOutput hn p hp d κ H a c θ) ∧
        (∀ (ε : ℝ) (_hε : 0 < ε) (κ : ℝ → ℝ) (_hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
          (_hcκ : HasCompactSupport κ) (_hκeven : ∀ t, κ (-t) = κ t)
          (_hκnonneg : ∀ t, 0 ≤ κ t) (_hκmass : ∫ t, κ t = 1)
          (_hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
          (a c : ℝ) (_hba : d.bottom < a) (_hac : a < c)
          (_hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c),
          ∃ θ : ℝ → ℝ, ∃ _hθ : ContDiff ℝ (⊤ : ℕ∞) θ,
            ∃ _hcθ : HasCompactSupport θ, ∃ _hsθ : tsupport θ ⊆ Ioo a c,
              ∃ _hθone : ∀ z ∈ d.compactSet, θ z.2 = 1,
              PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetricTestAdmissibilitySlabOutput hn p hp d κ H a c θ) ∧
        (∀ (ε : ℝ) (_hε : 0 < ε) (κ : ℝ → ℝ) (_hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
          (_hcκ : HasCompactSupport κ) (_hκeven : ∀ t, κ (-t) = κ t)
          (_hκnonneg : ∀ t, 0 ≤ κ t) (_hκmass : ∫ t, κ t = 1)
          (_hκsupp : tsupport κ ⊆ Ioo (-ε) ε),
          let P : (a : Space n × ℝ) → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
          let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
          let EH : Space n × ℝ → HilbertVec n := fun z =>
            if d.bottom < z.2 then H z else 0
          let V : Space n × ℝ → ℝ := fun z =>
            ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E (z.1,u))
          let A : Space n × ℝ → HilbertVec n := fun z =>
            ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • EH (z.1,u))
          (∫ z : U, V z.val ∂μ) =
            ∫ z in U, inner ℝ (Equation.pFlux p (H z)) (A z)) ∧
        (∀ (κ : ℝ → ℝ → ℝ)
          (_hκ : ∀ ε, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (κ ε))
          (_hcκ : ∀ ε, 0 < ε → HasCompactSupport (κ ε))
          (_hκeven : ∀ ε, 0 < ε → ∀ t, κ ε (-t) = κ ε t)
          (_hκnonneg : ∀ ε, 0 < ε → ∀ t, 0 ≤ κ ε t)
          (_hκmass : ∀ ε, 0 < ε → ∫ t, κ ε t = 1)
          (_hκsupp : ∀ ε, 0 < ε → tsupport (κ ε) ⊆ Ioo (-ε) ε),
          let EH : Space n × ℝ → HilbertVec n := fun z =>
            if d.bottom < z.2 then H z else 0
          let V : ℝ → Space n × ℝ → ℝ := fun ε z =>
            ∫ v : ℝ, κ ε (z.2-v) •
              (∫ u : ℝ, κ ε (v-u) •
                if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p d (z.1,u) else 0)
          let A : ℝ → Space n × ℝ → HilbertVec n := fun ε z =>
            ∫ v : ℝ, κ ε (z.2-v) • (∫ u : ℝ, κ ε (v-u) • EH (z.1,u))
          Tendsto (fun ε => eLpNorm (fun z => A ε z - H z) p.q
            (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
          Tendsto (fun ε => ∫ z : U, V ε z.val ∂μ) (𝓝[>] (0:ℝ))
            (𝓝 (∫ z in U, ‖H z‖ ^ p.val))) := by
  classical
  obtain ⟨H, f, hraw, hEnergy, hf, hprofile⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_actual_fixed_profile hn p hp d
  let U := GeneralReference.continuation d.domain d.bottom
  let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
  refine ⟨H, f, ⟨hraw, hEnergy, hf, hprofile⟩, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp a c hba hac hKQ
      θ hθ hcθ hsθ hθone
    exact PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_slab_assembly hn p hp d lo hi s T
      hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp
      H f hraw hEnergy hf hprofile a c hba hac hKQ θ hθ hcθ hsθ hθone
  · intro ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp a c hba hac hKQ
    have hKcompact : IsCompact (Prod.snd '' d.compactSet) :=
      d.isCompact.image continuous_snd
    have hKproj : Prod.snd '' d.compactSet ⊆ Ioo a c := by
      rintro t ⟨z, hz, rfl⟩
      exact (hKQ hz).2
    obtain ⟨θ, hθ, hcθ, hsθ, _hθ01, hθnear⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
        hKcompact isOpen_Ioo hKproj
    have hθone : ∀ z ∈ d.compactSet, θ z.2 = 1 := by
      intro z hz
      exact hθnear.self_of_nhdsSet z.2 ⟨z, hz, rfl⟩
    refine ⟨θ, hθ, hcθ, hsθ, hθone, ?_⟩
    exact PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_slab_assembly hn p hp d lo hi s T
      hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp
      H f hraw hEnergy hf hprofile a c hba hac hKQ θ hθ hcθ hsθ hθone
  · intro ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp
    exact PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_fixed_width_identity hn p hp d lo hi s T
      hInterior hst hK ε hε κ hκ hcκ hκeven hκnonneg hκmass hκsupp
      H f hraw hEnergy hf hprofile
  · intro κ hκ hcκ hκeven hκnonneg hκmass hκsupp
    exact PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_width_family_limit hn p hp d lo hi s T
      hInterior hst hK H f hraw hEnergy hf hprofile κ hκ hcκ hκeven
      hκnonneg hκmass hκsupp

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
