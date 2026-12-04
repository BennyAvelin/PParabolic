/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.Obstacle.Penalty.InactiveHomogeneous
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.BelowEnvelope
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.DiniBoundaryLimit
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.GlobalEnergy
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimit
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.ForcedBarrierComparison
public import PParabolic.Obstacle.Penalty.RawEquation
public import PParabolic.Regularity.Continuity.ForcedInterior
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.ForcedLateralContinuity
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.MonotoneLimit
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.RieszMeasureLimit
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.SharpCapacity
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.TotalMassLimit
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

private theorem c_provider_lintegral_grad_eq {n : ℕ} (p : PParabolic.Exponent)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Ω : Set (PParabolic.Space n × ℝ))
    (hG : Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict Ω)) :
    (∫⁻ z, ‖G z‖ₑ ^ p.val ∂volume.restrict Ω) =
      ENNReal.ofReal (∫ z in Ω, ‖G z‖ ^ p.val) := by
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict Ω := by
      apply lintegral_congr_ae
      filter_upwards with z
      rw [show ‖G z‖ₑ = ENNReal.ofReal ‖G z‖ by simp]
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt p.pos)
    _ = ENNReal.ofReal (∫ z in Ω, ‖G z‖ ^ p.val) :=
      (ofReal_integral_eq_lintegral_ofReal hG
        (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _)).symm

private theorem c_provider_forced_global_equation {n : ℕ} (p : PParabolic.Exponent)
    (D : ReferenceDomain n) (b : ℝ)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : ∀ T : ℝ, b < T →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
        D.carrier b T u f G)
    (φ : PParabolic.Analysis.smoothTestSubmodule (continuation D b)) :
    (∫ z in continuation D b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      ∫ z in continuation D b, f z * φ.val z := by
  let Ω := continuation D b
  have htimeUpper : BddAbove (Prod.snd '' tsupport φ.val) :=
    IsCompact.bddAbove_image φ.property.2.1 continuous_snd.continuousOn
  obtain ⟨B, hB⟩ := htimeUpper
  let T := max (b + 1) (B + 1)
  have hbT : b < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hφT : tsupport φ.val ⊆
      PParabolic.spaceTimeCylinder D.carrier b T := by
    intro z hz
    have hzΩ := φ.property.2.2 hz
    have hzB : z.2 ≤ B := hB ⟨z, hz, rfl⟩
    exact ⟨hzΩ.1, hzΩ.2,
      lt_of_le_of_lt hzB (lt_of_lt_of_le (by linarith) (le_max_right _ _))⟩
  let φT : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hφT⟩
  have heq := hraw T hbT φT
  have hsourceT :
      (∫ z, f z * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        D.carrier b T) =
        ∫ z, f z * φ.val z ∂(volume.prod volume) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hφT hm)), mul_zero]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral
    p u G hφT, hsourceT] at heq
  have hweakΩ :
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hm => hz (φ.property.2.2 hm)))
  have hsourceΩ : (∫ z in Ω, f z * φ.val z) = ∫ z, f z * φ.val z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hm => hz (φ.property.2.2 hm))))
  rw [hweakΩ, hsourceΩ]
  exact heq

private theorem c_provider_zero_initial_average {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b b₀ : ℝ) (hb₀ : b < b₀)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hstrip : ∀ z, z ∈ D ×ˢ Ioo b b₀ → u z = 0) :
    Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ b + δ < b₀ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < b₀ - b by linarith)] with δ hδ
    rcases hδ with ⟨hδpos, hδtop⟩
    exact ⟨hδpos, by linarith⟩
  have heq : (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2)) =ᶠ[
        𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [hsmall] with δ hδ
    have houter : ∫⁻ t in Ioo b (b + δ),
        ∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      have hzt : (x,t) ∈ D ×ˢ Ioo b b₀ := ⟨hx, ht.1, by linarith [ht.2, hδ.2]⟩
      simp [hstrip (x,t) hzt]
    simp [houter]
  exact (tendsto_congr' heq).2 tendsto_const_nhds

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- The lemma on bounded penalizations applies to the same general-domain penalty family for p > 2. The index j denotes the positive integer N = j + 1. -/
theorem exists_penalty_family_degenerate
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hsψ : tsupport ψ.function ⊆ PParabolic.GeneralReference.cylinder Q) (hψa : ∀ z, ψ.function z ≤ a) :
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
      (∀ j, PParabolic.GeneralReference.HasZeroReferenceValues p Q.domain Q.bottom (u j)) ∧
      (∀ j, ∀ z ∈ Ω, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      ContinuousOn U (closure D ×ˢ Ici Q.bottom) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p Q.domain Q.bottom U ∧
      (∀ (z : Space n × ℝ) (hz : z ∈ Ω),
        (U z : EReal) = PParabolic.GeneralReference.balayage p Q.domain Q.bottom ψ ⟨z, hz⟩) ∧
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
        let d : PParabolic.GeneralReference.CapacityDatum n :=
          { toReferenceCylinder := Q, height := a, compactSet := tsupport ψ.function,
            height_pos := ha', isCompact := ψ.compactSupport, subset := hsψ }
        ∀ j, M j ≤ (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal ∧
          (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤
            ENNReal.ofReal (a*(PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal)) := by
  classical
  let D := Q.domain.carrier
  let Ω := PParabolic.GeneralReference.continuation Q.domain Q.bottom
  have hψm : Measurable ψ.function := hψ.measurable
  have hψbounds : ∀ z, 0 ≤ ψ.function z ∧ ψ.function z ≤ a :=
    fun z => ⟨ψ.nonneg z, hψa z⟩
  have hψsupport : tsupport ψ.function ⊆ D ×ˢ Ioi Q.bottom := by
    simpa only [PParabolic.GeneralReference.continuation] using ψ.support_subset
  obtain ⟨hpE, paths, u₀, G, f₀, M₀, B, hbase⟩ :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.energy_global hn p (Or.inr hp) Q.domain
      Q.bottom a ha ψ.function hψm hψbounds ψ.compactSupport hψsupport
  rcases hbase with
    ⟨hsolve, huniq, hcompat, hsections, huMeas, huBounds, hGcoh, henergyOn,
      houtside, hfdef, hMdef, hfprops, _hMnonneg, hBbounds, hMbound, _hcutoff,
      hstripData, hglobal⟩
  have hBnonneg := hBbounds
  obtain ⟨b₀, hb₀, hstrip⟩ := hstripData
  have hzeroRaw (j : ℕ) :
      PParabolic.GeneralReference.HasZeroReferenceValues p Q.domain Q.bottom (u₀ j) := by
    rcases hglobal j with ⟨_, _, _, _, _, hz⟩
    exact hz
  let fRaw : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u₀ j z) 0
  have hsolveBarrierInput :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.forced_barrier_comparison hn p (Or.inr hp)
      Q.domain Q.bottom a ha ψ.function hψm hψbounds ψ.compactSupport hψsupport
  obtain ⟨hpB, pathsB, uB, _GB, hbar⟩ := hsolveBarrierInput
  rcases hbar with
    ⟨hbarSolve, _hbarClip, _hbarUniq, _hbarCompat, hbarSections, _hbarMeas,
      _hbarBounds, _hbarGrad, _hbarEnergy, _hbarOutside, _hbarStrip, hcapData⟩
  obtain ⟨cap, capRep, hcapProps, hcapBoundB⟩ := hcapData
  have hpEq : hpB = hpE := Subsingleton.elim _ _
  have hpathB (j : ℕ) (T : ℝ) (hT : Q.bottom < T) :
      pathsB j T hT = paths j T hT := by
    apply huniq j T hT (pathsB j T hT)
    simpa only [hpEq] using hbarSolve j T hT
  have hcapBound (j : ℕ) (T : ℝ) (hT : Q.bottom < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q.bottom T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ u₀ j (x, t.val) ∧ u₀ j (x, t.val) ≤ capRep j x := by
    filter_upwards [hsections j T hT, hbarSections j T hT,
      hcapBoundB j T hT] with t hu hB hcap
    filter_upwards [hu, hB, hcap] with x hu hB hcap
    have hpath : (pathsB j T hT).interior t x = (paths j T hT).interior t x := by
      rw [hpathB j T hT]
    refine ⟨?_, ?_⟩
    · rw [hu, ← hpath, ← hB]
      exact hcap.1
    · exact hu ▸ hpath.symm ▸ hB.symm ▸ hcap.2
  obtain ⟨V, hVcont, hVae, hVbounds, hVorder⟩ :=
    PParabolic.Regularity.exists_continuous_representative_of_penalty_forced_raw hn p (Or.inr hp) hp
      Q.domain Q.bottom a ha ψ.function hψm hψ hψbounds ψ.compactSupport hψsupport
      hpE paths u₀ G huniq huBounds hsections henergyOn
  obtain ⟨hVrepProps, W, hWvalue, hWcont, hWsections, hWfront, hWbottom⟩ :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.forced_lateral_continuity hn p (Or.inr hp) hp
      Q.domain Q.bottom a ha ψ.function hψm hψ hψbounds ψ.compactSupport hψsupport
      hpE paths u₀ G hsolve huniq hcompat hsections huMeas huBounds hGcoh henergyOn
      houtside b₀ hb₀ hstrip cap capRep hcapProps hcapBound V hVcont hVae
      hVbounds hVorder
  have hbelowData :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.below_envelope hn p hp Q.domain Q.bottom a ha ψ
      hψm hψ hψbounds hpE paths u₀ G huniq huMeas huBounds hsections hGcoh
      henergyOn V hVcont hVae hVbounds W hWvalue hWcont hWfront hWbottom
  have hVsuper : ∀ j, PParabolic.IsSuperparabolic p (D ×ˢ Ioi Q.bottom)
      (fun z => (V j z : EReal)) := fun j => (hbelowData j).1
  have hbelow : ∀ j (z : PParabolic.GeneralReference.continuation Q.domain Q.bottom),
      (V j z.val : EReal) ≤
        PParabolic.GeneralReference.balayage p Q.domain Q.bottom ψ z :=
    fun j z => (hbelowData j).2.2.2 z
  obtain ⟨U₀, hUeqSup, hmonotone⟩ :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.monotone_limit hn p hp (Q.domain) Q.bottom a ha
      V hVsuper hVcont hVbounds hVorder
  have hzeroStripRep : ∀ j z, z ∈ D ×ˢ Ioo Q.bottom b₀ → V j z = 0 := by
    intro j z hz
    let C : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo Q.bottom b₀
    have hCopen : IsOpen C := Q.domain.geometry.1.prod isOpen_Ioo
    have hCΩ : C ⊆ D ×ˢ Ioi Q.bottom := fun _ hz => ⟨hz.1, hz.2.1⟩
    have hVaeC : V j =ᵐ[volume.restrict C] u₀ j :=
      ae_restrict_of_ae_restrict_of_subset hCΩ (hVae j)
    have hzeroAE : V j =ᵐ[volume.restrict C] fun _ => 0 := by
      filter_upwards [hVaeC, hstrip j] with y hy hu
      rw [hy, hu]
    have hzero := Measure.eqOn_open_of_ae_eq hzeroAE hCopen
      ((hVcont j).mono hCΩ) continuousOn_const
    exact hzero hz
  have henergyBound (j : ℕ) (T : ℝ) (hT : Q.bottom < T) :
      (∫ z in D ×ˢ Ioo Q.bottom T, ‖G j z‖ ^ p.val) ≤ a * B := by
    rcases hglobal j with ⟨hGint, _hGM, hGB, _, _, _⟩
    have hsubset : D ×ˢ Ioo Q.bottom T ⊆ D ×ˢ Ioi Q.bottom :=
      fun _ hz => ⟨hz.1, hz.2.1⟩
    have hmeasure : volume.restrict (D ×ˢ Ioo Q.bottom T) ≤
        volume.restrict (D ×ˢ Ioi Q.bottom) := Measure.restrict_mono hsubset le_rfl
    have hnonneg : 0 ≤ᵐ[volume.restrict (D ×ˢ Ioi Q.bottom)]
        fun z => ‖G j z‖ ^ p.val :=
      ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _
    exact (integral_mono_measure hmeasure hnonneg hGint).trans hGB
  let E : ℝ := a * B
  obtain ⟨C, _hCnonneg, hdata⟩ :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.finite_horizon_profile_limit hn p Q.domain
      Q.bottom a E ha V U₀ u₀ G
      hmonotone.2.2.2.1 hmonotone.2.2.2.2 huBounds hVae
      hzeroRaw henergyOn henergyBound
  have hsource (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ z in Ω,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val z) =
      ∫ z in Ω, fRaw j z * φ.val z := by
    apply c_provider_forced_global_equation p Q.domain Q.bottom (u₀ j)
      (fRaw j) (G j) ?_ φ
    intro T hT
    exact PParabolic.Obstacle.Penalty.isRawForcedWeakSolution_of_penalty hn p hp Q.domain
      Q.bottom a ha ψ.function hψm hψ hψbounds ψ.compactSupport hψsupport hpE paths
      u₀ G huniq huBounds hsections henergyOn j T hT
  have hInactiveOpen : IsOpen
      {z | z ∈ Ω ∧ ψ.function z < U₀ z} := by
    rw [isOpen_iff_eventually]
    intro z hz
    obtain ⟨c, hψc, hcU⟩ := exists_between hz.2
    have hcUE : (c : EReal) < (U₀ z : EReal) :=
      EReal.coe_lt_coe_iff.mpr hcU
    have hUevent : ∀ᶠ y in 𝓝[Ω] z, (c : EReal) < (U₀ y : EReal) :=
      (hmonotone.1 z hz.1) (c : EReal) hcUE
    have hΩevent : ∀ᶠ y in 𝓝 z, y ∈ Ω :=
      (Q.domain.geometry.1.prod isOpen_Ioi).mem_nhds hz.1
    have hψevent : ∀ᶠ y in 𝓝 z, ψ.function y < c :=
      hψ.continuousAt.eventually (Iio_mem_nhds hψc)
    have hUevent' : ∀ᶠ y in 𝓝 z, (c : EReal) < (U₀ y : EReal) := by
      have hfilter : 𝓝[Ω] z = 𝓝 z := nhdsWithin_eq_nhds.2 hΩevent
      rw [hfilter] at hUevent
      exact hUevent
    filter_upwards [hΩevent, hψevent, hUevent'] with y hyΩ hyψ hyU
    exact ⟨hyΩ, lt_trans hyψ (EReal.coe_lt_coe_iff.mp hyU)⟩
  have hTail : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
      K ⊆ {z | z ∈ Ω ∧ ψ.function z < U₀ z} →
      ∃ N₀ : ℕ,
        (∀ j, N₀ ≤ j → ∀ z ∈ K, ψ.function z < V j z) ∧
        (∀ j, N₀ ≤ j → fRaw j =ᵐ[volume.restrict K] (fun _ => 0)) ∧
        (∀ j, N₀ ≤ j → ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          tsupport φ.val ⊆ K →
          (∫ y in Ω,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val y) = 0) := by
    intro K hK hKsub
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let O : ℕ → Set K := fun j => {z | ψ.function z.val < V j z.val}
    have hψK : Continuous (fun z : K => ψ.function z.val) :=
      hψ.comp continuous_subtype_val
    have hVK (j : ℕ) : Continuous (fun z : K => V j z.val) :=
      continuousOn_univ.mp ((hVcont j).comp continuous_subtype_val.continuousOn
        (by intro z hz; exact (hKsub z.property).1))
    have hO (j : ℕ) : IsOpen (O j) := isOpen_lt hψK (hVK j)
    have hcover : (univ : Set K) ⊆ ⋃ j, O j := by
      intro z _
      have hzI := hKsub z.property
      have hlim := hmonotone.2.2.2.2 z.val hzI.1
      have hevent : ∀ᶠ j : ℕ in atTop, ψ.function z.val < V j z.val :=
        hlim.eventually (Ioi_mem_nhds hzI.2)
      obtain ⟨N, hN⟩ := (eventually_atTop.1 hevent)
      exact mem_iUnion.2 ⟨N, hN N le_rfl⟩
    obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover O hO hcover
    let N₀ : ℕ := I.sup id
    have hVmono (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
        Monotone (fun j => V j z) := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step k _ ih => exact ih.trans (hVorder k z hz)
    have hstrict (j : ℕ) (hj : N₀ ≤ j) (z : PParabolic.Space n × ℝ)
        (hz : z ∈ K) : ψ.function z < V j z := by
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hI (mem_univ (⟨z, hz⟩ : K)))
      obtain ⟨hkI, hkO⟩ := mem_iUnion.mp hk
      have hkN : k ≤ N₀ := by
        dsimp [N₀]
        exact Finset.le_sup (s := I) (f := id) hkI
      have hkj : k ≤ j := le_trans hkN hj
      exact hkO.trans_le (hVmono z (hKsub hz).1 hkj)
    have hzeroF (j : ℕ) (hj : N₀ ≤ j) :
        fRaw j =ᵐ[volume.restrict K] (fun _ => 0) := by
      have hVaeK : V j =ᵐ[volume.restrict K] u₀ j :=
        ae_restrict_of_ae_restrict_of_subset (fun z hz => (hKsub hz).1) (hVae j)
      filter_upwards [hVaeK, ae_restrict_mem hK.measurableSet] with z heq hzK
      have hzψ : ψ.function z < u₀ j z := by
        rw [← heq]
        exact hstrict j hj z hzK
      simp only [fRaw]
      rw [max_eq_right (sub_nonpos.mpr (le_of_lt hzψ)), mul_zero]
    refine ⟨N₀, ?_, ?_, ?_⟩
    · intro j hj z hz
      exact hstrict j hj z hz
    · intro j hj
      exact hzeroF j hj
    · intro j hj φ hφK
      have hsourceEq := hsource j φ
      have hphiZero (z : PParabolic.Space n × ℝ) (hz : z ∉ K) : φ.val z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hz (hφK hm))
      have hzeroK : (fun z => fRaw j z * φ.val z) =ᵐ[volume.restrict K]
          fun _ => (0 : ℝ) := by
        filter_upwards [hzeroF j hj] with z hz
        simp [hz]
      have houtside (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) :
          fRaw j z * φ.val z = 0 := by
        have hzK : z ∉ K := fun hzK => hz (hKsub hzK).1
        rw [hphiZero z hzK, mul_zero]
      calc
        _ = ∫ z in Ω, fRaw j z * φ.val z := hsourceEq
        _ = ∫ z, fRaw j z * φ.val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero houtside
        _ = ∫ z in K, fRaw j z * φ.val z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
            mul_eq_zero_of_right _ (hphiZero z hz)).symm
        _ = 0 := by
          simpa using integral_congr_ae hzeroK
  have hfnonneg : ∀ j z, 0 ≤ fRaw j z := by
    intro j z
    dsimp [fRaw]
    positivity
  have hInactive :=
    PParabolic.Obstacle.Internal.isPParabolic_on_strictly_inactive_set hn p (Or.inr hp) hp
      Q.domain Q.bottom a ψ u₀ G fRaw V U₀ hVae hVbounds ⟨hUeqSup, hmonotone⟩
      hInactiveOpen hTail huMeas hGcoh hfnonneg hsource
  let fTarget : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    ((j + 1 : ℕ) : ℝ) * max (ψ.function z - W j z) 0
  let MTarget : ℕ → ℝ := fun j =>
    ∫ z, fTarget j z ∂volume.restrict Ω
  let Ubar : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ Ω then U₀ z else 0
  let ν : ℕ → Measure Ω := fun j =>
    Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (fRaw j z)))
  let μ : Measure Ω := PParabolic.GeneralReference.obstacleMeasure hn p
    (Or.inr hp) Q.domain Q.bottom ψ
  have hΩmeas : MeasurableSet Ω :=
    (Q.domain.geometry.1.prod isOpen_Ioi).measurableSet
  have hWrawAE (j : ℕ) : W j =ᵐ[volume.restrict Ω] u₀ j := by
    filter_upwards [hVae j, ae_restrict_mem hΩmeas] with z hz hzΩ
    have hzΩ' : z ∈ D ×ˢ Ioi Q.bottom := by
      simpa [Ω, D, PParabolic.GeneralReference.continuation] using hzΩ
    rw [hWvalue j z, if_pos hzΩ', hz]
  have hWmeas (j : ℕ) : AEStronglyMeasurable (W j) (volume.restrict Ω) :=
    (huMeas j).congr (hWrawAE j).symm
  have hWstrip (j : ℕ) : ∀ z, z ∈ D ×ˢ Ioo Q.bottom b₀ → W j z = 0 := by
    intro z hz
    have hzΩ : z ∈ Ω := ⟨hz.1, hz.2.1⟩
    have hzΩ' : z ∈ D ×ˢ Ioi Q.bottom := by
      simpa [Ω, D, PParabolic.GeneralReference.continuation] using hzΩ
    rw [hWvalue j z, if_pos hzΩ', hzeroStripRep j z hz]
  have hWaverage (j : ℕ) := c_provider_zero_initial_average D Q.domain.geometry.1
    Q.bottom b₀ hb₀ (W j) (hWstrip j)
  have hWzero (j : ℕ) :
      PParabolic.GeneralReference.HasZeroReferenceValues p Q.domain Q.bottom (W j) := by
    rcases hzeroRaw j with ⟨_, ⟨w, hwMem, hwValue⟩, _⟩
    have hproduct : (W j) =ᵐ[(volume.restrict D).prod (volume.restrict (Ioi Q.bottom))]
        u₀ j := by
      have hmeasure : (volume.restrict D).prod (volume.restrict (Ioi Q.bottom)) =
          volume.restrict Ω := by
        dsimp [Ω, D, PParabolic.GeneralReference.continuation]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hmeasure]
      exact hWrawAE j
    have hsectionsW : ∀ᵐ t ∂volume.restrict (Ioi Q.bottom),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          W j (x,t) = u₀ j (x,t) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap
          (μ := volume.restrict (Ioi Q.bottom))
          (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
            hproduct)
    have hwValueW : ∀ᵐ t ∂volume.restrict (Ioi Q.bottom),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] fun x => W j (x,t) := by
      filter_upwards [hwValue, hsectionsW] with t hwt htu
      filter_upwards [hwt, htu] with x hx hu
      exact hx.trans hu.symm
    exact ⟨hWmeas j, ⟨w, hwMem, hwValueW⟩, hWaverage j⟩
  have hWbounds : ∀ j z, 0 ≤ W j z ∧ W j z ≤ a := by
    intro j z
    by_cases hzΩ : z ∈ Ω
    · have hzΩ' : z ∈ D ×ˢ Ioi Q.bottom := by
        simpa [Ω, D, PParabolic.GeneralReference.continuation] using hzΩ
      rw [hWvalue j z, if_pos hzΩ']
      exact hVbounds j z hzΩ'
    · have hzΩ' : z ∉ D ×ˢ Ioi Q.bottom := by
        simpa [Ω, D, PParabolic.GeneralReference.continuation] using hzΩ
      rw [hWvalue j z, if_neg hzΩ']
      exact ⟨le_rfl, ha⟩
  have hWorder : ∀ z ∈ Ω, Monotone (fun j => W j z) := by
    intro z hz
    have hzΩ' : z ∈ D ×ˢ Ioi Q.bottom := by
      simpa [Ω, D, PParabolic.GeneralReference.continuation] using hz
    intro i j hij
    have hVij : V i z ≤ V j z := by
      induction hij with
      | refl => exact le_rfl
      | @step k _ ih => exact ih.trans (hVorder k z hzΩ')
    change W i z ≤ W j z
    rw [hWvalue i z, if_pos hzΩ', hWvalue j z, if_pos hzΩ']
    exact hVij
  have hMraw : M₀ = fun j => ∫ z, fRaw j z ∂volume.restrict Ω := by
    funext j
    calc
      M₀ j = ∫ z, f₀ j z ∂volume.restrict (D ×ˢ Ioi Q.bottom) := congrFun hMdef j
      _ = ∫ z, fRaw j z ∂volume.restrict Ω := by
        have hmeasure : volume.restrict (D ×ˢ Ioi Q.bottom) = volume.restrict Ω := rfl
        rw [hmeasure]
        apply integral_congr_ae
        filter_upwards with z
        rw [hfdef]
  have hMtargetEq : ∀ j, MTarget j = M₀ j := by
    intro j
    dsimp [MTarget]
    rw [congrFun hMraw j]
    apply integral_congr_ae
    filter_upwards [hWrawAE j] with z hz
    simp [fTarget, fRaw, hz]
  have hψzeroOutside (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) :
      ψ.function z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hmemΩ : z ∈ Ω := by
      have hmem' := hψsupport hmem
      exact ⟨hmem'.1, hmem'.2⟩
    exact hz hmemΩ
  have hfTargetEq : ∀ j, fTarget j =ᵐ[volume.restrict Ω] fRaw j := by
    intro j
    filter_upwards [hWrawAE j] with z hz
    simp [fTarget, fRaw, hz]
  have hfDensityAE (j : ℕ) :
      (fun z => ENNReal.ofReal (fTarget j z)) =ᵐ[volume]
        (fun z => ENNReal.ofReal (fRaw j z)) := by
    have hinside := (ae_restrict_iff' hΩmeas).mp (hfTargetEq j)
    filter_upwards [hinside] with z hz
    by_cases hzΩ : z ∈ Ω
    · exact congrArg ENNReal.ofReal (hz hzΩ)
    · have hu0 := houtside j z hzΩ
      have hzΩ' : z ∉ D ×ˢ Ioi Q.bottom := by
        simpa [Ω, D, PParabolic.GeneralReference.continuation] using hzΩ
      have hW0 : W j z = 0 := by
        rw [hWvalue j z, if_neg hzΩ']
      simp [fTarget, fRaw, hW0, hu0, hψzeroOutside z hzΩ]
  have hνdensity (j : ℕ) :
      ν j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun z => ENNReal.ofReal (fTarget j z))) := by
    dsimp [ν]
    rw [withDensity_congr_ae (hfDensityAE j)]
  have hfdensityRaw : fRaw = fun j z => ((j + 1 : ℕ) : ℝ) *
      max (ψ.function z - u₀ j z) 0 := by
    funext j z
    rfl
  have hfpropsRaw : ∀ j, (∀ z, 0 ≤ fRaw j z) ∧
      tsupport (fRaw j) ⊆ tsupport ψ.function ∧
      (∀ z, fRaw j z ≤ ((j + 1 : ℕ) : ℝ) * ψ.function z) ∧
      Integrable (fRaw j) (volume.restrict (D ×ˢ Ioi Q.bottom)) := by
    intro j
    rcases hfprops j with ⟨hpos, hsupport, hbound, hint⟩
    have heq : f₀ j = fRaw j := by
      rw [hfdef]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      rw [← heq]
      exact hpos z
    · rw [← heq]
      exact hsupport
    · intro z
      rw [← heq]
      exact hbound z
    · rw [← heq]
      exact hint
  have hMrawDef : M₀ = fun j => ∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u₀ j z) 0
        ∂volume.restrict Ω := by
    simpa only [hfdensityRaw] using hMraw
  have henergyGlobal : ∀ j,
      Integrable (fun z => ‖G j z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖G j z‖ ^ p.val) ≤ a * M₀ j := by
    intro j
    exact ⟨(hglobal j).1, (hglobal j).2.1⟩
  have hdensity := PParabolic.Obstacle.Penalty.exists_penalty_density_measures hn p
    Q.domain Q.bottom a hpE ψ.function hψm hψbounds ψ.compactSupport hψsupport
    paths u₀ G fRaw M₀ hsolve hsections huMeas huBounds hGcoh henergyOn
    hfdensityRaw hMrawDef hfpropsRaw
  have hνdata (j : ℕ) :
      (ν j) Set.univ < ⊤ ∧ IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
      (ν j).support ⊆ {z : Ω | z.val ∈ tsupport ψ.function} ∧
      (ν j) Set.univ = ENNReal.ofReal (M₀ j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
        (∫ z in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val z) =
          ∫ z : Ω, φ.val z.val ∂ν j) := by
    simpa only [Ω] using hdensity j
  have hνdataSharp (j : ℕ) :
      (ν j) Set.univ < ⊤ ∧ IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
      (ν j).support ⊆ {z : PParabolic.GeneralReference.continuation Q.domain Q.bottom |
        z.val ∈ tsupport ψ.function} ∧
      (ν j) Set.univ = ENNReal.ofReal (M₀ j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.GeneralReference.continuation Q.domain Q.bottom),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val)
          (volume.restrict (PParabolic.GeneralReference.continuation Q.domain Q.bottom)) ∧
        (∫ z in PParabolic.GeneralReference.continuation Q.domain Q.bottom,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val z) =
          ∫ z, φ.val z.val ∂ν j) := by
    rcases hνdata j with ⟨hfinite, hlocal, hregular, hsupport, hmass, htests⟩
    refine ⟨hfinite, hlocal, hregular, hsupport, hmass, ?_⟩
    intro φ
    rcases htests φ with ⟨hint, _htest, hEq⟩
    exact ⟨hint, hEq⟩
  have hsharp := PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.sharp_capacity hn p hp Q a ha ψ
    hsψ hψa u₀ G fRaw M₀ ν V huBounds hGcoh hzeroRaw hfdensityRaw hMrawDef
    henergyGlobal hVcont hVae hνdataSharp
  have hUeqSupFun : U₀ = fun z => sSup (range fun j => V j z) := funext hUeqSup
  have hdataSup : ∀ T (_hT : Q.bottom < T),
      Nonempty (PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimitData p Q.domain
        Q.bottom T a E C u₀ G (fun z => sSup (range fun j => V j z))) := by
    intro T hT
    simpa only [← hUeqSupFun] using hdata T hT
  obtain ⟨Ulim, hUlimEq, H, hbalayage, hpotential, hHcoh, hμRiesz,
    hprofile, hRieszRest⟩ :=
      PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.riesz_vague_limit hn p hp Q.domain Q.bottom
        a E C ha ψ hψ hψa hpE paths u₀ G fRaw M₀ B hsolve hsections huMeas
        huBounds hGcoh henergyOn hfdensityRaw hMrawDef hfpropsRaw
        ⟨hBnonneg, hMbound⟩ V hVsuper hVcont hVae hVbounds hVorder hbelow hdataSup
  have hUlimU₀ : Ulim = U₀ := by
    funext z
    exact (hUlimEq z).trans (hUeqSup z).symm
  subst Ulim
  rcases hprofile with ⟨w, hwMem, hwValue, hprofileHorizon⟩
  rcases hRieszRest with ⟨hνtests, hμtests, htestConv, hvague⟩
  obtain ⟨hUbarCont, hUniform⟩ :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.dini_and_boundary_limit hn p (Or.inr hp) hp
      Q.domain Q.bottom a E C ha ψ hψ hψa u₀ G V U₀ hVae hVcont hVbounds
      hVorder hbelow M₀ B (fun j => congrFun hMrawDef j) ⟨hBnonneg, hMbound⟩
      ⟨hUeqSup, hmonotone⟩ hdata hInactive W hWvalue hWcont b₀ hb₀ hstrip
  have hUzeroStrip (z : PParabolic.Space n × ℝ) (hz : z ∈ D ×ˢ Ioo Q.bottom b₀) :
      U₀ z = 0 := by
    have hVall : ∀ j, V j z = 0 := fun j => hzeroStripRep j z hz
    have hrange : Set.range (fun j : ℕ => V j z) = {0} := by
      ext r
      constructor
      · rintro ⟨j, rfl⟩
        exact hVall j
      · intro hr
        subst r
        exact ⟨0, hVall 0⟩
    rw [hUeqSup z, hrange]
    simp
  have hUaverage := c_provider_zero_initial_average D Q.domain.geometry.1
    Q.bottom b₀ hb₀ Ubar (by
      intro z hz
      have hzΩ : z ∈ Ω := ⟨hz.1, hz.2.1⟩
      change (if z ∈ Ω then U₀ z else 0) = 0
      simp [hzΩ, hUzeroStrip z hz])
  have hUbarAE : Ubar =ᵐ[volume.restrict Ω] U₀ := by
    filter_upwards [ae_restrict_mem hΩmeas] with z hz
    simp [Ubar, hz]
  have hUmeas : AEStronglyMeasurable Ubar (volume.restrict Ω) := by
    have hUmeas₀ : AEStronglyMeasurable U₀ (volume.restrict Ω) := by
      simpa only [Ω, D, PParabolic.GeneralReference.continuation] using
        hmonotone.2.2.1.1.1
    exact hUmeas₀.congr hUbarAE.symm
  have hwValueUbar : ∀ᵐ t ∂volume.restrict (Ioi Q.bottom),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] fun x => Ubar (x,t) := by
    filter_upwards [hwValue, ae_restrict_mem isOpen_Ioi.measurableSet] with t ht htmem
    filter_upwards [ht, ae_restrict_mem Q.domain.geometry.1.measurableSet] with x hx hxm
    have hxt : (x,t) ∈ Ω := ⟨hxm, htmem⟩
    simpa [Ubar, hxt] using hx
  have hUzero : PParabolic.GeneralReference.HasZeroReferenceValues p Q.domain
      Q.bottom Ubar := ⟨hUmeas, ⟨w, hwMem, hwValueUbar⟩, hUaverage⟩
  have hUbarBalayage (z : PParabolic.GeneralReference.continuation Q.domain Q.bottom) :
      (Ubar z.val : EReal) =
        PParabolic.GeneralReference.balayage p Q.domain Q.bottom ψ z := by
    simpa [Ubar, z.property] using hbalayage z
  have hνsupport (j : ℕ) : (ν j).support ⊆
      {z : Ω | z.val ∈ tsupport ψ.function} := (hνdata j).2.2.2.1
  haveI : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνdata j).2.1
  haveI : IsLocallyFiniteMeasure μ := hμRiesz.1
  haveI : ∀ j, Measure.Regular (ν j) := fun j => (hνdata j).2.2.1
  haveI : Measure.Regular μ := hμRiesz.2.1
  obtain ⟨massData⟩ := PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.total_mass_limit
    Q.domain Q.bottom ψ ν μ M₀ B hνsupport
    (fun j => (hνdata j).2.2.2.2.1) ⟨hBnonneg, hMbound⟩ hvague
  have hUcohBar :
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω Ubar H := by
    refine ⟨hHcoh.1, ?_⟩
    intro D' hD' b' T' hb'T' hcompact hsubset
    have hΩsubset : PParabolic.spaceTimeCylinder D' b' T' ⊆ Ω :=
      subset_closure.trans hsubset
    have hUae : U₀ =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' b' T'] Ubar := by
      have hrestrict := hUbarAE.symm.filter_mono
        (ae_mono (Measure.restrict_mono hΩsubset le_rfl))
      have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' b' T' =
          volume.restrict (PParabolic.spaceTimeCylinder D' b' T') := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        ext z
        simp [PParabolic.spaceTimeCylinder]
      rw [hmeasure]
      exact hrestrict
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (hHcoh.2 D' hD' b' T' hb'T' hcompact hsubset) hUae EventuallyEq.rfl
  have hUraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
    hUmeas hUcohBar
  have hμtestsBar (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ubar H φ.val)
        (volume.restrict Ω) ∧
      (∫ z in Ω,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ubar H φ.val z) =
        ∫ z : Ω, φ.val z.val ∂μ := by
    obtain ⟨hInt, _, hEq⟩ := hμtests φ
    have hIntegrandAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U₀ H φ.val =ᵐ[
          volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ubar H φ.val := by
      filter_upwards [hUbarAE.symm] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    refine ⟨hInt.congr hIntegrandAE, ?_⟩
    calc
      _ = ∫ z in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U₀ H φ.val z :=
        integral_congr_ae hIntegrandAE.symm
      _ = ∫ z : Ω, φ.val z.val ∂μ := hEq
  have hweakU : PParabolic.IsWeakSupersolutionWith p Ω Ubar H := by
    refine ⟨hUraw, ?_⟩
    intro φ hφ
    rw [(hμtestsBar φ).2]
    exact integral_nonneg fun z => hφ z.val
  have henergyW (j : ℕ) (T : ℝ) (hT : Q.bottom < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D Q.bottom T (W j) (G j) := by
    have hsubset : PParabolic.spaceTimeCylinder D Q.bottom T ⊆ Ω :=
      fun z hz => ⟨hz.1, hz.2.1⟩
    have hWaeCyl : W j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D Q.bottom T]
        u₀ j := by
      have hrestrict := (hWrawAE j).filter_mono
        (ae_mono (Measure.restrict_mono hsubset le_rfl))
      have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D Q.bottom T =
          volume.restrict (PParabolic.spaceTimeCylinder D Q.bottom T) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        ext z
        simp [PParabolic.spaceTimeCylinder]
      rw [hmeasure]
      exact hrestrict
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (henergyOn j T hT) hWaeCyl.symm EventuallyEq.rfl
  have hWcoh (j : ℕ) :
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (W j) (G j) := by
    refine ⟨(hGcoh j).1, ?_⟩
    intro D' hD' b' T' hb'T' hcompact hsubset
    have hΩsubset : PParabolic.spaceTimeCylinder D' b' T' ⊆ Ω :=
      subset_closure.trans hsubset
    have hWaeLocal : u₀ j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' b' T'] W j := by
      have hrestrict := hWrawAE j |>.symm.filter_mono
        (ae_mono (Measure.restrict_mono hΩsubset le_rfl))
      have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' b' T' =
          volume.restrict (PParabolic.spaceTimeCylinder D' b' T') := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        ext z
        simp [PParabolic.spaceTimeCylinder]
      rw [hmeasure]
      exact hrestrict
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      ((hGcoh j).2 D' hD' b' T' hb'T' hcompact hsubset) hWaeLocal EventuallyEq.rfl
  have htestW (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (W j) (G j) φ.val)
        (volume.restrict Ω) ∧
      (∫ z in Ω,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (W j) (G j) φ.val z) =
        ∫ z : Ω, φ.val z.val ∂ν j := by
    obtain ⟨hInt, _, hEq⟩ := (hνdata j).2.2.2.2.2 φ
    have hIntegrandAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val =ᵐ[
          volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (W j) (G j) φ.val := by
      filter_upwards [hWrawAE j] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    refine ⟨hInt.congr hIntegrandAE, ?_⟩
    calc
      _ = ∫ z in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u₀ j) (G j) φ.val z :=
        integral_congr_ae hIntegrandAE.symm
      _ = ∫ z : Ω, φ.val z.val ∂ν j := hEq
  have henergyBoundsTarget (j : ℕ) :
      (∫⁻ z, ‖G j z‖ₑ ^ p.val ∂volume.restrict Ω) ≤
        ENNReal.ofReal (a * MTarget j) := by
    rw [c_provider_lintegral_grad_eq p (G j) Ω (henergyGlobal j).1]
    exact ENNReal.ofReal_le_ofReal (by simpa [hMtargetEq j] using (henergyGlobal j).2)
  have henergyUniformTarget (j : ℕ) :
      (∫⁻ z, ‖G j z‖ₑ ^ p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a * B) := by
    rw [c_provider_lintegral_grad_eq p (G j) Ω (henergyGlobal j).1]
    exact ENNReal.ofReal_le_ofReal ((hglobal j).2.2.1)
  have hMtargetBound (j : ℕ) : MTarget j ≤ B := by
    rw [hMtargetEq j]
    exact hMbound j
  have hMnu (j : ℕ) : ENNReal.ofReal (MTarget j) = (ν j) Set.univ := by
    rw [hMtargetEq j, (hνdata j).2.2.2.2.1]
  have hfinalDensity (j : ℕ) :
      Integrable (fTarget j) (volume.restrict Ω) := by
    have hraw := (hfpropsRaw j).2.2.2
    have hrawΩ : Integrable (fRaw j) (volume.restrict Ω) := by
      simpa only [Ω, D, PParabolic.GeneralReference.continuation] using hraw
    exact hrawΩ.congr (hfTargetEq j).symm
  refine ⟨hpE, paths, W, G, Ubar, H, ν, μ, B, ?_⟩
  refine ⟨hsolve, huniq, ?_⟩
  refine ⟨?_, ?_⟩
  · intro j T hT
    refine ⟨(hWcont j).mono ?_, ?_⟩
    · intro z hz
      exact ⟨hz.1, hz.2.1⟩
    · exact hWsections j T hT
  refine ⟨?_, ?_⟩
  · intro j z hz hboundary
    rcases hboundary with htime | hx
    · apply hWbottom j
      exact ⟨hz.1, by simp [htime]⟩
    · apply hWfront j
      exact ⟨hx, hz.2⟩
  refine ⟨hWzero, ?_⟩
  refine ⟨?_, ?_⟩
  · intro j z hz
    exact hWbounds j z
  refine ⟨hWorder, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [Ubar, Ω, D, PParabolic.GeneralReference.continuation] using hUbarCont
  refine ⟨hUzero, ?_⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    exact hUbarBalayage ⟨z, hz⟩
  refine ⟨?_, ?_⟩
  · simpa only [Ubar, Ω, D, PParabolic.GeneralReference.continuation] using hUniform
  refine ⟨?_, ?_⟩
  · intro j
    refine ⟨hWcoh j, ?_⟩
    refine ⟨?_, ?_⟩
    · have hUlp := (hglobal j).2.2.2.1
      simpa only [Ω, D, PParabolic.GeneralReference.continuation] using
        hUlp.ae_eq (hWrawAE j).symm
    · simpa only [Ω, D, PParabolic.GeneralReference.continuation] using
        (hglobal j).2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro j T hT
    exact henergyW j T hT
  refine ⟨hweakU, ?_⟩
  refine ⟨?_, ?_⟩
  · intro φ
    exact hμtestsBar φ
  refine ⟨?_, ?_⟩
  · intro j
    refine ⟨⟨(hνdata j).1⟩, (hνdata j).2.2.1, hνdensity j, hνsupport j⟩
  refine ⟨massData.limit_isFinite, ?_⟩
  refine ⟨massData.limit_regular, ?_⟩
  refine ⟨massData.limit_support, ?_⟩
  refine ⟨?_, ?_⟩
  · intro j φ
    exact htestW j φ
  refine ⟨?_, ?_⟩
  · intro φ hφc hφcompact
    let g : C_c(Ω, ℝ) := ⟨⟨φ, hφc⟩, hφcompact⟩
    simpa [g] using hvague g
  refine ⟨massData.mass_tendsto, ?_⟩
  refine ⟨?_, ?_⟩
  · intro j
    exact ⟨hfinalDensity j, hMnu j, henergyBoundsTarget j⟩
  refine ⟨hBnonneg, ?_⟩
  refine ⟨?_, ?_⟩
  · intro j
    exact ⟨hMtargetBound j, henergyUniformTarget j⟩
  · intro ha' d j
    have h := (hsharp).2 ha' j
    have hmass : MTarget j ≤
        (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal := by
      rw [hMtargetEq j]
      exact h.2.1
    refine ⟨?_, ?_⟩
    · simpa only [MTarget] using hmass
    · exact h.2.2

end PParabolic.Internal.TierC
