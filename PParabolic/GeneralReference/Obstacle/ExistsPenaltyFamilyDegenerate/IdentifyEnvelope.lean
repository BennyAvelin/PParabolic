/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimit
public import PParabolic.GeneralReference.ObstaclePotential

import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Analysis.Order.ERealSupremum
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.GlobalGradientCoherence
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification

/-! Identification of the selected monotone limit with the obstacle envelope. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

/-- The fixed
monotone limit is the continuous-obstacle balayage and the selected
`obstaclePotential`. The uniform source-mass bound proves the mass-ratio
identity and vanishing defect for the raw and continuous representative
families, and the full canonical representative identity upgrades obstacle
domination to every continuation point. The global profile output uses this
same `U`. (manuscript, `lem:penalty`) -/
theorem identify_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a E C : ℝ)
    (ha : 0 ≤ a) (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hVae : ∀ j, V j =ᵐ[volume.restrict (PParabolic.GeneralReference.continuation D b)] u j)
    (hVcont : ∀ j, ContinuousOn (V j) (PParabolic.GeneralReference.continuation D b))
    (hVbounds : ∀ j z, z ∈ PParabolic.GeneralReference.continuation D b →
      0 ≤ V j z ∧ V j z ≤ a)
    (hbelow : ∀ j (z : PParabolic.GeneralReference.continuation D b),
      (V j z.val : EReal) ≤ PParabolic.GeneralReference.balayage p D b ψ z)
    (M : ℕ → ℝ) (B : ℝ)
    (hMdef : ∀ j, M j = ∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0
        ∂volume.restrict (PParabolic.GeneralReference.continuation D b))
    (hMbound : 0 ≤ B ∧ ∀ j, M j ≤ B)
    (hmonotone :
      (∀ z, U z = sSup (range (fun j => V j z))) ∧
      LowerSemicontinuousOn (fun z => (U z : EReal))
        (PParabolic.GeneralReference.continuation D b) ∧
      PParabolic.IsSuperparabolic p (PParabolic.GeneralReference.continuation D b)
        (fun z => (U z : EReal)) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.GeneralReference.continuation D b) U ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b, 0 ≤ U z ∧ U z ≤ a) ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        Tendsto (fun j => V j z) atTop (𝓝 (U z))))
    (hdata : ∀ T (_hT : b < T),
      Nonempty (FiniteHorizonProfileLimitData p D b T a E C u G U)) :
    (∀ j, (∫ z, max (ψ.function z - u j z) 0
        ∂volume.restrict (PParabolic.GeneralReference.continuation D b)) =
      M j / ((j + 1 : ℕ) : ℝ)) ∧
    Tendsto (fun j => ∫ z,
      max (ψ.function z - u j z) 0
        ∂volume.restrict (PParabolic.GeneralReference.continuation D b))
      atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ z,
      max (ψ.function z - V j z) 0
        ∂volume.restrict (PParabolic.GeneralReference.continuation D b))
      atTop (𝓝 0) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.GeneralReference.continuation D b),
      ψ.function z ≤ U z) ∧
    (∀ z : PParabolic.GeneralReference.continuation D b,
      ψ.function z.val ≤ U z.val) ∧
    (∀ z : PParabolic.GeneralReference.continuation D b,
      (U z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z) ∧
    ((fun z : PParabolic.GeneralReference.continuation D b => U z.val) =
      PParabolic.GeneralReference.obstaclePotential hn p (Or.inr hp2) D b ψ) ∧
    (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        MemLp w p.q (volume.restrict (Ioi b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi b),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t)) ∧
        (∀ T (d : FiniteHorizonProfileLimitData p D b T a E C u G U),
          ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b T] d.limit) ∧
          H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
            d.gradient) ∧
        AEStronglyMeasurable H (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
        (∀ (D' : Set (PParabolic.Space n)) (_hD' : IsOpen D') (a' T' : ℝ),
          a' < T' → IsCompact (closure (PParabolic.spaceTimeCylinder D' a' T')) →
          closure (PParabolic.spaceTimeCylinder D' a' T') ⊆ D.carrier ×ˢ Ioi b →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D' a' T' U H ∧
          MemLp (fun z => PParabolic.Equation.pFlux p (H z))
            (ENNReal.ofReal p.conjugate)
            (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' a' T')) ∧
        (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ → tsupport φ ⊆ D.carrier ×ˢ Ioi b →
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ)
            (volume.restrict (D.carrier ×ˢ Ioi b)))) := by
  classical
  let Ω := PParabolic.GeneralReference.continuation D b
  let μ := volume.restrict Ω
  let defect : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j z => max (ψ.function z - V j z) 0
  let defectLimit : PParabolic.Space n × ℝ → ℝ :=
    fun z => max (ψ.function z - U z) 0
  have hΩopen : IsOpen Ω := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  have hψint : Integrable ψ.function μ := by
    exact (hψcont.integrable_of_hasCompactSupport ψ.compactSupport).mono_measure
      Measure.restrict_le_self
  have hdefMeas : ∀ j, AEStronglyMeasurable (defect j) μ := by
    intro j
    apply ContinuousOn.aestronglyMeasurable (s := Ω) _ hΩmeas
    exact continuous_max.continuousOn.comp
      ((hψcont.continuousOn.sub (hVcont j)).prodMk continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hdefDominated : ∀ j, ∀ᵐ z ∂μ, ‖defect j z‖ ≤ ψ.function z := by
    intro j
    filter_upwards [ae_restrict_mem hΩmeas] with z hz
    have hψnonneg : 0 ≤ ψ.function z := ψ.nonneg z
    have hVnonneg : 0 ≤ V j z := (hVbounds j z hz).1
    have hdefnonneg : 0 ≤ defect j z := by simp [defect]
    have hdefle : defect j z ≤ ψ.function z := by
      dsimp [defect]
      exact max_le (by linarith) hψnonneg
    calc
      ‖defect j z‖ = defect j z := by
        rw [Real.norm_eq_abs, abs_of_nonneg hdefnonneg]
      _ ≤ ψ.function z := hdefle
      _ = ψ.function z := by rfl
  have hpoint : ∀ z ∈ Ω,
      Tendsto (fun j => defect j z) atTop (𝓝 (defectLimit z)) := by
    intro z hz
    let f : ℝ → ℝ := fun r => max (ψ.function z - r) 0
    have hf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
    have h := hf.continuousAt.tendsto.comp (hmonotone.2.2.2.2.2 z hz)
    change Tendsto (fun j => f (V j z)) atTop (𝓝 (f (U z))) at h
    simpa [f, defect, defectLimit] using h
  have hpointAE : ∀ᵐ z ∂μ,
      Tendsto (fun j => defect j z) atTop (𝓝 (defectLimit z)) := by
    filter_upwards [ae_restrict_mem hΩmeas] with z hz
    exact hpoint z hz
  have hdefLimitMeas : AEStronglyMeasurable defectLimit μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hdefMeas hpointAE
  have hdefLimitDominated : ∀ᵐ z ∂μ, ‖defectLimit z‖ ≤ ψ.function z := by
    filter_upwards [ae_restrict_mem hΩmeas] with z hz
    have hψnonneg : 0 ≤ ψ.function z := ψ.nonneg z
    have hUnonneg : 0 ≤ U z := (hmonotone.2.2.2.2.1 z hz).1
    have hdefnonneg : 0 ≤ defectLimit z := by simp [defectLimit]
    have hdefle : defectLimit z ≤ ψ.function z := by
      dsimp [defectLimit]
      exact max_le (by linarith) hψnonneg
    calc
      ‖defectLimit z‖ = defectLimit z := by
        rw [Real.norm_eq_abs, abs_of_nonneg hdefnonneg]
      _ ≤ ψ.function z := hdefle
      _ = ψ.function z := by rfl
  have hdefLimitInt : Integrable defectLimit μ :=
    hψint.mono' hdefLimitMeas hdefLimitDominated
  have hdefDCT : Tendsto (fun j => ∫ z, defect j z ∂μ) atTop
      (𝓝 (∫ z, defectLimit z ∂μ)) :=
    tendsto_integral_of_dominated_convergence ψ.function hdefMeas hψint
      hdefDominated hpointAE
  have hrawDefect (j : ℕ) :
      (∫ z, max (ψ.function z - u j z) 0 ∂μ) = ∫ z, defect j z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hVae j] with z hz
    exact congrArg (fun r : ℝ => max (ψ.function z - r) 0) hz.symm
  have hmassFormula (j : ℕ) : M j = ((j + 1 : ℕ) : ℝ) * ∫ z, defect j z ∂μ := by
    rw [hMdef j]
    calc
      (∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0 ∂μ) =
          ((j + 1 : ℕ) : ℝ) *
            ∫ z, max (ψ.function z - u j z) 0 ∂μ := integral_const_mul _ _
      _ = ((j + 1 : ℕ) : ℝ) * ∫ z, defect j z ∂μ := by
        rw [hrawDefect j]
  have hdefectNonneg (j : ℕ) :
      0 ≤ ∫ z, defect j z ∂μ :=
    integral_nonneg (fun z => le_max_right (ψ.function z - V j z) 0)
  have hdefectBound (j : ℕ) :
      ∫ z, defect j z ∂μ ≤ B / ((j + 1 : ℕ) : ℝ) := by
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    apply (le_div_iff₀ hpos).2
    rw [mul_comm, ← hmassFormula j]
    exact hMbound.2 j
  have hratio : Tendsto (fun j : ℕ => B / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
  have hdefectTendsto : Tendsto (fun j => ∫ z, defect j z ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hratio
      hdefectNonneg hdefectBound
  have hdefLimitIntegralZero : ∫ z, defectLimit z ∂μ = 0 :=
    tendsto_nhds_unique hdefDCT hdefectTendsto
  have hdefLimitZero : defectLimit =ᵐ[μ] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => le_max_right (ψ.function z - U z) 0)
      hdefLimitInt).mp hdefLimitIntegralZero
  have hψleU : ∀ᵐ z ∂μ, ψ.function z ≤ U z := by
    filter_upwards [hdefLimitZero] with z hz
    have hzero : max (ψ.function z - U z) 0 = 0 := by
      simpa [defectLimit] using hz
    have hsub : ψ.function z - U z ≤ 0 := by
      calc
        ψ.function z - U z ≤ max (ψ.function z - U z) 0 := le_max_left _ _
        _ = 0 := hzero
    linarith
  have hlocal : ∀ z ∈ Ω, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ K : ℝ, ∀ y ∈ S ∩ Ω, |U y| ≤ K := by
    intro z hz
    refine ⟨univ, univ_mem, a, ?_⟩
    intro y hy
    have hUy := hmonotone.2.2.2.2.1 y hy.2
    exact abs_le.mpr ⟨(neg_nonpos.mpr ha).trans hUy.1, hUy.2⟩
  have hcanonical := PParabolic.IsSuperparabolic.eq_essLiminf
    hn p (Or.inr hp2) Ω hΩopen U hmonotone.2.2.1 hlocal
  have hψleUPointwise : ∀ z ∈ Ω, (ψ.function z : EReal) ≤ (U z : EReal) := by
    intro z hz
    have hAE : ∀ᵐ y ∂(volume.restrict Ω).restrict univ,
        ψ.function y ≤ U y := by
      simpa [μ] using hψleU
    have hess :=
      PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
        Ω U ψ.function ⟨z, hz⟩ univ univ_mem hψcont.continuousAt hAE
    calc
      (ψ.function z : EReal) ≤ PParabolic.essLiminf Ω U ⟨z, hz⟩ := hess
      _ = (U z : EReal) := (hcanonical z hz).2.symm
  have hmajorant :
      (fun z => (U z : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function := by
    refine ⟨hmonotone.2.2.1, ?_⟩
    intro z hz
    exact ⟨EReal.coe_le_coe_iff.mpr (hmonotone.2.2.2.2.1 z hz).1,
      hψleUPointwise z hz⟩
  have hreduce : ∀ z ∈ Ω,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function z ≤
        (U z : EReal) := by
    intro z hz
    let candidate : {v : PParabolic.Space n × ℝ → EReal //
        v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function} :=
      ⟨fun y => (U y : EReal), hmajorant⟩
    change (⨅ v : {v : PParabolic.Space n × ℝ → EReal //
        v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function},
        v.val z) ≤ (U z : EReal)
    exact iInf_le _ candidate
  have hregularization :=
    PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω
      hΩopen (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function)
  have hBalayageLeU : ∀ z : Ω,
      PParabolic.GeneralReference.balayage p D b ψ z ≤ (U z.val : EReal) := by
    intro z
    change PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function) z.val ≤
      (U z.val : EReal)
    exact (hregularization.2.1 z.val z.property).trans (hreduce z.val z.property)
  have hUleBalayage : ∀ z : Ω,
      (U z.val : EReal) ≤ PParabolic.GeneralReference.balayage p D b ψ z := by
    intro z
    have hrangeBound : BddAbove (range (fun j => V j z.val)) := by
      refine ⟨a, ?_⟩
      rintro y ⟨j, rfl⟩
      exact (hVbounds j z.val z.property).2
    have hcoeiSup : (U z.val : EReal) = ⨆ j, (V j z.val : EReal) := by
      rw [hmonotone.1 z.val]
      exact PParabolic.Analysis.coe_sSup_range_eq_iSup hrangeBound
    rw [hcoeiSup]
    exact iSup_le fun j => hbelow j z
  have hidentifyBalayage : ∀ z : Ω,
      (U z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := by
    intro z
    exact le_antisymm (hUleBalayage z) (hBalayageLeU z)
  obtain ⟨uBal, huBal, _, _, _, _, _, _⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp2) D b ψ
  have hselectedBal :
      (fun z : Ω => uBal z.val) =
        PParabolic.GeneralReference.obstaclePotential hn p (Or.inr hp2) D b ψ := by
    exact (PParabolic.GeneralReference.obstaclePotential_characterization
      hn p (Or.inr hp2) D b ψ (fun z => uBal z.val)).mp huBal
  have hUselected :
      (fun z : Ω => U z.val) =
        PParabolic.GeneralReference.obstaclePotential hn p (Or.inr hp2) D b ψ := by
    calc
      (fun z : Ω => U z.val) = (fun z => uBal z.val) := by
        funext z
        apply EReal.coe_injective
        exact (hidentifyBalayage z).trans (huBal z).symm
      _ = PParabolic.GeneralReference.obstaclePotential hn p (Or.inr hp2) D b ψ :=
        hselectedBal
  have hrawRatio (j : ℕ) :
      (∫ z, max (ψ.function z - u j z) 0 ∂μ) = M j / ((j + 1 : ℕ) : ℝ) := by
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    rw [hrawDefect j]
    exact (eq_div_iff hpos.ne').mpr ((hmassFormula j).trans (mul_comm _ _)).symm
  have hrawTendsto : Tendsto
      (fun j => ∫ z, max (ψ.function z - u j z) 0 ∂μ) atTop (𝓝 0) := by
    simpa only [hrawDefect] using hdefectTendsto
  have hglobal := PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.global_gradient_profile_coherence
    p D b a E C u G U hdata
  exact ⟨hrawRatio, hrawTendsto, hdefectTendsto, hψleU,
    fun z => EReal.coe_le_coe_iff.mp (hψleUPointwise z.val z.property),
    hidentifyBalayage, hUselected, hglobal⟩

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
end
