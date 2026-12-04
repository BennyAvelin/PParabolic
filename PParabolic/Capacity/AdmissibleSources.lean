/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReduction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.Basic.Definitions
public import Mathlib.MeasureTheory.Measure.Support
import PParabolic.Capacity.MassMinimum
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRecursiveLimit
import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Supersolutions.RieszMeasure.SourceSupport
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Capacity.UnitCapacityRepresentativeUse
import PParabolic.Regularity.Singular.Lower.CanonicalBounds
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Equation.Weak.Basic.Restriction
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section

namespace Wiener.Capacity

open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

private theorem raw_energy_congr_ae_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G := by
  refine ⟨h.1.congr huv, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hC : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] v :=
    huv.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.2.2 D hD hDc a b hab hDU)) hAE EventuallyEq.rfl)

private theorem raw_supersolution_congr_ae_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.IsWeakSupersolutionWith p U v G := by
  refine ⟨raw_energy_congr_ae_open h.1 huv, ?_⟩
  intro φ hφ
  have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[volume.restrict U]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ := by
    filter_upwards [huv] with y hy
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  rw [← integral_congr_ae hAE]
  exact h.2 φ hφ

private theorem weak_solution_off_source_integral_zero {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsClosed S)
    (hOff : PParabolic.IsWeakSolution p (Ω \ S) u) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      tsupport φ.val ⊆ Ω \ S →
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = 0 := by
  let V : Set (PParabolic.Space n × ℝ) := Ω \ S
  have hV : IsOpen V := hΩ.sdiff hS
  rcases hOff with ⟨hLocalV, Goff, hGoff, hEqOff⟩
  have hGV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl), ?_⟩
    intro D hD b c hbc hcompact hsubset
    exact hG.2 D hD b c hbc hcompact (hsubset.trans Set.sdiff_subset)
  intro φ hφ
  let φV : PParabolic.Analysis.smoothTestSubmodule V :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
  have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p V hV u hLocalV
    G Goff hGV hGoff φV
  have hzeroΩ (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hm => hz (hφ hm).1)
  have hzeroV (z : PParabolic.Space n × ℝ) (hz : z ∉ V) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hm => hz (hφ hm))
  calc
    (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
      calc
        _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
    _ = ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Goff φV.val y := hpair
    _ = 0 := hEqOff φV

private theorem represented_measure_homogeneous_after_support {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b))
    (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b) u G)
    (hrepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.Analysis.Comparison.continuationCylinder R b),
      (∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val y.val ∂μ)
    (K : Set (PParabolic.Space n × ℝ)) (hKclosed : IsClosed K)
    (hSupport : μ.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ K})
    (c : ℝ) (hKtime : ∀ z ∈ K, z.2 < c) (hbc : b < c) :
    ∀ T : ℝ, c < T →
      PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) u := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  have hμsupportAE : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae_of_regular
  have hμae : ∀ᵐ z ∂μ, z ∈ {z : Ω | z.val ∈ K} := hμsupportAE.mono hSupport
  have hoff (φ : PParabolic.Analysis.smoothTestSubmodule Ω) (hφ : tsupport φ.val ⊆ Ω \ K) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = 0 := by
    rw [hrepresentation φ]
    apply integral_eq_zero_of_ae
    filter_upwards [hμae] with z hz
    have hnot : z.val ∉ tsupport φ.val := by
      intro hmem
      exact (hφ hmem).2 hz
    exact image_eq_zero_of_notMem_tsupport hnot
  obtain ⟨_hTail, hhom⟩ :=
    PParabolic.Supersolutions.Internal.PotentialTheory.homogeneous_equation_after_source p hn Ω hΩ u G μ
      hrepresentation K hKclosed hoff c hKtime
  intro T hcT
  let D : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo c T
  have hD : IsOpen D := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hDΩ : D ⊆ Ω := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo c T at hz
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2
    exact ⟨hz.1, hbc.trans hz.2.1⟩
  have hLocalD : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p D u := by
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hDΩ le_rfl), ?_⟩
    intro E hE a t hat hcompact hsubset
    exact hLocal.2 E hE a t hat hcompact (hsubset.trans hDΩ)
  have hGD : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p D u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hDΩ le_rfl), ?_⟩
    intro E hE a t hat hcompact hsubset
    exact hG.2 E hE a t hat hcompact (hsubset.trans hDΩ)
  refine ⟨hLocalD, G, hGD, ?_⟩
  intro φ
  let Φ : PParabolic.Analysis.smoothTestSubmodule Ω :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hDΩ⟩
  have hΦsource : tsupport Φ.val ⊆ Ω ∩ {z | c < z.2} := by
    intro z hz
    have hzD := φ.property.2.2 hz
    exact ⟨hDΩ hzD, hzD.2.1⟩
  have hzeroΩ : (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val y) = 0 := hhom Φ hΦsource
  have hzeroD (z : PParabolic.Space n × ℝ) (hz : z ∉ D) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hm => hz (φ.property.2.2 hm))
  have hzeroΩ' (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G Φ.val (fun hm => hz (Φ.property.2.2 hm))
  calc
    (∫ y in D, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val y := by
      calc
        _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzeroD
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ').symm
    _ = 0 := hzeroΩ

/-- The exact unit compact potential attains the mass supremum over bounded
canonical weak supersolutions whose represented sources are supported in K. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compactPotential_canonical_source_mass_identity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let Ω := PParabolic.Capacity.continuation d₁
    let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
    let A : Set (Measure Ω) := {ν : Measure Ω |
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        (∀ z : Ω, 0 ≤ v z.val ∧ v z.val ≤ 1) ∧
        PParabolic.IsWeakSupersolution p Ω v ∧
        (∀ z : Ω, PParabolic.essLiminf Ω v z =
          (v z.val : EReal)) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
              (∫ z : Ω, φ.val z.val ∂ν)}
    ∃ μP : Measure Ω,
      IsLocallyFiniteMeasure μP ∧ Measure.Regular μP ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : Ω, φ.val z.val ∂μP) ∧
      μP.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      μP ∈ A ∧
      (∀ ν ∈ A, ν KΩ ≤ μP KΩ) ∧
      μP KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} := by
  classical
  dsimp only
  let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d₁
  let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1,hzQ.2.1⟩
  have hProps := PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d₁
  rcases hProps with ⟨hPweak,hPbounds,⟨μP,hμPloc,hμPreg,⟨G_P,hG_P,hμPrep⟩,hμPsupport⟩,
    _hPtrace,_hPstrip,_hPoff,_hPlateral⟩
  obtain ⟨_hPsuper,uP,huRep,huWeak,huCanon⟩ := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d₁
  have hredBounds (z : Ω) :
      0 ≤ PParabolic.Capacity.reducedContinuation p d₁ z ∧ PParabolic.Capacity.reducedContinuation p d₁ z ≤ (1 : EReal) :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d₁).2.2.2.1 z
  have hredCoe (z : Ω) :
      ((PParabolic.Capacity.reducedContinuation p d₁ z).toReal : EReal) = PParabolic.Capacity.reducedContinuation p d₁ z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top 1) (hredBounds z).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hredBounds z).1)
  have huPcast (z : Ω) : (uP z.val : EReal) = (P z.val : EReal) := by
    calc
      (uP z.val : EReal) = PParabolic.Capacity.reducedContinuation p d₁ z := huRep z
      _ = (P z.val : EReal) := by
        simpa only [P, PParabolic.Capacity.reducedContinuation, PParabolic.Capacity.obstacle] using (hredCoe z).symm
  have huPreal (z : Ω) : uP z.val = P z.val := by
    apply le_antisymm
    · exact EReal.coe_le_coe_iff.mp (by rw [huPcast z])
    · exact EReal.coe_le_coe_iff.mp (by rw [← huPcast z])
  have hPcanon : ∀ z : Ω,
      PParabolic.essLiminf Ω P z = (P z.val : EReal) := by
    intro z
    have huAE : uP =ᵐ[volume.restrict Ω] P := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
      exact huPreal ⟨y,hy⟩
    rw [← PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Ω huAE z]
    rw [huCanon z]
    calc
      PParabolic.Capacity.reducedContinuation p d₁ z = (uP z.val : EReal) := (huRep z).symm
      _ = (P z.val : EReal) := congrArg (fun r : ℝ => (r : EReal)) (huPreal z)
  let A : Set (Measure Ω) := {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
    ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      (∀ z : Ω, 0 ≤ v z.val ∧ v z.val ≤ 1) ∧
      PParabolic.IsWeakSupersolution p Ω v ∧
      (∀ z : Ω, PParabolic.essLiminf Ω v z =
        (v z.val : EReal)) ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
            ∫ z : Ω, φ.val z.val ∂ν}
  have hPmem : μP ∈ A := by
    refine ⟨hμPloc,hμPreg,hμPsupport, P, ?_, hPweak,hPcanon,⟨G_P,hG_P,hμPrep⟩⟩
    intro z
    exact hPbounds z.val z.property
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεanti : Antitone ε := by
    intro i j hij
    dsimp [ε]
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast (Nat.add_le_add_right hij 1)
  have hεlimit : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨h,S,hScompact,hSΩ,hdata,hanti,hevent⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs Ω hΩ d.compactSet d.isCompact hKΩ
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (1 + ε j) * h j z
  have hψsupport (j : ℕ) : tsupport (ψ j) ⊆ S := by
    exact tsupport_mul_subset_right.trans (hdata j).2.2.1
  have hψbounds (j : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ ψ j z ∧ ψ j z ≤ 2 := by
    constructor
    · exact mul_nonneg (by linarith [hεpos j]) ((hdata j).2.2.2.2 z).1
    · calc
        (1 + ε j) * h j z ≤ (1 + ε j) * 1 :=
          mul_le_mul_of_nonneg_left ((hdata j).2.2.2.2 z).2 (by linarith [hεpos j])
        _ = 1 + ε j := by ring
        _ ≤ 2 := by
          have := hεanti (Nat.zero_le j)
          dsimp [ε] at this ⊢
          norm_num at this ⊢; linarith
  have hψcontinuous (j : ℕ) : Continuous (ψ j) :=
    continuous_const.mul ((hdata j).1.continuous)
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) :=
    HasCompactSupport.of_support_subset_isCompact hScompact (fun z hz =>
      hψsupport j (subset_tsupport (f := ψ j) hz))
  have hψΩ (j : ℕ) : tsupport (ψ j) ⊆ Ω := (hψsupport j).trans hSΩ
  have hψanti (j : ℕ) (z : PParabolic.Space n × ℝ) : ψ (j+1) z ≤ ψ j z := by
    dsimp [ψ]
    calc
      (1 + ε (j+1)) * h (j+1) z ≤ (1 + ε j) * h (j+1) z :=
        mul_le_mul_of_nonneg_right (by linarith [hεanti (Nat.le_succ j)])
          ((hdata (j+1)).2.2.2.2 z).1
      _ ≤ (1 + ε j) * h j z :=
        mul_le_mul_of_nonneg_left (hanti z (Nat.le_succ j)) (by linarith [hεpos j])
  have hψK (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ d.compactSet) : 1 ≤ ψ j z := by
    have hone : h j z = 1 := by
      simpa only [Set.mem_ofPred_eq] using interior_subset ((hdata j).2.2.2.1 hz)
    simp [ψ, hone]
    linarith [hεpos j]
  have hψevent : ∀ V, IsOpen V → d.compactSet ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V := by
    intro V hV hKV
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hevent V hV hKV)
    exact ⟨N, fun j hj => (tsupport_mul_subset_right.trans (hN j hj))⟩
  have hψtail : ∀ δ > 0, ∃ N, ∀ j, N ≤ j →
      ∀ z ∈ Ω, ψ j z ≤ 1 + δ := by
    intro δ hδ
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      (hεlimit.eventually (Iio_mem_nhds hδ))
    refine ⟨N,?_⟩
    intro j hj z hz
    calc
      ψ j z ≤ 1 + ε j := by
        dsimp [ψ]
        calc
          (1+ε j)*h j z ≤ (1+ε j)*1 :=
            mul_le_mul_of_nonneg_left ((hdata j).2.2.2.2 z).2 (by linarith [hεpos j])
          _ = 1+ε j := by ring
      _ ≤ 1+δ := by linarith [hN j hj]
  have hSource (j : ℕ) :
      ∃ Uj : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn Uj (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p Ω Uj ∧
        (∀ z ∈ Ω, 0 ≤ Uj z ∧ Uj z ≤ 2 ∧ ψ j z ≤ Uj z) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall d.radius), Uj (x,d.bottom) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall d.radius), ∀ t ∈ Ici d.bottom, Uj (x,t) = 0) ∧
        (∀ T, d.bottom < T → ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
              fun x => Uj (x,t)) ∧
        PParabolic.IsWeakSolution p (Ω \ tsupport (ψ j)) Uj ∧
        PParabolic.IsSuperparabolic p Ω (fun z => (Uj z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω, (Uj z : EReal) ≤ v z) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ PParabolic.euclideanBall d.radius,
          ∀ t ∈ Ioo d.bottom (d.bottom+δ), Uj (x,t)=0) := by
    obtain ⟨Uj,hcont,hweak,hrange,hbottom,hlateral,htrace,_hcontact,hoff,hsuper,hmin,_hred,hstrip,_hdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp d.radius d.bottom 2
        d.radius_pos (by norm_num) (ψ j) (hψcontinuous j) (hψcompact j) (hψΩ j)
        (hψbounds j)
    exact ⟨Uj,hcont,hweak,hrange,hbottom,hlateral,htrace,hoff,hsuper,hmin,hstrip⟩
  choose U hUcont hUweak hUrange hUbottom hUlateral hUtrace hUoff hUsuper hUmin hUstrip using hSource
  have hUleast (j : ℕ) (v : PParabolic.Space n × ℝ → EReal)
      (hv : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j)) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (U j z : EReal) ≤ v z := hUmin j v hv z hz
  have hUmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U (j+1) z ≤ U j z := by
    apply EReal.coe_le_coe_iff.mp
    apply hUleast (j+1) _ _ z hz
    refine ⟨hUsuper j,?_⟩
    intro y hy
    refine ⟨EReal.coe_le_coe_iff.mpr ((hUrange j y hy).1),?_⟩
    exact EReal.coe_le_coe_iff.mpr ((hψanti j y).trans (hUrange j y hy).2.2)
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => U j z)
  have hPointwiseLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    have hbdd : BddBelow (Set.range fun j => U j z) := by
      refine ⟨0,?_⟩
      rintro y ⟨j,rfl⟩
      exact (hUrange j z hz).1
    change Tendsto (fun j => U j z) atTop (𝓝 (⨅ j, U j z))
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun j => hUmono j z hz) hbdd
  have hBoundsAE (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ 2 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hUrange j z hz).1,(hUrange j z hz).2.1⟩
  have hLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hPointwiseLimit z hz
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  have hG (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j) :=
    Classical.choose_spec ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  obtain ⟨H,hRawLimit,hLimitData⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ 2 U G W hG hBoundsAE hLimitAE
  obtain ⟨μ,ν,hμloc,hμreg,hνregular,hμrep,hνrep,hνtendsto,hMass⟩ := hLimitData.2
  have hKS : d.compactSet ⊆ S := by
    intro z hz
    have hone : h 0 z = 1 := by
      simpa only [Set.mem_ofPred_eq] using interior_subset ((hdata 0).2.2.2.1 hz)
    have hts : z ∈ tsupport (h 0) := by
      apply subset_tsupport
      change h 0 z ≠ 0
      rw [hone]
      norm_num
    exact (hdata 0).2.2.1 hts
  have htimeCompact : IsCompact (Prod.snd '' S) := hScompact.image continuous_snd
  let c : ℝ := max d.top (sSup (Prod.snd '' S) + 1)
  have hSbelow : ∀ z ∈ S, z.2 < c := by
    intro z hz
    have hle : z.2 ≤ sSup (Prod.snd '' S) :=
      le_csSup htimeCompact.bddAbove ⟨z,hz,rfl⟩
    dsimp [c]
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hbc : d.bottom < c := by
    dsimp [c]
    exact lt_of_lt_of_le d.bottom_lt_top (le_max_left _ _)
  have hKtime : ∀ z ∈ d.compactSet, z.2 < c :=
    fun z hz => hSbelow z (hKS hz)
  let ψK : PParabolic.Space n × ℝ → ℝ := d.compactSet.indicator (fun _ => 1)
  have hψKbounds : ∀ z ∈ Ω, 0 ≤ ψK z ∧ ψK z ≤ 1 := by
    intro z hz
    by_cases hmem : z ∈ d.compactSet <;> simp [ψK,hmem]
  have hEnv := PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
    p Ω hΩ 1 (by norm_num) ψK hψKbounds
  have hBal (z : Ω) :
      PParabolic.boundedBalayage p Ω ψK 1 z.val =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z.val := by
    calc
      PParabolic.boundedBalayage p Ω ψK 1 z.val =
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK) z.val :=
        hEnv z.val z.property
      _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z.val := by
        simp [PParabolic.balayage,Ω,PParabolic.Capacity.continuation,d₁,PParabolic.Capacity.obstacle,ψK]
  have hPbal (z : Ω) : (P z.val : EReal) =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z.val := by
    simpa only [P,PParabolic.Capacity.reducedContinuation] using hredCoe z
  obtain ⟨uSource,μSource,hRawSource,hSourceAE,hWE8AE,
      hμSourceLoc,hμSourceReg,hμSourceRep,hμSourceEq⟩ :=
    PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_e8_source_measure_identification
      hn p hp Ω hΩ 1 (by norm_num) d.compactSet hKΩ ψ hψK hψevent hψtail
      U U (fun _ => Filter.Eventually.of_forall fun _ => rfl)
      (fun j z hz => ⟨(hUrange j z hz).1,(hUrange j z hz).2.2⟩)
      hUsuper hUmin H hRawLimit μ hμloc hμreg hμrep
  have hWPae : W =ᵐ[volume.restrict Ω] P := by
    filter_upwards [hWE8AE,ae_restrict_mem hΩ.measurableSet] with z hWbal hz
    have hcast : (W z : EReal) = (P z : EReal) := by
      calc
        (W z : EReal) = PParabolic.boundedBalayage p Ω ψK 1 z := by
          simpa only [W,ψK] using hWbal
        _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z := hBal ⟨z,hz⟩
        _ = (P z : EReal) := (hPbal ⟨z,hz⟩).symm
    exact EReal.coe_injective hcast
  have hRawP : PParabolic.IsWeakSupersolutionWith p Ω P H :=
    Wiener.Capacity.raw_supersolution_congr_ae_open hRawLimit hWPae
  have hHP : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P H := hRawP.1.coherent
  have hμrepP : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) =
        ∫ z : Ω, φ.val z.val ∂μ := by
    intro φ
    have hIntAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val =ᵐ[volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val := by
      filter_upwards [hWPae] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
    refine ⟨(hμrep φ).1.congr hIntAE, ?_⟩
    calc
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) =
          ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val z := (integral_congr_ae hIntAE).symm
      _ = ∫ z : Ω, φ.val z.val ∂μ := (hμrep φ).2.2
  obtain ⟨μUnique,hμUnique,hμUniqueSpec⟩ :=
    PParabolic.existsUnique_rieszMeasure p Ω hΩ P hPweak
  have hμPBase : IsLocallyFiniteMeasure μP ∧ Measure.Regular μP ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : Ω, φ.val z.val ∂μP :=
    ⟨hμPloc,hμPreg,G_P,hG_P,hμPrep⟩
  have hμBase : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : Ω, φ.val z.val ∂μ :=
    ⟨hμloc,hμreg,H,hHP,hμrepP⟩
  have hμeqP : μ = μP :=
    (hμUniqueSpec μ hμBase).trans (hμUniqueSpec μP hμPBase).symm
  have hνSupport (j : ℕ) :
      (ν j).support ⊆ {z : Ω | z.val ∈ tsupport (ψ j)} := by
    let : IsLocallyFiniteMeasure (ν j) := (hνregular j).1
    let : Measure.Regular (ν j) := (hνregular j).2
    have hoff := Wiener.Capacity.weak_solution_off_source_integral_zero p Ω hΩ (U j) (G j)
      (hG j).1.coherent (tsupport (ψ j))
      (isClosed_tsupport (ψ j)) (hUoff j)
    exact PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation p hn Ω hΩ
      (U j) (G j) (ν j) (fun φ => (hνrep j φ).2.2)
      (tsupport (ψ j)) (isClosed_tsupport (ψ j)) hoff
  have hνS (j : ℕ) : (ν j).support ⊆ {z : Ω | z.val ∈ S} := by
    intro z hz
    exact hψsupport j (hνSupport j hz)
  let SΩ : Set Ω := {z | z.val ∈ S}
  let fS : S → Ω := fun z => ⟨z.val,hSΩ z.property⟩
  have hfS : Continuous fS := by fun_prop
  have hrangeS : Set.range fS = SΩ := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hSΩcompact : IsCompact SΩ := by
    rw [← hrangeS]
    exact @isCompact_range S Ω inferInstance inferInstance
      (isCompact_iff_compactSpace.mp hScompact) fS hfS
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνregular j).1
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνregular j).2
  obtain ⟨_hμS,_hμSnull,_hνfinite,_hμfinite,hMassLimit,_hχ⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Ω hΩ ν μ SΩ hSΩcompact hνS hνtendsto
  let : IsLocallyFiniteMeasure μP := hμPloc
  let : Measure.Regular μP := hμPreg
  have hPAEK : ∀ᵐ z ∂μP, z ∈ KΩ := by
    filter_upwards [μP.support_mem_ae_of_regular] with z hz
    exact hμPsupport hz
  have hμPK : μP KΩ = μP Set.univ := by
    apply measure_congr
    filter_upwards [hPAEK] with z hz
    exact propext (iff_of_true hz (Set.mem_univ z))
  have hMassToP : Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μP KΩ)) := by
    simpa only [hμeqP,hμPK] using hMassLimit
  have hUpperEach : ∀ ν₀ ∈ A, ∀ j : ℕ, ν₀ KΩ ≤ (ν j) Set.univ := by
    intro ν₀ hν₀ j
    rcases hν₀ with ⟨hν₀loc,hν₀reg,hν₀support,v,hvbound,hvweak,hvcanon,Gν,hGν,hν₀rep⟩
    let : IsLocallyFiniteMeasure ν₀ := hν₀loc
    let : Measure.Regular ν₀ := hν₀reg
    have hvbound' : ∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ 1 := by
      intro z hz
      exact hvbound ⟨z,hz⟩
    have hUcontΩ (j : ℕ) : ContinuousOn (U j) Ω :=
      (hUcont j).mono (fun z hz => ⟨subset_closure hz.1,Set.mem_Ici.mpr hz.2.le⟩)
    have hUcontFinite (j : ℕ) (T : ℝ) (_hT : d.bottom < T) :
        ContinuousOn (U j) (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom T) :=
      (hUcont j).mono (fun z hz => ⟨hz.1,Set.mem_Ici.mpr hz.2.1⟩)
    have hUbound (j : ℕ) : ∃ M : ℝ, ∀ z ∈ Ω, 0 ≤ U j z ∧ U j z ≤ M := by
      refine ⟨2,?_⟩
      intro z hz
      exact ⟨(hUrange j z hz).1,(hUrange j z hz).2.1⟩
    have hgap (j : ℕ) :
        (1 : EReal) < ⨅ z : d.compactSet, (U j z.val : EReal) := by
      have hpoint (z : d.compactSet) : 1 + ε j ≤ U j z.val := by
        have hone : h j z.val = 1 := by
          simpa only [Set.mem_ofPred_eq] using interior_subset ((hdata j).2.2.2.1 z.property)
        have hψ : ψ j z.val = 1 + ε j := by simp [ψ,hone]
        rw [← hψ]
        exact (hUrange j z.val (hKΩ z.property)).2.2
      have hInf : ((1 + ε j : ℝ) : EReal) ≤
          ⨅ z : d.compactSet, (U j z.val : EReal) :=
        le_iInf fun z => EReal.coe_le_coe_iff.mpr (hpoint z)
      exact (EReal.coe_lt_coe_iff.mpr (by linarith [hεpos j])).trans_le hInf
    have hνjHom (j : ℕ) : ∀ T : ℝ, c < T →
        PParabolic.IsWeakSolution p (PParabolic.euclideanBall d.radius ×ˢ Ioo c T) (U j) := by
      let : IsLocallyFiniteMeasure (ν j) := (hνregular j).1
      let : Measure.Regular (ν j) := (hνregular j).2
      exact Wiener.Capacity.represented_measure_homogeneous_after_support hn p d.radius d.bottom
        (U j) (ν j) (hνregular j).1 (hνregular j).2 (hUweak j).1 (G j)
        (hG j).1.coherent (fun φ => (hνrep j φ).2.2)
        (tsupport (ψ j)) (isClosed_tsupport (ψ j)) (hνSupport j) c
        (fun z hz => hSbelow z (hψsupport j hz)) hbc
    have hmin := PParabolic.Capacity.Internal.Capacity.mass_minimum_source hn p hp d.radius d.bottom c d.radius_pos hbc
      d.compactSet d.isCompact hKΩ (U j) v (hUcontΩ j) (hUsuper j) (hUbound j)
      (hgap j) (hUcontFinite j) (hUbottom j)
      (fun T hT x hx t ht => hUlateral j x hx t ht.1) (hνjHom j)
      hvweak hvcanon hvbound'
    rcases hmin with ⟨μU,μv,hμUloc,hμUreg,hμvloc,hμvreg,
      hμUrep,hμvrep,hμUuniq,hμvuniq,hμminimum⟩
    have hνv : ν₀ = μv := hμvuniq ν₀
      ⟨hν₀loc,hν₀reg,Gν,hGν,hν₀rep⟩
    have hνjBase : IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ∃ G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (U j) G' ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G' φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G' φ.val z) =
              ∫ z : Ω, φ.val z.val ∂(ν j) := by
      refine ⟨(hνregular j).1,(hνregular j).2,G j,(hG j).1.coherent,?_⟩
      intro φ
      exact ⟨(hνrep j φ).1,(hνrep j φ).2.2⟩
    have hνjEqU : (ν j) = μU := hμUuniq (ν j) hνjBase
    calc
      ν₀ KΩ = μv KΩ := congrArg (fun ρ : Measure Ω => ρ KΩ) hνv
      _ ≤ μU Set.univ := hμminimum
      _ = (ν j) Set.univ := (congrArg (fun ρ : Measure Ω => ρ Set.univ) hνjEqU).symm
  have hUpper : ∀ ν₀ ∈ A, ν₀ KΩ ≤ μP KΩ := by
    intro ν₀ hν₀
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hMassToP
    exact Filter.Eventually.of_forall fun j => hUpperEach ν₀ hν₀ j
  refine ⟨μP,hμPloc,hμPreg,⟨G_P,hG_P,hμPrep⟩,hμPsupport,hPmem,hUpper,?_⟩
  apply le_antisymm
  · exact le_sSup ⟨μP,hPmem,rfl⟩
  · apply sSup_le
    intro m hm
    rcases hm with ⟨ν₀,hν₀,hm⟩
    rw [hm]
    exact hUpper ν₀ hν₀


open Wiener.LocalEnergy.Weak

/-- A bounded solution of a nonnegative measure-source equation has a
real canonical representative with the same physical gradient and source.
No time-continuous path is required. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.bounded_measure_source_real_canonical {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b : ℝ) (hR : 0 < R) (u : PParabolic.Space n × ℝ → ℝ)
    (ν : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b))
    (hνloc : IsLocallyFiniteMeasure ν) (hνreg : Measure.Regular ν)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u G)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
        (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b)) ∧
      Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b => φ.val z.val) ν ∧
      (∫ z in PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, φ.val z.val ∂ν)
    (hbound : ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      0 ≤ u z ∧ u z ≤ 1) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      u =ᵐ[volume.restrict Ω] v ∧
      (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ 1) ∧
      PParabolic.IsWeakSupersolution p Ω v ∧
      (∀ z : Ω, PParabolic.essLiminf Ω v z = (v z.val : EReal)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) = ∫ z : Ω, φ.val z.val ∂ν := by
  classical
  dsimp only
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨hweak, _habs, _huniq, w, hrep, _hsuper⟩ :=
    PParabolic.Capacity.Internal.Necessity.bounded_measure_source_canonical_representative hn p hp R b hR u ν
      hνloc hνreg hlocal G hG (fun φ => (hsource φ).2.2) hbound
  have hlower : ∀ z ∈ Ω, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Ω).restrict V, m ≤ u y := by
    intro z hz
    refine ⟨Ω, hΩ.mem_nhds hz, 0, ?_⟩
    exact ae_restrict_of_ae (hbound.mono fun _ hy => hy.1)
  have hRepAE := (PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_representative_source hn p Ω hΩ u hweak hlower).2.2
  have hwBounds (z : Ω) : (0 : EReal) ≤ w z.val ∧ w z.val ≤ (1 : EReal) := by
    rw [hrep z]
    exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae Ω u z 0
      (hbound.mono fun _ hy => hy.1),
      PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae Ω hΩ u z 1
        (hbound.mono fun _ hy => hy.2)⟩
  let v : PParabolic.Space n × ℝ → ℝ := fun z => (w z).toReal
  have hcast (z : Ω) : (v z.val : EReal) = w z.val := by
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top 1) (hwBounds z).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hwBounds z).1))
  have huv : u =ᵐ[volume.restrict Ω] v := by
    filter_upwards [hRepAE, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    apply EReal.coe_injective
    calc
      (u z : EReal) = PParabolic.essLiminf Ω u ⟨z,hzΩ⟩ := (hz hzΩ).symm
      _ = w z := (hrep ⟨z,hzΩ⟩).symm
      _ = (v z : EReal) := (hcast ⟨z,hzΩ⟩).symm
  have hvbound : ∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ 1 := by
    intro z hz
    have h := hwBounds ⟨z,hz⟩
    rw [← hcast ⟨z,hz⟩] at h
    exact ⟨EReal.coe_le_coe_iff.mp h.1, EReal.coe_le_coe_iff.mp h.2⟩
  have hvweak : PParabolic.IsWeakSupersolution p Ω v :=
    PParabolic.IsWeakSupersolution.congr_ae_open p Ω hΩ u v hweak huv
  have hvcanon (z : Ω) : PParabolic.essLiminf Ω v z = (v z.val : EReal) := by
    calc
      PParabolic.essLiminf Ω v z =
          PParabolic.essLiminf Ω u z :=
        (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Ω huv z).symm
      _ = w z.val := (hrep z).symm
      _ = (v z.val : EReal) := (hcast z).symm
  have hGv : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G := by
    refine ⟨hG.1, ?_⟩
    intro D hD a c hac hcompact hsub
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono (subset_closure.trans hsub) le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hcompact hsub))
      (huv.filter_mono (ae_mono hmeasure)) EventuallyEq.rfl)
  refine ⟨v, huv, hvbound, hvweak, hvcanon, hGv, ?_⟩
  intro φ
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict Ω] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val := by
    filter_upwards [huv] with z hz
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
  refine ⟨(hsource φ).1.congr heq, (hsource φ).2.1, ?_⟩
  calc
    (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
        ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := (integral_congr_ae heq).symm
    _ = ∫ z : Ω, φ.val z.val ∂ν := (hsource φ).2.2


/-- Source-admissible Radon measures with a bounded zero-data weak solution,
The zero initial value is the strong L² trace through admissible times. -/
@[expose] def _root_.PParabolic.Capacity.admissibleSources {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    Set (Measure (PParabolic.Capacity.continuation d)) :=
  {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
    ν.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
    ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ z : PParabolic.Capacity.continuation d, 0 ≤ u z.val ∧ u z.val ≤ 1) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) u G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        Integrable (fun z : PParabolic.Capacity.continuation d => φ.val z.val) ν ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂ν) ∧
      (Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0)) ∧
      (∀ T : ℝ, ∀ _hbt : d.bottom < T,
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
              fun x => u (x,t))}


/-- The exact compact potential attains the supremum over the source
zero-data admissible measures. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compactPotential_unit_capacity_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let Ω := PParabolic.Capacity.continuation d₁
    let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
    ∃ μ : Measure Ω,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      μ ∈ PParabolic.Capacity.admissibleSources p d₁ ∧
      (∀ ν ∈ PParabolic.Capacity.admissibleSources p d₁, ν KΩ ≤ μ KΩ) ∧
      μ KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ PParabolic.Capacity.admissibleSources p d₁, m = ν KΩ} := by
  classical
  dsimp only
  let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
  let Ω := PParabolic.Capacity.continuation d₁
  let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
  let A : Set (Measure Ω) := {ν : Measure Ω |
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        (∀ z : Ω, 0 ≤ v z.val ∧ v z.val ≤ 1) ∧
        PParabolic.IsWeakSupersolution p Ω v ∧
        (∀ z : Ω, PParabolic.essLiminf Ω v z = (v z.val : EReal)) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) = ∫ z : Ω, φ.val z.val ∂ν}
  have hmass := PParabolic.Capacity.Internal.Capacity.compactPotential_canonical_source_mass_identity hn p hp d
  change ∃ μ : Measure Ω, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
    (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
    μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧ μ ∈ A ∧
    (∀ ν ∈ A, ν KΩ ≤ μ KΩ) ∧
    μ KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} at hmass
  obtain ⟨μ,hμloc,hμreg,⟨G,hG,hμrep⟩,hμsupport,_hμA,hupper,_hsup⟩ := hmass
  have hProps := PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d₁
  rcases hProps with ⟨hPweak,hPbounds,_hμP,hPtrace,hPstrip,_hPoff,_hPlateral⟩
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨ε,hε,hzero⟩ := hPstrip
  have hnear : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top,
      t ∈ Ioo d.bottom (d.bottom + ε) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin d.bottom d.top)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_add_of_pos_right d.bottom hε))]
      with t ht hte
    exact ⟨ht.1,hte⟩
  have hinitial : Tendsto (fun t : ℝ => eLpNorm (fun x => P (x,t)) 2
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hnear] with t ht
    have he : (fun x => P (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx
      exact hzero x hx t ht
    rw [eLpNorm_congr_ae he]
    change 0 = eLpNorm (0 : PParabolic.Space n → ℝ) 2 _
    simp
  have hμad : μ ∈ PParabolic.Capacity.admissibleSources p d₁ := by
    let : IsLocallyFiniteMeasure μ := hμloc
    refine ⟨hμloc,hμreg,hμsupport,P,G,?_,hPweak.1,hG,?_,hinitial,hPtrace⟩
    · intro z
      exact hPbounds z.val z.property
    · intro φ
      exact ⟨(hμrep φ).1, PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ,
        (hμrep φ).2⟩
  have hsub : ∀ ν ∈ PParabolic.Capacity.admissibleSources p d₁, ν ∈ A := by
    intro ν hν
    rcases hν with ⟨hνloc,hνreg,hνsupport,u,H,hbound,hlocal,hH,hsource,_hinit,_htrace⟩
    have hboundAE : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ u z ∧ u z ≤ 1 := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      exact hbound ⟨z,hz⟩
    obtain ⟨v,_huv,hvbound,hvweak,hvcanon,hHv,hvsource⟩ :=
      PParabolic.Capacity.Internal.Capacity.bounded_measure_source_real_canonical hn p hp d.radius d.bottom d.radius_pos
        u ν hνloc hνreg hlocal H hH hsource hboundAE
    refine ⟨hνloc,hνreg,hνsupport,v,?_,hvweak,hvcanon,H,hHv,?_⟩
    · intro z
      exact hvbound z.val z.property
    · intro φ
      exact ⟨(hvsource φ).1,(hvsource φ).2.2⟩
  have hupper' : ∀ ν ∈ PParabolic.Capacity.admissibleSources p d₁, ν KΩ ≤ μ KΩ := by
    intro ν hν
    exact hupper ν (hsub ν hν)
  refine ⟨μ,hμloc,hμreg,⟨G,hG,hμrep⟩,hμsupport,hμad,hupper',?_⟩
  apply le_antisymm
  · exact le_sSup ⟨μ,hμad,rfl⟩
  · apply sSup_le
    rintro m ⟨ν,hν,rfl⟩
    exact hupper' ν hν

end Wiener.Capacity
