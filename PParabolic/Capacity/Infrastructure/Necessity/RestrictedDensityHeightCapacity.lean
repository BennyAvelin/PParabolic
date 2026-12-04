/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionContinuationBound
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
public import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Equation.Weak.Trace.Coherence
public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.Perron.Capacity.BoundedMeasureCanonicalHeight
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Capacity.CompactCapacityHeightConsistency
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

section

open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal

namespace Wiener.Necessity
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Replacement
open Wiener.LocalEnergy.Weak.Trace

/-- The literal restricted density defines a finite regular measure on the
open source carrier, with the source compact support and mass. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.source_restricted_density_measure_source {n : ℕ}
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : IntegrableOn f K volume)
    (hf0 : ∀ᵐ z ∂volume.restrict K, 0 ≤ f z) :
    let F := PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (F z)))
    ν Set.univ < ⊤ ∧ IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ K} ∧
      ν Set.univ = ν (Subtype.val ⁻¹' K) ∧
      ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) ∧
      (Measurable f → ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z : Ω, φ.val z.val ∂ν) = ∫ z in Ω, F z * φ.val z) := by
  classical
  dsimp only
  let F := PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f
  let ρ : Measure (PParabolic.Space n × ℝ) :=
    volume.withDensity (fun z => ENNReal.ofReal (F z))
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) ρ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hFint : Integrable F volume := by
    simpa only [F, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity] using hf.integrable_indicator hKm
  have hF0 : ∀ᵐ z ∂volume, 0 ≤ F z := by
    have hpos := (ae_restrict_iff' hKm).mp hf0
    filter_upwards [hpos] with z hz
    by_cases hzK : z ∈ K
    · simpa [F, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hzK] using hz hzK
    · simp [F, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hzK]
  have hρfinite : ρ Set.univ < ⊤ := by
    change (volume.withDensity (fun z => ENNReal.ofReal (F z))) Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hFint hF0]
    exact ENNReal.ofReal_lt_top
  have hρoff : ρ Kᶜ = 0 := by
    change (volume.withDensity (fun z => ENNReal.ofReal (F z))) Kᶜ = 0
    rw [withDensity_apply _ hKm.compl]
    have heq : (fun z => ENNReal.ofReal (F z)) =ᵐ[volume.restrict Kᶜ] fun _ => 0 := by
      filter_upwards [ae_restrict_mem hKm.compl] with z hz
      have hzK : z ∉ K := hz
      simp [F, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hzK]
    rw [lintegral_congr_ae heq]
    simp
  have hEmb : MeasurableEmbedding (Subtype.val : Ω → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hΩ.measurableSet
  have hνfinite : ν Set.univ < ⊤ := by
    change Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) ρ Set.univ < ⊤
    rw [Measure.comap_apply _ hEmb.injective
      (fun _ hs => hEmb.measurableSet_image' hs) ρ MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) hρfinite
  let : IsFiniteMeasure ν := ⟨hνfinite⟩
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hloc : IsLocallyFiniteMeasure ν := inferInstance
  have hreg : Measure.Regular ν :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hνoff : ν (Subtype.val ⁻¹' K)ᶜ = 0 := by
    have hm : MeasurableSet ((Subtype.val ⁻¹' K : Set Ω)ᶜ) :=
      (hKm.preimage hEmb.measurable).compl
    change Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) ρ
      (Subtype.val ⁻¹' K)ᶜ = 0
    rw [Measure.comap_apply _ hEmb.injective
      (fun _ hs => hEmb.measurableSet_image' hs) ρ hm]
    apply measure_mono_null _ hρoff
    rintro z ⟨x, hx, rfl⟩
    exact hx
  have hνae : ∀ᵐ z ∂ν, z.val ∈ K := by
    exact (ae_iff).2 hνoff
  have hνsupport : ν.support ⊆ {z : Ω | z.val ∈ K} := by
    intro z hz
    by_contra hzK
    have hV : IsOpen {z : Ω | z.val ∉ K} :=
      hK.isClosed.isOpen_compl.preimage continuous_subtype_val
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨_, hV.mem_nhds hzK, hνoff⟩) hz
  have hνfull : ν (Subtype.val ⁻¹' K) = ν Set.univ := by
    apply measure_congr
    filter_upwards [hνae] with z hz
    exact propext (iff_of_true hz (Set.mem_univ z))
  have hνmass : ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) := by
    have hm : MeasurableSet (Subtype.val ⁻¹' K : Set Ω) := hKm.preimage hEmb.measurable
    have himage : (Subtype.val : Ω → PParabolic.Space n × ℝ) '' (Subtype.val ⁻¹' K) = K := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hz
        exact ⟨⟨z, hKΩ hz⟩, hz, rfl⟩
    change Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) ρ (Subtype.val ⁻¹' K) = _
    rw [Measure.comap_apply _ hEmb.injective
      (fun _ hs => hEmb.measurableSet_image' hs) ρ hm, himage]
    change (volume.withDensity (fun z => ENNReal.ofReal (F z))) K = _
    rw [withDensity_apply _ hKm]
    have heq : (fun z => ENNReal.ofReal (F z)) =ᵐ[volume.restrict K]
        fun z => ENNReal.ofReal (f z) := by
      filter_upwards [ae_restrict_mem hKm] with z hz
      simp [F, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hz]
    rw [lintegral_congr_ae heq]
    exact (ofReal_integral_eq_lintegral_ofReal hf hf0).symm
  refine ⟨hνfinite, hloc, hreg, hνsupport, hνfull.symm, hνmass, ?_⟩
  intro hfm φ
  let : IsLocallyFiniteMeasure ν := hloc
  refine ⟨PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest ν φ, ?_⟩
  have hFmeas : Measurable F := by
    simpa only [F, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity] using hfm.indicator hKm
  have hDmeas : Measurable (fun z => ENNReal.ofReal (F z)) :=
    ENNReal.measurable_ofReal.comp hFmeas
  have hDtop : ∀ᵐ z ∂volume, ENNReal.ofReal (F z) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hφzero (z : PParabolic.Space n × ℝ) (hz : z ∉ Ω) : φ.val z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (φ.property.2.2 h))
  calc
    (∫ z : Ω, φ.val z.val ∂ν) =
        ∫ z, φ.val z ∂Measure.map (Subtype.val : Ω → PParabolic.Space n × ℝ) ν := by
      symm
      exact integral_map hEmb.measurable.aemeasurable φ.property.1.continuous.aestronglyMeasurable
    _ = ∫ z in Ω, φ.val z ∂ρ := by
      rw [show Measure.map (Subtype.val : Ω → PParabolic.Space n × ℝ) ν = ρ.restrict Ω by
        simpa only [ν, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hEmb.map_comap ρ]
    _ = ∫ z, φ.val z ∂ρ := setIntegral_eq_integral_of_forall_compl_eq_zero hφzero
    _ = ∫ z, F z * φ.val z ∂volume := by
      change (∫ z, φ.val z ∂volume.withDensity (fun z => ENNReal.ofReal (F z))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hDmeas hDtop]
      apply integral_congr_ae
      filter_upwards [hF0] with z hz
      simp [ENNReal.toReal_ofReal hz, smul_eq_mul]
    _ = ∫ z in Ω, F z * φ.val z := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [hφzero z hz, mul_zero]

private theorem source_restriction_path_and_density_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let F := PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (F z)))
    (ν Set.univ < ⊤ ∧ IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
       ν.support ⊆ {z : Ω | z.val ∈ K} ∧
       ν Set.univ = ν (Subtype.val ⁻¹' K) ∧
       ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) ∧
       (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
         Integrable (fun z : Ω => φ.val z.val) ν ∧
         (∫ z : Ω, φ.val z.val ∂ν) = ∫ z in Ω, F z * φ.val z)) ∧
    ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
    ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
      (∀ S hS, ∃ zS : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ dS : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS) zS dS) ∧
      (∀ S₁ hS₁ S₂ hS₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
        vS S₁ hS₁ ⟨t,htb,ht₁⟩ = vS S₂ hS₂ ⟨t,htb,ht₂⟩) ∧
      (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ S hS, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S => v t.val t.property.1) = vS S hS) ∧
        (∀ t hbt, t < bK → v t hbt = 0)) ∧
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hS (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0)
        (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl)) ∧
      (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ vS S hS t x ∧ vS S hS t x ≤ a) ∧
      (∀ S hS, ∃ zS : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ dS : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
            (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS) zS dS ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b S U G ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (vS S hS).interior t ∧
            (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (zS t).gradientLp) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S),
            (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) =
            ∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            tsupport φ.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S →
            (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y) = ∫ y : Ω, φ.val y.val ∂ν)) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hKΩ : K ⊆ Ω := by
    intro y hy
    have hk := hKQ hy
    exact ⟨hk.1, hk.2.1⟩
  have hKouter : K ⊆ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ := by
    intro y hy
    have hk := hKQ hy
    exact ⟨(subset_closure.trans hRclosure) hk.1, hb₀b.trans hk.2.1,
      hk.2.2.trans hcT₀⟩
  have hfK : ∀ᵐ y ∂((volume.prod volume).restrict K), 0 ≤ f y ∧ f y ≤ M :=
    (ae_restrict_iff' hK.isClosed.measurableSet).2
      (hf.mono (fun y hy hyK => hy (hKouter hyK)))
  have habs : ∀ᵐ y ∂((volume.prod volume).restrict K), |f y| ≤ M := by
    filter_upwards [hfK] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  let : IsFiniteMeasure ((volume.prod volume).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hmem : MemLp f (⊤ : ℝ≥0∞) ((volume.prod volume).restrict K) :=
    MemLp.of_bound hfm.aestronglyMeasurable M habs
  have hfinprod : IntegrableOn f K (volume.prod volume) :=
    (hmem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ⊤)).integrable le_rfl
  have hfin : IntegrableOn f K volume := by
    simpa only [Measure.volume_eq_prod] using hfinprod
  have hnonneg : ∀ᵐ y ∂volume.restrict K, 0 ≤ f y := by
    simpa only [Measure.volume_eq_prod] using hfK.mono (fun _ hy => hy.1)
  have hden := PParabolic.Capacity.Internal.Necessity.source_restricted_density_measure_source Ω hΩ K hK hKΩ f hfin hnonneg
  let hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  obtain ⟨bK, hbbK, hbKc, hmargin, vS, hsol, hwitness, hcompat, hcommon,
      hpost, hbounds⟩ := PParabolic.Capacity.Internal.Necessity.source_restriction_continuation_bound_source hn p hpStanding
    R₀ R b₀ b c T₀ M a hR hRclosure hb₀b hbc hcT₀ hM K hK hKQ f hfm hf
    P z d hP he hbound
  obtain ⟨_bK', _hb', _hc', _hmargin', _vS', hfamily', _hcompat', _hcommon',
      _hcompare', _hempty'⟩ :=
    PParabolic.Capacity.Internal.Necessity.source_restriction_on_original_outer_cylinder hn p hp R₀ R b₀ b c T₀ M a
      hR hRclosure hb₀b hbc hcT₀ hM K hK hKQ f hfm hf P z d hP he hbound
  refine ⟨⟨hden.1, hden.2.1, hden.2.2.1, hden.2.2.2.1,
    hden.2.2.2.2.1, hden.2.2.2.2.2.1, hden.2.2.2.2.2.2 hfm⟩,
    bK, hbbK, hbKc, hmargin, vS, hsol, hwitness, hcompat, hcommon, hpost, hbounds, ?_⟩
  intro S hS
  obtain ⟨zS, dS, hW⟩ := hwitness S hS
  have hreaction := (hfamily' S hS).1
  obtain ⟨U, G, hEnergy, hShare, hforcing, _hpositive⟩ :=
    hW.exists_forced_raw_joint_equation hp (hbc.trans hS) hreaction
  let Z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R) := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zS t)
  have hFull := hW.toFullEnergyWitness hp
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val)) Z dS := by
    filter_upwards [hW.2.2.2.2] with t ht
    intro v
    simpa only [Z, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  have hSigned (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S)) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) =
        ∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S := by
    have hsigned := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (hbc.trans hS) (vS S hS) Z dS hFull
      (fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val)) (hforcing ⊤)
      heq U G hEnergy (by simpa only [Z, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
        using hShare) φ
    calc
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) =
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b S :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall R) b S _).symm
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S,
          PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val) * φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b S := hsigned
      _ = ∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b S
          (fun y : PParabolic.Space n × ℝ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y)
  refine ⟨zS, dS, U, G, hW, hEnergy, hShare, hSigned, ?_⟩
  intro φ hφ
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S
  let φQ : PParabolic.Analysis.smoothTestSubmodule Q := ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
  have hQΩ : Q ⊆ Ω := fun _ hy => ⟨hy.1, hy.2.1⟩
  have hφzero (y : PParabolic.Space n × ℝ) (hy : y ∉ Q) : φ.val y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hφ h))
  have hWeakZero (y : PParabolic.Space n × ℝ) (hy : y ∉ Q) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U G φ.val (fun h => hy (hφ h))
  have hWeakGlobal : (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y) =
      ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hWeakZero y (fun h => hy (hQΩ h)))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hWeakZero).symm
  have hForceGlobal : (∫ y in Ω, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y) =
      ∫ y in Q, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y := by
    have hzero (y : PParabolic.Space n × ℝ) (hy : y ∉ Q) :
        PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y = 0 := by rw [hφzero y hy, mul_zero]
    calc
      _ = ∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hzero y (fun h => hy (hQΩ h)))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hCyl : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b S = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  calc
    (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y) = ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y := hWeakGlobal
    _ = ∫ y in Q, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y := by
      simpa only [φQ, hCyl] using hSigned φQ
    _ = ∫ y in Ω, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y := hForceGlobal.symm
    _ = ∫ y : Ω, φ.val y.val ∂(Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)))) :=
      ((hden.2.2.2.2.2.2 hfm) φ).2.symm

end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem coherent_value_glue {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [Countable ι] (μ : Measure α)
    (C : ι → Set α) (hC : ∀ i, MeasurableSet (C i)) (f : ι → α → E)
    (hf : ∀ i, AEStronglyMeasurable (f i) (μ.restrict (C i)))
    (heq : ∀ i j, f i =ᵐ[μ.restrict (C i ∩ C j)] f j) :
    ∃ G : α → E, AEStronglyMeasurable G (μ.restrict (⋃ i, C i)) ∧
      ∀ i, G =ᵐ[μ.restrict (C i)] f i := by
  classical
  let G : α → E := fun y => if h : ∃ i, y ∈ C i then f h.choose y else 0
  have hG (j : ι) : G =ᵐ[μ.restrict (C j)] f j := by
    have hall : ∀ᵐ y ∂μ, ∀ i, y ∈ C j ∩ C i → f j y = f i y :=
      ae_all_iff.mpr (fun i => (ae_restrict_iff' ((hC j).inter (hC i))).mp (heq j i))
    apply (ae_restrict_iff' (hC j)).mpr
    filter_upwards [hall] with y hy hyj
    have hx : ∃ i, y ∈ C i := ⟨j, hyj⟩
    simp only [G, dif_pos hx]
    exact (hy hx.choose ⟨hyj, hx.choose_spec⟩).symm
  refine ⟨G, aestronglyMeasurable_iUnion_iff.mpr (fun i => (hf i).congr (hG i).symm), hG⟩

private theorem ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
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

/-- Compatible finite-horizon energy representatives determine one measurable
continuation-cylinder value, equal to each actual horizon representative. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_measurable_glue {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b c : ℝ)
    (P : ∀ T : ℝ, c < T → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hcompat : ∀ T₁ h₁ T₂ h₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
      P T₁ h₁ ⟨t,htb,ht₁⟩ = P T₂ h₂ ⟨t,htb,ht₂⟩)
    (U : ∀ T : ℝ, c < T → PParabolic.Space n × ℝ → ℝ)
    (hUm : ∀ T hT, AEStronglyMeasurable (U T hT) (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hshare : ∀ T hT, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U T hT (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P T hT).interior t) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)) ∧
      ∀ T hT, u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] U T hT := by
  classical
  let top : ℕ → ℝ := fun i => c + (i : ℝ) + 1
  have ht (i : ℕ) : c < top i := by dsimp [top]; have := Nat.cast_nonneg (α := ℝ) i; linarith
  let C : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.spaceTimeCylinder D b (top i)
  let V : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => U (top i) (ht i)
  have hC (i : ℕ) : MeasurableSet (C i) := (hD.prod isOpen_Ioo).measurableSet
  have hV (i : ℕ) : AEStronglyMeasurable (V i) (volume.restrict (C i)) := hUm _ _
  have hpair : ∀ T₁ h₁ T₂ h₂, T₁ ≤ T₂ →
      U T₁ h₁ =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T₁)] U T₂ h₂ := by
    intro T₁ h₁ T₂ h₂ hle
    have hsub : PParabolic.spaceTimeCylinder D b T₁ ⊆ PParabolic.spaceTimeCylinder D b T₂ := fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le hle⟩
    have hm₂ := (hUm T₂ h₂).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hs₂ := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (le_refl b) hle).ae (hshare T₂ h₂)
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁,
        (fun x => U T₁ h₁ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U T₂ h₂ (x,t.val)) := by
      filter_upwards [hshare T₁ h₁, hs₂] with t h₁s h₂s
      have hp := hcompat T₁ h₁ T₂ h₂ t.val t.property.1.le t.property.2.le (t.property.2.le.trans hle)
      have hp' : (P T₁ h₁).interior t = (P T₂ h₂).interior (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion (le_refl b) hle t) := hp
      exact h₁s.trans (hp' ▸ h₂s.symm)
    have hl := Wiener.Necessity.ae_cylinder_le_of_sections D b T₁ _ _ (hUm T₁ h₁) hm₂ (hs.mono fun _ ht => ht.mono fun _ hx => hx.le)
    have hr := Wiener.Necessity.ae_cylinder_le_of_sections D b T₁ _ _ hm₂ (hUm T₁ h₁) (hs.mono fun _ ht => ht.mono fun _ hx => hx.ge)
    filter_upwards [hl,hr] with _ hl hr
    exact le_antisymm hl hr
  have hpairV (i j : ℕ) : V i =ᵐ[volume.restrict (C i ∩ C j)] V j := by
    rcases le_total (top i) (top j) with hij | hji
    · exact (hpair _ _ _ _ hij).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    · exact ((hpair _ _ _ _ hji).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).symm
  obtain ⟨u,hu,hVeq⟩ := Wiener.Necessity.coherent_value_glue volume C hC V hV hpairV
  have hcover : (⋃ i, C i) = D ×ˢ Ioi b := by
    ext z
    simp only [mem_iUnion, C, PParabolic.spaceTimeCylinder, mem_prod, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨i,hx,hb,_⟩; exact ⟨hx,hb⟩
    · rintro ⟨hx,hb⟩
      obtain ⟨i,hi⟩ := exists_nat_gt (z.2-c)
      exact ⟨i,hx,hb,by dsimp [top]; linarith⟩
  rw [hcover] at hu
  refine ⟨u,hu,?_⟩
  intro T hT
  obtain ⟨i,hi⟩ := exists_nat_gt (T-c)
  have hiT : T ≤ top i := by dsimp [top]; linarith
  have hsub : PParabolic.spaceTimeCylinder D b T ⊆ C i := fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le hiT⟩
  exact ((hVeq i).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))).trans
    ((hpair T hT (top i) (ht i) hiT).symm)
/-- A glued finite-energy value has local Sobolev energy and one coherent gradient. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b c : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (U : ∀ T : ℝ, c < T → PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (heq : ∀ T hT, u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] U T hT)
    (henergy : ∀ T hT, ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (U T hT) G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (D ×ˢ Ioi b) u ∧
      ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioi b) u G := by
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (D ×ˢ Ioi b) u := by
    refine ⟨hu,?_⟩
    intro E hE s t hst hcompact hsub
    let T := max c t + 1
    have hcT : c < T := by dsimp [T]; linarith [le_max_left c t]
    have htT : t < T := by dsimp [T]; linarith [le_max_right c t]
    have hcl : closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hQT : closure (PParabolic.spaceTimeCylinder E s t) ⊆ PParabolic.spaceTimeCylinder D b T := by
      intro z hz
      have hzΩ := hsub hz
      have hzt : z.2 ≤ t := by rw [hcl] at hz; exact hz.2.2
      exact ⟨hzΩ.1,hzΩ.2,hzt.trans_lt htT⟩
    by_cases hEn : E.Nonempty
    · obtain ⟨x₀,hx₀⟩ := hEn
      have ha : (x₀,s) ∈ closure (PParabolic.spaceTimeCylinder E s t) := by
        rw [hcl]; exact ⟨subset_closure hx₀, left_mem_Icc.mpr hst.le⟩
      have hleft := hQT ha
      have hED : E ⊆ D := by
        intro x hx
        have hmid : s < (s+t)/2 ∧ (s+t)/2 < t := by constructor <;> linarith
        have hm : (x,(s+t)/2) ∈ PParabolic.spaceTimeCylinder E s t := ⟨hx,hmid⟩
        exact (hQT (subset_closure hm)).1
      have hbounded : Bornology.IsBounded E :=
        (hcompact.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hst)
      obtain ⟨G,hG⟩ := henergy T hcT
      obtain ⟨w,hw,hrep⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hG) hED (fun _ hx =>
        ⟨hleft.2.1.trans hx.1,hx.2.trans htT⟩)))) hE hbounded)
      have huE : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t] U T hcT := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (heq T hcT).filter_mono (ae_mono (Measure.restrict_mono
          (subset_closure.trans hQT) le_rfl))
      have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections huE
      refine ⟨w,hw,?_⟩
      filter_upwards [hrep,hsections] with τ hr he
      have he' : (fun x => u (x,τ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] fun x => U T hcT (x,τ) := he
      exact hr.1.trans he'.symm
    · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEn
      subst E
      refine ⟨0,MemLp.zero,?_⟩
      have hsp : PParabolic.FunctionSpaces.spatialMeasure (∅ : Set (PParabolic.Space n)) = 0 := by simp [PParabolic.FunctionSpaces.spatialMeasure]
      filter_upwards with τ
      simp only [hsp, Filter.EventuallyEq, ae_zero, Filter.eventually_bot]
  obtain ⟨G,hGm,hGE,_hI,_huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p
    (hD.prod isOpen_Ioi) u hlocal
  exact ⟨hlocal,G,hGm,fun E hE s t hst hc hs => (hGE E hE s t hst hc hs).1⟩
private theorem glue_sections_of_cylinder_eq {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (heq : v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => w (x,t.val) := by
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
  have heqST : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => w (y.1,y.2.val) := by
    have heqC : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] w := by
      rw [hμ]
      exact heq
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => v y = w y)).2 heqC
  have heqMk : hvm.mk _ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] hwm.mk _ :=
    hvm.ae_eq_mk.symm.trans (heqST.trans hwm.ae_eq_mk)
  have hEqMkSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hvm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) (x,t) =
        hwm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val)) (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae heqMk)
  have hvmEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hvm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) (x,t) = v (x,t.val) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
        hvm.ae_eq_mk)] with t ht
    filter_upwards [ht] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hwmEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hwm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val)) (x,t) = w (x,t.val) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
        hwm.ae_eq_mk)] with t ht
    filter_upwards [ht] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  filter_upwards [hEqMkSections,hvmEq,hwmEq] with t ht hvt hwt
  filter_upwards [ht,hvt,hwt] with x hx hvx hwx
  exact hvx.symm.trans (hx.trans hwx)


/-- The glued value shares the original continuous energy path on almost every time slice. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_sections {n : ℕ} (D : Set (PParabolic.Space n)) (b c : ℝ)
    (P : ∀ T : ℝ, c < T → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U : ∀ T : ℝ, c < T → PParabolic.Space n × ℝ → ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ T (_hT : c < T), AEStronglyMeasurable u (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hU : ∀ T hT, AEStronglyMeasurable (U T hT) (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (heq : ∀ T hT, u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] U T hT)
    (hshare : ∀ T hT, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U T hT (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P T hT).interior t) :
    ∀ T hT, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P T hT).interior t := by
  intro T hT
  have hsec := Wiener.Necessity.glue_sections_of_cylinder_eq D b T u (U T hT) (hu T hT) (hU T hT) (heq T hT)
  filter_upwards [hsec,hshare T hT] with t h₁ h₂
  exact h₁.trans h₂
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem energy_subcylinder_bounds {n : ℕ} {D E : Set (PParabolic.Space n)} {b T a c : ℝ}
    (hac : a < c) (hE : E.Nonempty)
    (hsub : closure (PParabolic.spaceTimeCylinder E a c) ⊆ PParabolic.spaceTimeCylinder D b T) :
    E ⊆ D ∧ b < a ∧ c < T := by
  obtain ⟨x₀, hx₀⟩ := hE
  have hclosure : closure (PParabolic.spaceTimeCylinder E a c) = closure E ×ˢ Icc a c := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hac.ne]
  have hleft : (x₀,a) ∈ closure (PParabolic.spaceTimeCylinder E a c) := by
    rw [hclosure]; exact ⟨subset_closure hx₀, left_mem_Icc.mpr hac.le⟩
  have hright : (x₀,c) ∈ closure (PParabolic.spaceTimeCylinder E a c) := by
    rw [hclosure]; exact ⟨subset_closure hx₀, right_mem_Icc.mpr hac.le⟩
  have hL := hsub hleft
  have hR := hsub hright
  refine ⟨?_, hL.2.1, hR.2.2⟩
  intro x hx
  have hmid : a < (a+c)/2 ∧ (a+c)/2 < c := by constructor <;> linarith
  have hmem : (x,(a+c)/2) ∈ PParabolic.spaceTimeCylinder E a c := ⟨hx,hmid⟩
  exact (hsub (subset_closure hmem)).1

private theorem finite_energy_local_coherent {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D b T) V ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D b T) V G := by
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D b T) V := by
    refine ⟨?_, ?_⟩
    · rw [← hmeasure]; exact hEnergy.value_memLp.aestronglyMeasurable
    · intro E hE a c hac hcompact hsub
      by_cases hEnonempty : E.Nonempty
      · obtain ⟨hED,hba,hcT⟩ := energy_subcylinder_bounds hac hEnonempty hsub
        have hbounded : Bornology.IsBounded E :=
          (hcompact.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hac)
        obtain ⟨z,hz,hzV⟩ :=
          (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hED (fun _ ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩)))) hE hbounded)
        exact ⟨z,hz,by filter_upwards [hzV] with t ht; exact ht.1⟩
      · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEnonempty
        subst E
        refine ⟨0, MemLp.zero, ?_⟩
        have hsp : PParabolic.FunctionSpaces.spatialMeasure (∅ : Set (PParabolic.Space n)) = 0 := by simp [PParabolic.FunctionSpaces.spatialMeasure]
        filter_upwards with t
        simp only [hsp, Filter.EventuallyEq, ae_zero, Filter.eventually_bot]
  refine ⟨hlocal,?_,?_⟩
  · rw [← hmeasure]; exact hEnergy.gradient_memLp.aestronglyMeasurable
  · intro E hE a c hac hcompact hsub
    by_cases hEn : E.Nonempty
    · obtain ⟨hED,hba,hcT⟩ := energy_subcylinder_bounds hac hEn hsub
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hED (fun _ ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩))
    · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEn
      subst E
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) a c = 0 := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
      refine ⟨?_,?_,?_⟩
      · rw [hμ]; exact memLp_measure_zero
      · rw [hμ]; exact memLp_measure_zero
      · filter_upwards with t
        intro i φ _ _ _
        simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]

/-- The gradients of equal finite and global energy representatives agree on
all finite horizons; this transports every compactly supported source test. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.coherent_gradient_pairing_on_horizons {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b c : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (U : ∀ T : ℝ, c < T → PParabolic.Space n × ℝ → ℝ)
    (G : ∀ T : ℝ, c < T → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (D ×ˢ Ioi b) u)
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioi b) u H)
    (heq : ∀ T hT, u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] U T hT)
    (henergy : ∀ T hT, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (U T hT) (G T hT)) :
    (∀ T hT, H =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] G T hT) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioi b),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val) (volume.restrict (D ×ˢ Ioi b)) ∧
      ∀ T hT, tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D b T →
        (∫ z in D ×ˢ Ioi b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) =
          ∫ z in D ×ˢ Ioi b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hT) (G T hT) φ.val z) := by
  let Ω := D ×ˢ Ioi b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => PParabolic.spaceTimeCylinder D b T
  have hQopen (T : ℝ) : IsOpen (Q T) := hD.prod isOpen_Ioo
  have hQΩ (T : ℝ) : Q T ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hgrad : ∀ T hT, H =ᵐ[volume.restrict (Q T)] G T hT := by
    intro T hT
    obtain ⟨hUT,hGT⟩ := Wiener.Necessity.finite_energy_local_coherent (henergy T hT)
    have hHT : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q T) (U T hT) H := by
      refine ⟨hH.1.mono_measure (Measure.restrict_mono (hQΩ T) le_rfl),?_⟩
      intro E hE s t hst hcompact hsub
      have hEne := hH.2 E hE s t hst hcompact (hsub.trans (hQΩ T))
      apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEne) _ EventuallyEq.rfl)
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact (heq T hT).filter_mono (ae_mono (Measure.restrict_mono
        (subset_closure.trans hsub) le_rfl))
    obtain ⟨J,_hJm,_hJE,_hJi,huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hQopen T) (U T hT) hUT
    exact ((huniq H hHT.1 hHT.2).1).symm.trans ((huniq (G T hT) hGT.1 hGT.2).1)
  obtain ⟨J,hJm,hJE,_hJi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hD.prod isOpen_Ioi) u hlocal
  have hI := (huniq H hH.1 hH.2).2
  refine ⟨hgrad,?_⟩
  intro φ
  refine ⟨(hI φ.val φ.property.1 φ.property.2.1 φ.property.2.2).1,?_⟩
  intro T hT hφT
  have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val =ᵐ[volume.restrict (Q T)]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hT) (G T hT) φ.val := by
    filter_upwards [heq T hT,hgrad T hT] with z hu hG
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hu, hG]
  have htransport₁ : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) =
      ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u H φ.val (fun h => hz (φ.property.2.2 h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u H φ.val (fun h => hz (hφT h)))]
  have htransport₂ : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hT) (G T hT) φ.val z) =
      ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hT) (G T hT) φ.val z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (U T hT) (G T hT) φ.val
        (fun h => hz (φ.property.2.2 h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (U T hT) (G T hT) φ.val
        (fun h => hz (hφT h)))]
  exact htransport₁.trans ((integral_congr_ae hpair).trans htransport₂.symm)
end Wiener.Necessity
end

section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Replacement Wiener.LocalEnergy.Weak.Trace

private theorem source_ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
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


private theorem source_restriction_global_energy_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let F := PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (F z)))
    (ν Set.univ < ⊤ ∧ IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
       ν.support ⊆ {z : Ω | z.val ∈ K} ∧
       ν Set.univ = ν (Subtype.val ⁻¹' K) ∧
       ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) ∧
       (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
         Integrable (fun z : Ω => φ.val z.val) ν ∧
         (∫ z : Ω, φ.val z.val ∂ν) = ∫ z in Ω, F z * φ.val z)) ∧
    ∃ bK : ℝ, b < bK ∧ bK < c ∧
    ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
    ∃ U : ∀ S : ℝ, c < S → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ∀ S : ℝ, c < S → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        (hbc.trans hS) 0 (fun x t _ => F (x,t.val)) (vS S hS)) ∧
      (∀ S hS, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b S (U S hS) (G S hS)) ∧
      (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (vS S hS).interior t) ∧
      (∀ S hS, u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S)] U S hS) ∧
      (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (vS S hS).interior t) ∧
      (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ S hS, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S => v t.val t.property.1) = vS S hS) ∧
        (∀ t hbt, t < bK → v t hbt = 0)) ∧
      (∀ T : ℝ, b < T → ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t)) ∧
      (u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b bK)] fun _ => 0) ∧
      (∀ᵐ y ∂volume.restrict Ω, 0 ≤ u y ∧ u y ≤ a) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) = ∫ y : Ω, φ.val y.val ∂ν) ∧
      (∀ S hS, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        tsupport φ.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S →
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U S hS) (G S hS) φ.val y) = ∫ y : Ω, φ.val y.val ∂ν) ∧
      (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ vS S hS t x ∧ vS S hS t x ≤ a) := by
  classical
  dsimp only
  obtain ⟨hmeasure,bK,hbbK,hbKc,_hKtime,vS,hsol,_hwitness,hcompat,hcommon,_hpost,hboundS,hraw⟩ :=
    source_restriction_path_and_density_source hn p hpStanding R₀ R b₀ b c T₀ M a hR hRclosure
      hb₀b hbc hcT₀ hM K hK hKQ f hfm hf P z d hP he hbound
  choose zS dS U G hw henergy hshare hforced hmeasureS using hraw
  have hUm : ∀ S hS, AEStronglyMeasurable (U S hS)
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S)) := by
    intro S hS
    have hm := (henergy S hS).value_memLp.aestronglyMeasurable
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] at hm
    exact hm
  have hshare' : ∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => U S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (vS S hS).interior t := by
    intro S hS
    exact (hshare S hS).mono (fun _ ht => ht.1)
  obtain ⟨u,hum,hueq⟩ := PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_measurable_glue (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) b c vS hcompat U hUm hshare'
  have hsub (S : ℝ) : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b S ⊆ PParabolic.euclideanBall R ×ˢ Ioi b :=
    fun _ hy => ⟨hy.1,hy.2.1⟩
  have husections := PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_sections (PParabolic.euclideanBall R) b c vS U u
    (fun S _hS => hum.mono_measure (Measure.restrict_mono (hsub S) le_rfl))
    hUm hueq hshare'
  obtain ⟨hlocal,H,hH⟩ := PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local p (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) b c u U hum hueq (fun S hS => ⟨G S hS,henergy S hS⟩)
  obtain ⟨_hgrad,hpair⟩ := PParabolic.Capacity.Internal.Necessity.coherent_gradient_pairing_on_horizons p (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) b c u H U G hlocal hH hueq henergy
  obtain ⟨v,hv,hvzero⟩ := hcommon
  have huZero : u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b bK)] fun _ => 0 := by
    let S := c + 1
    have hcS : c < S := by dsimp [S]; linarith
    have hbKS : bK ≤ S := by dsimp [S]; linarith
    have hsec := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (le_refl b) hbKS).ae (husections S hcS)
    have hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b bK,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun _ => 0 := by
      filter_upwards [hsec] with t ht
      have hp : v t.val t.property.1.le = 0 := hvzero t.val t.property.1.le t.property.2
      have hpath : (vS S hcS).interior (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion (le_refl b) hbKS t) = 0 := by
        have he := congrFun (hv S hcS) ⟨t.val,t.property.1.le,t.property.2.le.trans hbKS⟩
        exact he.symm.trans hp
      have hz : ((0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun _ => 0 :=
        Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
      exact ht.trans ((EventuallyEq.of_eq (congrArg (fun q : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => (q : PParabolic.Space n → ℝ)) hpath)).trans hz)
    have humK : AEStronglyMeasurable u (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b bK)) :=
      hum.mono_measure (Measure.restrict_mono (hsub bK) le_rfl)
    have hlo := source_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b bK (fun _ => 0) u
      aestronglyMeasurable_const humK (hzsec.mono fun _ ht => ht.mono fun _ hx => hx.ge)
    have hhi := source_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b bK u (fun _ => 0)
      humK aestronglyMeasurable_const (hzsec.mono fun _ ht => ht.mono fun _ hx => hx.le)
    filter_upwards [hlo,hhi] with y hy₁ hy₂
    exact le_antisymm hy₂ hy₁
  have huBound : ∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b), 0 ≤ u y ∧ u y ≤ a := by
    let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun k => PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c + (k : ℝ) + 1)
    have hcover : (⋃ k, Q k) = PParabolic.Analysis.Comparison.continuationCylinder R b := by
      ext y
      simp only [mem_iUnion,Q,PParabolic.spaceTimeCylinder,PParabolic.Analysis.Comparison.continuationCylinder,mem_prod,mem_Ioo,mem_Ioi]
      constructor
      · rintro ⟨k,hx,hb,_⟩; exact ⟨hx,hb⟩
      · rintro ⟨hx,hb⟩
        obtain ⟨k,hk⟩ := exists_nat_gt (y.2-c)
        exact ⟨k,hx,hb,by linarith⟩
    rw [← hcover,ae_restrict_iUnion_iff]
    intro k
    let S : ℝ := c + (k : ℝ) + 1
    have hcS : c < S := by dsimp [S]; have := Nat.cast_nonneg (α := ℝ) k; linarith
    have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u (x,t.val) ∧ u (x,t.val) ≤ a := by
      filter_upwards [husections S hcS] with t ht
      have hbnd := hboundS S hcS ⟨t.val,t.property.1.le,t.property.2.le⟩
      filter_upwards [ht,hbnd] with x hx hb
      exact hx.symm ▸ hb
    have humS : AEStronglyMeasurable u (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S)) :=
      hum.mono_measure (Measure.restrict_mono (hsub S) le_rfl)
    have hlo := source_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b S (fun _ => 0) u
      aestronglyMeasurable_const humS (hsec.mono fun _ ht => ht.mono fun _ hx => hx.1)
    have hhi := source_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b S u (fun _ => a)
      humS aestronglyMeasurable_const (hsec.mono fun _ ht => ht.mono fun _ hx => hx.2)
    filter_upwards [hlo,hhi] with y hy₁ hy₂
    exact ⟨hy₁,hy₂⟩
  have htrace : ∀ T : ℝ, b < T → ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t) := by
    intro T _hT
    let S := max c T + 1
    have hcS : c < S := by dsimp [S]; linarith [le_max_left c T]
    have hTS : T < S := by dsimp [S]; linarith [le_max_right c T]
    let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p)
      (ho := PParabolic.Analysis.isOpen_euclideanBall R) (hb := PParabolic.Analysis.isBounded_euclideanBall R)
    let wS : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R) := fun t => E (zS S hcS t)
    have hwmS : MemLp wS p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b S) := E.toContinuousLinearMap.comp_memLp' (hw S hcS).1
    let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R) :=
      Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b S → ℝ) wS (fun _ => 0)
    have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b S) : w t.val = wS t := Subtype.val_injective.extend_apply _ _ t
    have hwm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b S => w t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b S) :=
      (memLp_congr_ae (Eventually.of_forall hwe)).mpr hwmS
    have hwReal : MemLp w p.q (volume.restrict (Ioo b S)) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hwm
    have hsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        ((w t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t.val) := by
      filter_upwards [(hw S hcS).2.2.1,husections S hcS] with t hpath hrep
      rw [hwe t]
      change ((zS S hcS t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] _
      exact ((zS S hcS t).toValueLp_ae (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)).symm.trans
        ((EventuallyEq.of_eq (congrArg (fun q : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => (q : PParabolic.Space n → ℝ)) hpath)).trans hrep.symm)
    have hsectReal : ∀ᵐ t ∂volume.restrict (Ioo b S),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsect
    have hsubset : Ioo b T ⊆ Ioo b S := fun _ ht => ⟨ht.1,ht.2.trans hTS⟩
    refine ⟨w, hwReal.mono_measure (Measure.restrict_mono hsubset le_rfl),?_⟩
    exact hsectReal.filter_mono (ae_mono (Measure.restrict_mono hsubset le_rfl))
  have hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val) (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => φ.val z.val)
        (Measure.comap (Subtype.val : PParabolic.Analysis.Comparison.continuationCylinder R b → PParabolic.Space n × ℝ)
          (volume.withDensity (fun z => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f z)))) ∧
      (∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) =
        ∫ y : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val y.val ∂(Measure.comap
          (Subtype.val : PParabolic.Analysis.Comparison.continuationCylinder R b → PParabolic.Space n × ℝ)
          (volume.withDensity (fun z => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f z)))) := by
    intro φ
    obtain ⟨Mφ,hMφ⟩ := (φ.property.2.1.image continuous_snd).bddAbove
    let S := max c Mφ + 1
    have hcS : c < S := by dsimp [S]; linarith [le_max_left c Mφ]
    have hMS : Mφ < S := by dsimp [S]; linarith [le_max_right c Mφ]
    have hφS : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S := by
      intro y hy
      have hyΩ := φ.property.2.2 hy
      have hyM : y.2 ≤ Mφ := hMφ (mem_image_of_mem Prod.snd hy)
      exact ⟨hyΩ.1,hyΩ.2,hyM.trans_lt hMS⟩
    have hp := hpair φ
    refine ⟨hp.1,(hmeasure.2.2.2.2.2.2 φ).1,?_⟩
    exact (hp.2 S hcS hφS).trans (hmeasureS S hcS φ hφS)
  exact ⟨hmeasure,bK,hbbK,hbKc,vS,U,G,u,H,hsol,henergy,hshare',hueq,husections,⟨v,hv,hvzero⟩,htrace,huZero,huBound,hlocal,hH,hsource,hmeasureS,hboundS⟩
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Canonicalize a bounded source representative and preserve its genuine
initial zero strip and all finite-horizon zero-trace profiles. -/
private theorem bounded_source_zero_trace_admissible {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a bK : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hbK : b < bK)
    (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ν : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b))
    (hνloc : IsLocallyFiniteMeasure ν) (hνreg : Measure.Regular ν)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Analysis.Comparison.continuationCylinder R b) u)
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b) u H)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val) (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => φ.val z.val) ν ∧
      (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) =
        ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂ν)
    (hbound : ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b), 0 ≤ u z ∧ u z ≤ a)
    (hzero : u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b bK)] fun _ => 0)
    (htrace : ∀ T : ℝ, b < T → ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t)) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      u =ᵐ[volume.restrict Ω] w ∧
      (∀ z ∈ Ω, 0 ≤ w z ∧ w z ≤ a) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val z) = ∫ z : Ω, φ.val z.val ∂ν) ∧
      (Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0)) ∧
      (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp z p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t)) := by
  classical
  dsimp only
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨v,huv,hvbound,hvweak,_hvcanon,hvH,hvsource⟩ :=
    PParabolic.Perron.Internal.Capacity.bounded_measure_source_real_canonical_height hn p hp R b a hR ha u ν
      hνloc hνreg hlocal H hH hsource hbound
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b bK
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hvzero : v =ᵐ[volume.restrict Q] fun _ => 0 :=
    ((huv.filter_mono (ae_mono (Measure.restrict_mono hQΩ le_rfl))).symm.trans hzero)
  have hvzeroΩ : ∀ᵐ z ∂volume.restrict Ω, z ∈ Q → v z = 0 :=
    (ae_restrict_iff' hQ.measurableSet).mp (by
      rw [Measure.restrict_restrict hQ.measurableSet, inter_eq_self_of_subset_left hQΩ]
      exact hvzero)
  let w : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 < bK then 0 else v z
  have hvw : v =ᵐ[volume.restrict Ω] w := by
    filter_upwards [hvzeroΩ, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    by_cases ht : z.2 < bK
    · have hvz : v z = 0 := hz ⟨hzΩ.1,hzΩ.2,ht⟩
      simp [w,ht,hvz]
    · simp [w,ht]
  have huw := huv.trans hvw
  have hwbound : ∀ z ∈ Ω, 0 ≤ w z ∧ w z ≤ a := by
    intro z hz
    by_cases ht : z.2 < bK
    · simp [w,ht,ha]
    · simpa [w,ht] using hvbound z hz
  have hwweak := PParabolic.IsWeakSupersolution.congr_ae_open p Ω hΩ v w hvweak hvw
  have hwH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H := by
    refine ⟨hvH.1,?_⟩
    intro D hD s t hst hcompact hsub
    have hmeas : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t ≤ volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact Measure.restrict_mono (subset_closure.trans hsub) le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hvH.2 D hD s t hst hcompact hsub)) (hvw.filter_mono (ae_mono hmeas)) EventuallyEq.rfl)
  have hwsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
      Integrable (fun z : Ω => φ.val z.val) ν ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val z) = ∫ z : Ω, φ.val z.val ∂ν := by
    intro φ
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val =ᵐ[volume.restrict Ω] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val := by
      filter_upwards [hvw] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
    exact ⟨(hvsource φ).1.congr heq, (hvsource φ).2.1,
      (integral_congr_ae heq).symm.trans (hvsource φ).2.2⟩
  have hinitial : Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin b c)
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hbK))] with t ht
    have hwzero : (fun x => w (x,t)) = (0 : PParabolic.Space n → ℝ) := by
      funext x; simp [w,ht]
    simp [hwzero]
  have hwtrace : ∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
      MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t) := by
    intro T hT
    obtain ⟨z,hz,hzrep⟩ := htrace T hT
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ⊆ Ω := fun _ hy => ⟨hy.1,hy.2.1⟩
    have heq : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T] w := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,← Measure.volume_eq_prod]
      exact huw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections heq
    refine ⟨z,hz,?_⟩
    filter_upwards [hzrep,hsections] with t ht he
    exact ht.trans he
  exact ⟨w,huw,hwbound,hwweak.1,hwH,hwsource,hinitial,hwtrace⟩
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open scoped Topology ENNReal
namespace Wiener.Necessity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace

theorem _root_.PParabolic.Capacity.Internal.Necessity.restricted_density_height_capacity_use_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    let dcap : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
    let Ω := PParabolic.Capacity.continuation dcap
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f z)))
    IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
    ν.support ⊆ {z : Ω | z.val ∈ K} ∧
    (∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
      (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (vS S hS).interior t) ∧
      (∀ z : Ω, 0 ≤ w z.val ∧ w z.val ≤ a) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val z) = ∫ z : Ω, φ.val z.val ∂ν) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
      (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp z p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t))) ∧
    ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) ∧
    ν (Subtype.val ⁻¹' K) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap ∧
    (∫ z in K, f z ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap).toReal := by
  classical
  dsimp only
  let dcap : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
  let Ω := PParabolic.Capacity.continuation dcap
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f z)))
  obtain ⟨hmeasure,bK,hbbK,hbKc,vS,U,G,u,H,hsol,henergy,hshare,hueq,hsections,hcommon,htrace,hzero,hboundAE,hlocal,hH,hsource,hmeasureS,hbounds⟩ :=
    Wiener.Necessity.source_restriction_global_energy_source hn p hpStanding R₀ R b₀ b c T₀ M a hR hRclosure
      hb₀b hbc hcT₀ hM K hK hKQ f hfm hf P z d hP he hbound
  obtain ⟨hνfin,hνloc,hνreg,hνsupp,hνuniv,hνmass,hνtests⟩ := hmeasure
  obtain ⟨w,huw,hwbound,hwlocal,hwH,hwsource,hwinitial,hwtrace⟩ :=
    Wiener.Necessity.bounded_source_zero_trace_admissible hn p hpStanding R b c a bK hR ha.le hbbK u H ν
      hνloc hνreg hlocal hH hsource hboundAE hzero htrace
  have hwsections : ∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (vS S hS).interior t := by
    intro S hS
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S ⊆ Ω := fun _ hy => ⟨hy.1,hy.2.1⟩
    have hEq : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S] w := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,← Measure.volume_eq_prod]
      exact huw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hEqST : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b S, u (y.1,y.2.val) = w (y.1,y.2.val) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (P := fun y => u y = w y)).2 hEq
    have hEqSec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hEqST
    filter_upwards [hEqSec,hsections S hS] with t ht hs
    have ht' : (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t.val) := ht
    exact ht'.symm.trans hs
  obtain ⟨μ,_hμloc,_hμreg,_hμrep,_hμsupp,_hμmem,hupper,_hsup,_hμeq,_hid,_hidreal,hcapμ,_hSupCap,_hrealSup,_hrealSet,hcapFin,_hcapReal⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hpStanding dcap
  have htarget : ν (Subtype.val ⁻¹' K) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap := by
    rw [hcapμ]
    apply hupper ν
    refine ⟨hνloc,hνreg,hνsupp,w,H,?_,hwlocal,hwH,hwsource,hwinitial,hwtrace⟩
    intro q
    exact hwbound q.val q.property
  have hreal : (∫ z in K, f z ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap).toReal := by
    change ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) at hνmass
    have hm := ENNReal.toReal_mono hcapFin.ne htarget
    have hKouter : K ⊆ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ := by
      intro y hy
      have hk := hKQ hy
      exact ⟨(subset_closure.trans hRclosure) hk.1,hb₀b.trans hk.2.1,hk.2.2.trans hcT₀⟩
    have hfK : ∀ᵐ y ∂volume.restrict K, 0 ≤ f y := by
      have h := (ae_restrict_iff' hK.isClosed.measurableSet).2
        (hf.mono (fun y hy hyK => (hy (hKouter hyK)).1))
      simpa only [Measure.volume_eq_prod] using h
    have hnonneg : 0 ≤ ∫ z in K, f z ∂volume := integral_nonneg_of_ae hfK
    rw [hνmass,ENNReal.toReal_ofReal hnonneg] at hm
    exact hm
  refine ⟨hνloc,hνreg,hνsupp,⟨w,H,vS,hsol,hwsections,?_,hwlocal,hwH,hwsource,hwinitial,hwtrace⟩,hνmass,htarget,hreal⟩
  intro q
  exact hwbound q.val q.property
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open scoped Topology ENNReal
namespace Wiener.Necessity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace

theorem _root_.PParabolic.Capacity.Internal.Necessity.restricted_density_ae_height_capacity_use_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfm : AEStronglyMeasurable f ((volume.prod volume).restrict (PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀)))
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    let dcap : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
    let Ω := PParabolic.Capacity.continuation dcap
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f z)))
    IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
    ν.support ⊆ {z : Ω | z.val ∈ K} ∧
    (∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
      (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (vS S hS).interior t) ∧
      (∀ z : Ω, 0 ≤ w z.val ∧ w z.val ≤ a) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val z) = ∫ z : Ω, φ.val z.val ∂ν) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
      (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
        MemLp z p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t))) ∧
    ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z ∂volume) ∧
    ν (Subtype.val ⁻¹' K) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap ∧
    (∫ z in K, f z ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dcap).toReal := by
  classical
  dsimp only
  let O : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀
  have hOm : MeasurableSet O := (PParabolic.Analysis.isOpen_euclideanBall R₀).measurableSet.prod measurableSet_Ioo
  let f' := hfm.mk f
  have hf'm : Measurable f' := hfm.measurable_mk
  have hfeqO : f =ᵐ[(volume.prod volume).restrict O] f' := hfm.ae_eq_mk
  have hKouter : K ⊆ O := by
    intro y hy
    have hk := hKQ hy
    exact ⟨(subset_closure.trans hRclosure) hk.1,hb₀b.trans hk.2.1,hk.2.2.trans hcT₀⟩
  have hfeqK : f =ᵐ[volume.restrict K] f' := by
    rw [Measure.volume_eq_prod]
    exact hfeqO.filter_mono (ae_mono (Measure.restrict_mono hKouter le_rfl))
  have hF : PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f =ᵐ[volume] PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' := by
    have hk := (ae_restrict_iff' hK.isClosed.measurableSet).mp hfeqK
    filter_upwards [hk] with y hy
    by_cases hmem : y ∈ K
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem,hy hmem]
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem]
  have hρ : volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)) =
      volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' y)) := by
    ext A hA
    rw [withDensity_apply _ hA,withDensity_apply _ hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hF] with y hy
    rw [hy]
  have hf' : ∀ᵐ y ∂(volume.prod volume), y ∈ O → 0 ≤ f' y ∧ f' y ≤ M := by
    apply (ae_restrict_iff' hOm).mp
    filter_upwards [(ae_restrict_iff' hOm).mpr hf,hfeqO] with y hy heq
    rw [← heq]
    exact hy
  have hfeqST : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ => f (y.1,y.2.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R₀) b₀ T₀] fun y => f' (y.1,y.2.val) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (P := fun y => f y = f' y)).2
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact hfeqO
  have he' := he.congr_density_ae hfeqST
  have hIntegral : (∫ y in K, f y ∂volume) = ∫ y in K, f' y ∂volume := integral_congr_ae hfeqK
  have hres := PParabolic.Capacity.Internal.Necessity.restricted_density_height_capacity_use_source hn p hpStanding R₀ R b₀ b c T₀ M a
    hR hRclosure hb₀b hbc hcT₀ hM ha K hK hKQ f' hf'm hf' P z d hP he' hbound
  dsimp only at hres
  obtain ⟨hloc,hreg,hsupport,⟨w,H,vS,hsol,hsections,hboundW,hlocal,hH,hsource,hinit,htrace⟩,hmass,hcap,hreal⟩ := hres
  have hsol' : ∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
      (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS) := by
    intro S hS
    have hfg : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' (y.1,y.2.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b S] fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (P := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' y = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)).2
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact ae_restrict_of_ae hF.symm
    exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.congr_density_ae
      (f := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' (y.1,y.2.val))
      (g := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val)) (hsol S hS) hfg
  have hν : Measure.comap
      (Subtype.val : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y))) =
      Measure.comap (Subtype.val : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b → PParabolic.Space n × ℝ)
      (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' y))) := by rw [hρ]
  simp only [← hρ] at hloc hreg hsupport hsource hmass hcap
  rw [← hIntegral] at hmass hreal
  exact ⟨hloc,hreg,hsupport,⟨w,H,vS,hsol',hsections,hboundW,hlocal,hH,hsource,hinit,htrace⟩,hmass,hcap,hreal⟩
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Assuming the whole-space capacity characterization `hWS1`, the whole-space
stabilization identity applies to the finite-ball restricted-density theorem,
with all finite-ball data explicit. -/
private theorem restricted_density_on_stabilizing_balls {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (capWS : ℝ → Set (PParabolic.Space n × ℝ) → ℝ≥0∞)
    (hWS1 : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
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
            μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ K}))
    (R b t₁ t₂ a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ L₀ : ℝ, ∀ (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
      (_hL : 0 < L) (_hbc : b < c) (_hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
      ∀ (R₀ b₀ T₀ M : ℝ) (_hRclosure : closure (PParabolic.euclideanBall (n := n) L) ⊆ PParabolic.euclideanBall R₀)
      (_hb₀b : b₀ < b) (_hcT₀ : c < T₀) (_hM : 0 ≤ M)
      (f : PParabolic.Space n × ℝ → ℝ)
      (_hfm : AEStronglyMeasurable f ((volume.prod volume).restrict (PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀)))
      (_hf : ∀ᵐ y ∂(volume.prod volume), y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
      (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
      (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isBounded_euclideanBall R₀))
      (_hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isBounded_euclideanBall R₀)
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) P z d)
      (_he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isBounded_euclideanBall R₀)
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) (fun y => f (y.1,y.2.val)) z d)
      (_hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a),
      (∫ y in K, f y ∂volume) ≤ (capWS a K).toReal := by
  classical
  obtain ⟨L₀,hstab⟩ := hWS1 R b t₂ a hR ha
  refine ⟨L₀,?_⟩
  intro L c hL₀L ht₂c hL hbc hKQ R₀ b₀ T₀ M hRclosure hb₀b hcT₀ hM f hfm hf P z d hP he hbound
  have heq := (hstab K t₁ hK hKslab L c hL₀L ht₂c hL hbc hKQ).1
  have hcap := PParabolic.Capacity.Internal.Necessity.restricted_density_ae_height_capacity_use_source hn p (Or.inr hp2) R₀ L b₀ b c T₀ M a
    hL hRclosure hb₀b hbc hcT₀ hM ha K hK hKQ f hfm hf P z d hP he hbound
  dsimp only at hcap
  rw [heq]
  exact hcap.2.2.2.2.2.2
end Wiener.Necessity
end
