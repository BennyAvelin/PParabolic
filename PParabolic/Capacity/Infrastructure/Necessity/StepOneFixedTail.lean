/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Capacity.ReductionRieszSupport
public import PParabolic.Capacity.CompactReductionWeak
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSequenceLimitUse
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.Infrastructure.Necessity.SequenceRegularization
public import PParabolic.Capacity.Infrastructure.Necessity.FixedTailSmoothObstacles
public import PParabolic.Capacity.Infrastructure.Necessity.CoreRemainderDecomposition
public import PParabolic.Capacity.Infrastructure.Necessity.OuterNeighborhood
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Capacity.DecreasingCompactCutoffs
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.Properties
import PParabolic.Perron.Comparison.LowerPoissonTail
import PParabolic.Equation.Weak.OpenDomainNecessity
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Obstacle.Reduction.SemicontinuousEnvelope
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Perron.Capacity.SuperparabolicPointwiseCanonical
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Capacity
open Wiener.Comparison

/-- A global coherent gradient pairs to zero with tests supported in an open
region where the same function is a weak solution. -/
private theorem weak_solution_global_pairing_zero {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V) (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (hsol : PParabolic.IsWeakSolution p V u)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (hφ : tsupport φ.val ⊆ V) :
    (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
  let ψ : PParabolic.Analysis.smoothTestSubmodule V := ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
  obtain ⟨hu, H, hH, hEq⟩ := hsol
  have hGV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hc hsub
    exact hG.2 D hD a b hab hc (hsub.trans hVU)
  have hzeroU (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hm => hy (φ.property.2.2 hm))
  have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val
      (fun hm => hy (hφ hm))
  have hdomain : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV]
  calc
    (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y := hdomain
    _ = ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H ψ.val y :=
      PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p V hV u hu G H hGV hH ψ
    _ = 0 := hEq ψ


private theorem pParabolic_add_const_on_cylinder_probe {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D b T) u)
    (c : ℝ) :
    PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D b T)
      (fun z => u z + c) := by
  rcases hu with ⟨huC, huW⟩
  rcases huW with ⟨huLocal, G, hG, hEq⟩
  let u' : PParabolic.Space n × ℝ → ℝ := fun z => u z + c
  have hLocal' : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D b T) u' := by
    refine ⟨huLocal.1.add aestronglyMeasurable_const, ?_⟩
    intro E hE a d had hcompact hsub
    have hEbound : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder had hcompact
    have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a d u' G := by
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbound
        (hG.2 E hE a d had hcompact hsub) c
    exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hE hEbound a d u'
      henergy.value_memLp.aestronglyMeasurable).mpr ⟨G, henergy⟩
  have hG' : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D b T) u' G := by
    refine ⟨hG.1, ?_⟩
    intro E hE a d had hcompact hsub
    have hEbound : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder had hcompact
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbound
      (hG.2 E hE a d had hcompact hsub) c
  have hEq' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y in PParabolic.spaceTimeCylinder D b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y) = 0 := by
    intro φ
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      rfl
    have hEqMeasure :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
      rw [hmeasure]
      change (∫ y in PParabolic.spaceTimeCylinder D b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0
      exact hEq φ
    have hEqShift :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const]
      exact hEqMeasure
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y
      ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T)) = 0
    rw [← hmeasure]
    exact hEqShift
  refine ⟨huC.add continuousOn_const, hLocal', G, hG', hEq'⟩

private theorem superparabolic_add_const_probe {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal} {c : ℝ}
    (hv : PParabolic.IsSuperparabolic p U v) :
    PParabolic.IsSuperparabolic p U (fun z => v z + (c : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hv.1.add' continuousOn_const.lowerSemicontinuousOn fun z hz =>
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inl (hv.2.1 z hz))
  · intro z hz hbot
    have hiff := EReal.add_eq_bot_iff.mp hbot
    rcases hiff with h | h
    · exact hv.2.1 z hz h
    · exact EReal.coe_ne_bot c h
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    refine ⟨hz, ?_⟩
    intro htop
    have hcoe : ((v z).toReal : EReal) = v z :=
      EReal.coe_toReal hfinite (hv.2.1 z hz)
    have heq : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
      rw [EReal.coe_add, hcoe]
    change v z + (c : EReal) = ⊤ at htop
    rw [heq] at htop
    exact (EReal.coe_ne_top _) htop
  · intro a b s t hab hst hcl h hcont hpar hbd z hz
    let Q := PParabolic.Analysis.Comparison.comparisonBox a b s t
    have hpar' : PParabolic.IsPParabolic p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t) (fun y => h y-c) := by
      change PParabolic.IsPParabolic p Q h at hpar
      simpa only [Q, sub_eq_add_neg] using
        pParabolic_add_const_on_cylinder_probe hpar (-c)
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, ((h y-c : ℝ) : EReal) ≤ v y := by
      intro y hy
      have hyU := hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy)
      by_cases hyTop : v y = ⊤
      · simp [hyTop]
      · have hyBot := hv.2.1 y hyU
        have hcoe : ((v y).toReal : EReal) = v y :=
          EReal.coe_toReal hyTop hyBot
        have hsum : v y + (c : EReal) = ((v y).toReal+c : ℝ) := by
          rw [EReal.coe_add, hcoe]
        have hbdCast : (h y : EReal) ≤ ((v y).toReal+c : ℝ) := by
          rw [EReal.coe_add, hcoe]
          exact hbd y hy
        have hbReal : h y ≤ (v y).toReal+c :=
          EReal.coe_le_coe_iff.mp hbdCast
        have hsub : h y-c ≤ (v y).toReal := by linarith
        have hcast : ((h y-c : ℝ) : EReal) ≤ ((v y).toReal : EReal) := by
          rw [EReal.coe_sub]
          exact EReal.coe_le_coe_iff.mpr hsub
        rw [hcoe] at hcast
        exact hcast
    have hinside := hv.2.2.2 a b s t hab hst hcl (fun y => h y-c)
      (hcont.sub continuousOn_const) hpar' hbd' z hz
    by_cases hzTop : v z = ⊤
    · simp [hzTop]
    · have hzBot := hv.2.1 z (hcl (subset_closure hz))
      have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hzTop hzBot
      have hsum : v z + (c : EReal) = ((v z).toReal+c : ℝ) := by
        rw [EReal.coe_add, hcoe]
      have hinsideCast : ((h z-c : ℝ) : EReal) ≤ ((v z).toReal : EReal) := by
        rw [hcoe]
        exact hinside
      have hsub : h z-c ≤ (v z).toReal := EReal.coe_le_coe_iff.mp hinsideCast
      change (h z : EReal) ≤ v z + (c : EReal)
      rw [hsum]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

private theorem real_coe_inf_range {ι : Type*} [Nonempty ι]
    (f : ι → ℝ) (hb : BddBelow (Set.range f)) :
    ((sInf (Set.range f) : ℝ) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨i, rfl⟩)
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : c ≤ sInf (Set.range f) := by
      apply le_csInf (Set.range_nonempty f)
      rintro y ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ i))
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)


private theorem raw_energy_congr_source {n : ℕ} {p : PParabolic.Exponent}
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

private theorem raw_supersolution_congr_source {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.IsWeakSupersolutionWith p U v G := by
  refine ⟨raw_energy_congr_source h.1 huv, ?_⟩
  intro φ hφ
  have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[volume.restrict U]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ := by
    filter_upwards [huv] with y hy
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  rw [← integral_congr_ae hAE]
  exact h.2 φ hφ


/-- The Riesz measure of the literal compact-indicator potential is supported
on the source compact set. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_supported_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃! μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom)
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
            G φ) (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom)) ∧
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
            G φ z) = ∫ z : PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom | z.val ∈ d.compactSet} := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have h := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at h
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨h.1, h.2.1⟩
  obtain ⟨χ, S, hScompact, hSΩ, hχ, hχanti, hχevent⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs Ω hΩ d.compactSet
      d.isCompact hKΩ
  let ψj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * χ j z
  have hψcont (j : ℕ) : Continuous (ψj j) := by
    exact continuous_const.mul (hχ j).1.continuous
  have hψts (j : ℕ) : tsupport (ψj j) ⊆ S := by
    intro z hz
    have hzχ : z ∈ tsupport (χ j) := (tsupport_mul_subset_right hz)
    exact (hχ j).2.2.1 hzχ
  have hψsupp (j : ℕ) : tsupport (ψj j) ⊆ Ω := (hψts j).trans hSΩ
  have hψcompact (j : ℕ) : HasCompactSupport (ψj j) := by
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    intro z hz
    exact hψts j (subset_tsupport (f := ψj j) hz)
  have hψbounds (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ ψj j z ∧ ψj j z ≤ d.height := by
    constructor
    · exact mul_nonneg d.height_pos.le ((hχ j).2.2.2.2 z).1
    · calc
        d.height * χ j z ≤ d.height * 1 :=
          mul_le_mul_of_nonneg_left ((hχ j).2.2.2.2 z).2 d.height_pos.le
        _ = d.height := by ring
  have hobsle (j : ℕ) (z : PParabolic.Space n × ℝ) : PParabolic.Capacity.obstacle d z ≤ ψj j z := by
    by_cases hz : z ∈ d.compactSet
    · have hχz : χ j z = 1 := by
        have hzI := (hχ j).2.2.2.1 hz
        simpa only [Set.mem_ofPred_eq] using interior_subset hzI
      simp [PParabolic.Capacity.obstacle, hz, ψj, hχz]
    · simp [PParabolic.Capacity.obstacle, hz]
      exact (hψbounds j z).1
  have hKeq (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ d.compactSet) :
      ψj j z = d.height := by
    have hχz : χ j z = 1 := by
      simpa only [Set.mem_ofPred_eq] using interior_subset ((hχ j).2.2.2.1 hz)
    simp [ψj, hχz]
  have hResult (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSolution p (Ω \ tsupport (ψj j)) V ∧
        PParabolic.IsSuperparabolic p Ω (fun z => (V z : EReal)) ∧
        PParabolic.IsWeakSupersolution p Ω V ∧
        (∀ z ∈ Ω, 0 ≤ V z ∧ V z ≤ d.height ∧ ψj j z ≤ V z) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψj j), ∀ z ∈ Ω,
          (V z : EReal) ≤ v z) ∧
        (∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψj j) z = (V z : EReal)) := by
    obtain ⟨V, hcont, hweak, hbounds, _hbottom, _hfrontier, _htrace,
        _hcontact, hoffsource, hsuper, hleast, hred, _hstrip, _hdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source (n := n) hn p hp d.radius d.bottom d.height d.radius_pos d.height_pos.le
        (ψj j) (hψcont j) (hψcompact j) (hψsupp j) (hψbounds j)
    exact ⟨V, hcont, hoffsource, hsuper, hweak, hbounds, hleast, fun z hz => (hred z hz).1⟩
  choose P hPcont hPoff hPsuper hPweak hPbound hPleast hPreduce using hResult
  have hPmajor (j : ℕ) :
      (fun z => (P j z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d) := by
    refine ⟨hPsuper j, ?_⟩
    intro z hz
    refine ⟨EReal.coe_le_coe_iff.mpr (hPbound j z hz).1, ?_⟩
    exact EReal.coe_le_coe_iff.mpr ((hobsle j z).trans (hPbound j z hz).2.2)
  have hPmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : P (j+1) z ≤ P j z := by
    have hMem : (fun y => (P j y : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψj (j+1)) := by
      refine ⟨hPsuper j, ?_⟩
      intro y hy
      refine ⟨EReal.coe_le_coe_iff.mpr (hPbound j y hy).1, ?_⟩
      apply EReal.coe_le_coe_iff.mpr
      exact (mul_le_mul_of_nonneg_left (hχanti y (Nat.le_succ j)) d.height_pos.le).trans
        (hPbound j y hy).2.2
    exact EReal.coe_le_coe_iff.mp (hPleast (j+1) _ hMem z hz)
  have hPanti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => P j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hPmono j z hz
  let u0 : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => P j z)
  have hSeqBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      BddBelow (Set.range fun j => P j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hPbound j z hz).1
  have hu0bounds (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ u0 z ∧ u0 z ≤ d.height := by
    constructor
    · apply le_csInf (Set.range_nonempty fun j => P j z)
      rintro y ⟨j, rfl⟩
      exact (hPbound j z hz).1
    · exact (csInf_le (hSeqBdd z hz) ⟨0, rfl⟩).trans
        (hPbound 0 z hz).2.1
  have hu0coeInf (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (u0 z : EReal) = ⨅ j, (P j z : EReal) := by
    change ((sInf (Set.range fun j => P j z) : ℝ) : EReal) = _
    exact Wiener.Capacity.real_coe_inf_range _ (hSeqBdd z hz)
  have hShiftMajorant (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) (O : Set (PParabolic.Space n × ℝ))
      (j : ℕ) (hSupport : tsupport (ψj j) ⊆ O)
      (hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y) :
      (fun y => v.val y + (ε : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψj j) := by
    refine ⟨Wiener.Capacity.superparabolic_add_const_probe (c := ε) v.property.1, ?_⟩
    intro y hy
    have hV := v.property.2 y hy
    have hnonneg : (0 : EReal) ≤ v.val y + (ε : EReal) :=
      add_nonneg hV.1 (EReal.coe_le_coe_iff.mpr hε.le)
    refine ⟨hnonneg, ?_⟩
    by_cases hymem : y ∈ tsupport (ψj j)
    · have hyO := hSupport hymem
      by_cases hyTop : v.val y = ⊤
      · simp [hyTop]
      · have hyBot := v.property.1.2.1 y hy
        have hcoe : ((v.val y).toReal : EReal) = v.val y :=
          EReal.coe_toReal hyTop hyBot
        have hstrict : d.height - ε < (v.val y).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hcoe]
          exact hLower y hyO
        have hreal : ψj j y ≤ (v.val y).toReal + ε := by
          linarith [(hψbounds j y).2, hstrict]
        have hsum : v.val y + (ε : EReal) = ((v.val y).toReal + ε : ℝ) := by
          rw [EReal.coe_add, hcoe]
        have hcast : (ψj j y : EReal) ≤ ((v.val y).toReal + ε : ℝ) :=
          EReal.coe_le_coe_iff.mpr hreal
        rw [← hsum] at hcast
        exact hcast
    · have hzero : ψj j y = 0 := by
        by_contra hne
        have hySupport : y ∈ Function.support (ψj j) :=
          (Function.mem_support).mpr hne
        exact hymem (subset_tsupport (f := ψj j) hySupport)
      simpa only [hzero, EReal.coe_zero] using hnonneg
  have hApprox (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ∀ᶠ j in atTop, (P j z : EReal) ≤ v.val z + (ε : EReal) := by
    let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {y | (d.height - ε : EReal) < v.val y}
    have hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y := by
      intro y hy
      exact hy.2
    have hOopen : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hsc :=
        (lowerSemicontinuousWithinAt_iff.mp (v.property.1.1 y hy.1))
          (d.height - ε : EReal) hy.2
      have hsc' : ∀ᶠ w in 𝓝 y, (d.height - ε : EReal) < v.val w := by
        simpa only [hΩ.nhdsWithin_eq hy.1] using hsc
      filter_upwards [hΩ.mem_nhds hy.1, hsc'] with w hwΩ hwv
      exact ⟨hwΩ, hwv⟩
    have hKO : d.compactSet ⊆ O := by
      intro y hy
      have hyΩ := hKΩ hy
      have hV := v.property.2 y hyΩ
      have hobs : PParabolic.Capacity.obstacle d y = d.height := by simp [PParabolic.Capacity.obstacle, hy]
      rw [hobs] at hV
      refine ⟨hyΩ, ?_⟩
      exact (EReal.coe_lt_coe_iff.mpr (by linarith [hε])).trans_le hV.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hχevent O hOopen hKO)
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro j hNj
    have hSupport : tsupport (ψj j) ⊆ O := by
      intro y hy
      exact hN j hNj (tsupport_mul_subset_right hy)
    exact hPleast j _ (hShiftMajorant v ε hε O j hSupport hLower) z hz
  have hRawEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (u0 z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
    rw [hu0coeInf z hz]
    apply le_antisymm
    · apply le_iInf
      intro v
      apply le_of_not_gt
      intro hgt
      by_cases hvTop : v.val z = ⊤
      · rw [hvTop] at hgt
        exact (not_lt_of_ge (le_top : (⨅ j, (P j z : EReal)) ≤ ⊤)) hgt
      · have hvBot := v.property.1.2.1 z hz
        obtain ⟨c, hvc, hcs⟩ := EReal.exists_between_coe_real hgt
        have hcoe : ((v.val z).toReal : EReal) = v.val z :=
          EReal.coe_toReal hvTop hvBot
        have hvcReal : (v.val z).toReal < c := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hcoe]
          exact hvc
        let ε : ℝ := (c - (v.val z).toReal) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp (hApprox v ε hε z hz)
        have hsum : v.val z + (ε : EReal) = ((v.val z).toReal + ε : ℝ) := by
          rw [EReal.coe_add, hcoe]
        have hsmall : v.val z + (ε : EReal) < (c : EReal) := by
          rw [hsum]
          apply EReal.coe_lt_coe_iff.mpr
          dsimp [ε]
          linarith
        have hstep : (⨅ k, (P k z : EReal)) ≤ v.val z + (ε : EReal) :=
          (iInf_le (fun k => (P k z : EReal)) j).trans (hj j le_rfl)
        have hcycle : (c : EReal) < (c : EReal) :=
          lt_trans (lt_of_lt_of_le hcs hstep) hsmall
        exact (lt_irrefl (c : EReal)) hcycle
    · apply le_iInf
      intro j
      exact iInf_le_of_le ⟨fun y => (P j y : EReal), hPmajor j⟩ le_rfl
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => P j z) atTop (𝓝 (u0 z)) := by
    change Tendsto (fun j => P j z) atTop
      (𝓝 (⨅ j, P j z))
    exact tendsto_atTop_ciInf (hPanti z hz) (hSeqBdd z hz)
  have hPboundAE (j : ℕ) :
      ∀ᵐ z ∂volume.restrict Ω, 0 ≤ P j z ∧ P j z ≤ d.height := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hPbound j z hz).1, (hPbound j z hz).2.1⟩
  have hu0LimitAE :
      ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => P j z) atTop (𝓝 (u0 z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hPointLimit z hz
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (P j)).mp (hPweak j))
  have hPraw (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p Ω (P j) (G j) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (P j)).mp (hPweak j))
  obtain ⟨H, hRawLimit, _hLocal, μ, ν, hμloc, hμreg, _hνreg, hμrep, hνrep, hνlim, _hMass⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ d.height P G u0
      hPraw hPboundAE hu0LimitAE
  have hu0weak : PParabolic.IsWeakSupersolution p Ω u0 :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ u0).mpr ⟨H, hRawLimit⟩

  let uout : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hobounds : ∀ z ∈ Ω, 0 ≤ PParabolic.Capacity.obstacle d z ∧ PParabolic.Capacity.obstacle d z ≤ d.height := by
    intro z _hz
    by_cases hz : z ∈ d.compactSet <;> simp [PParabolic.Capacity.obstacle, hz, d.height_pos.le]
  have hBounded := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p Ω hΩ d.height d.height_pos.le
    (PParabolic.Capacity.obstacle d) hobounds
  have hredEq : ∀ z ∈ Ω,
      PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := hBounded.2.2.1
  have hregEq : ∀ g z, z ∈ Ω →
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Ω g z =
        PParabolic.Analysis.Comparison.lowerRegularization Ω g z := hBounded.2.2.2.1
  have hbalEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
    calc
      PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z =
          PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Ω
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z := rfl
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z :=
        hregEq _ z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z := by
        unfold PParabolic.Analysis.Comparison.lowerRegularization PParabolic.Analysis.Internal.Comparison.ballInfimum
        apply iSup_congr
        intro r
        apply iInf_congr
        intro y
        exact hredEq y.val (r.property.2 y.property)
      _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := rfl
  have hEnvelope := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp Ω hΩ
    d.height d.height_pos.le (PParabolic.Capacity.obstacle d) hobounds
  have hbalRawAE : ∀ᵐ z ∂volume.restrict Ω,
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
    filter_upwards [hEnvelope.2.1, ae_restrict_mem hΩ.measurableSet] with z henv hz
    calc
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z =
          PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z := (hbalEq z hz).symm
      _ = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height z := henv
      _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := hredEq z hz
  have hu0AE : u0 =ᵐ[volume.restrict Ω] uout := by
    filter_upwards [hbalRawAE, ae_restrict_mem hΩ.measurableSet] with z hbal hz
    have he : (u0 z : EReal) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z :=
      (hRawEq z hz).trans hbal.symm
    have he' := congrArg EReal.toReal he
    simpa [uout] using he'
  have hRawOut : PParabolic.IsWeakSupersolutionWith p Ω uout H :=
    Wiener.Capacity.raw_supersolution_congr_source hRawLimit hu0AE
  have huoutWeak : PParabolic.IsWeakSupersolution p Ω uout :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ uout).mpr ⟨H, hRawOut⟩
  have hoff (φ : PParabolic.Analysis.smoothTestSubmodule Ω)
      (hφ : tsupport φ.val ⊆ Ω \ d.compactSet) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uout H φ y) = 0 := by
    let O : Set (PParabolic.Space n × ℝ) := Ω \ tsupport φ.val
    have hO : IsOpen O := hΩ.sdiff (isClosed_tsupport φ.val)
    have hKO : d.compactSet ⊆ O := by
      intro z hz
      refine ⟨hKΩ hz, ?_⟩
      intro hzφ
      exact (hφ hzφ).2 hz
    have hevent := hχevent O hO hKO
    have htestzero : ∀ᶠ j in atTop,
        (∫ y : Ω, φ.val y.val ∂ν j) = 0 := by
      filter_upwards [hevent] with j hj
      let V : Set (PParabolic.Space n × ℝ) := Ω \ tsupport (ψj j)
      have hV : IsOpen V := hΩ.sdiff (isClosed_tsupport (ψj j))
      have hφV : tsupport φ.val ⊆ V := by
        intro z hz
        refine ⟨(hφ hz).1, ?_⟩
        intro hzψ
        have hzO := hj (tsupport_mul_subset_right hzψ)
        exact hzO.2 hz
      have hzero := Wiener.Capacity.weak_solution_global_pairing_zero p Ω V hV sdiff_subset
        (P j) (G j) (hPraw j).1.coherent (hPoff j) φ hφV
      exact ((hνrep j φ).2.2).symm.trans hzero
    have hμzero : (∫ y : Ω, φ.val y.val ∂μ) = 0 := by
      apply tendsto_nhds_unique (hνlim φ)
      apply Filter.Tendsto.congr' _ (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      filter_upwards [htestzero] with j hj
      exact hj.symm
    have hpair : (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u0 H φ y) = 0 :=
      (hμrep φ).2.2.trans hμzero
    have hIntegrand : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u0 H φ.val =ᵐ[volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uout H φ.val := by
      filter_upwards [hu0AE] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    rw [← integral_congr_ae hIntegrand]
    exact hpair
  have hredpot (z : Ω) :
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val =
        (uout z.val : EReal) := by
    have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z
    change 0 ≤ PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val ∧
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val ≤ (d.height : EReal) at hb
    exact (EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hb.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1))).symm
  have hresult := PParabolic.Capacity.Internal.Capacity.existsUnique_reduction_rieszMeasure_supported p hn d.radius d.bottom
    (PParabolic.Capacity.obstacle d) uout hredpot huoutWeak ⟨H, hRawOut.1.coherent, by
      intro φ hφ
      apply hoff φ
      simpa only [Ω, PParabolic.Capacity.continuation, PParabolic.Capacity.Internal.Capacity.tsupport_obstacle_eq_compactSet] using hφ⟩
  simpa only [uout, PParabolic.Capacity.Internal.Capacity.tsupport_obstacle_eq_compactSet] using hresult



/-- Decreasing source compact potentials have their actual Riesz masses on
those compact sets, and these masses converge to that of the intersection.
The source radius, initial time, and obstacle height are fixed. -/
private theorem compact_potential_decreasing_riesz_mass_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ds : ℕ → PParabolic.CapacityDatum n) (d : PParabolic.CapacityDatum n)
    (hR : ∀ j, (ds j).radius = d.radius)
    (hb : ∀ j, (ds j).bottom = d.bottom)
    (hdec : Antitone (fun j => (ds j).compactSet))
    (hK : (⋂ j, (ds j).compactSet) = d.compactSet) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom
    let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (PParabolic.balayage p d.radius d.bottom
        (((ds j).compactSet).indicator (fun _ => d.height)) z).toReal
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ (μ : Measure Ω) (ν : ℕ → Measure Ω),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
            ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) =
              ∫ z : Ω, φ.val z.val ∂ν j) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ (ds j).compactSet}) ∧
      (∀ j, (ν j) univ < ⊤) ∧ μ univ < ⊤ ∧
      (∀ j, (ν j) (Subtype.val ⁻¹' (ds j).compactSet) = (ν j) univ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) = μ univ ∧
      Tendsto (fun j => (ν j) (Subtype.val ⁻¹' (ds j).compactSet)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' d.compactSet))) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom
  let Kj : ℕ → Set (PParabolic.Space n × ℝ) := fun j => (ds j).compactSet
  let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    (PParabolic.balayage p d.radius d.bottom
      ((Kj j).indicator (fun _ => d.height)) z).toReal
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKjΩ (j : ℕ) : Kj j ⊆ Ω := by
    intro z hz
    have hzq := (ds j).subset hz
    change z.1 ∈ PParabolic.euclideanBall (ds j).radius ∧ z.2 ∈ Ioo (ds j).bottom (ds j).top at hzq
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    rw [← hR j, ← hb j]
    exact ⟨hzq.1, hzq.2.1⟩
  have hseq := PParabolic.Capacity.Internal.Necessity.compactPotentialSequence_bounded_limit_use
    hn p hp d.radius d.bottom d.height d.radius_pos d.height_pos Kj
    (fun j => (ds j).isCompact) hdec hKjΩ
  obtain ⟨_hAE, hWeakSeq, H, μ, ν, _hraw, hWeak, _hbound,
    hμloc, hμreg, hμrep, hνrep, hTest⟩ := hseq
  have hμWeak : PParabolic.IsWeakSupersolution p Ω P := by
    simpa only [P, Kj, hK, PParabolic.Capacity.obstacle] using hWeak
  have hμbase : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
            ∫ z : Ω, φ.val z.val ∂μ := by
    obtain ⟨G, hG, hrep⟩ := hμrep
    refine ⟨hμloc, hμreg, G, ?_, ?_⟩
    · simpa only [P, Kj, hK, PParabolic.Capacity.obstacle] using hG
    · intro φ
      have hh := hrep φ
      simpa only [P, Kj, hK, PParabolic.Capacity.obstacle] using And.intro hh.1 hh.2.2
  have hνbase (j : ℕ) : IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
      ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) =
            ∫ z : Ω, φ.val z.val ∂ν j := by
    obtain ⟨hloc, hreg, G, hG, hrep⟩ := hνrep j
    refine ⟨hloc, hreg, G, hG, ?_⟩
    intro φ
    exact ⟨(hrep φ).1, (hrep φ).2.2⟩
  have hνsupport (j : ℕ) : (ν j).support ⊆ {z : Ω | z.val ∈ Kj j} := by
    let dj : PParabolic.CapacityDatum n :=
      { radius := d.radius
        bottom := d.bottom
        top := (ds j).top
        height := d.height
        compactSet := (ds j).compactSet
        radius_pos := d.radius_pos
        bottom_lt_top := by simpa only [hb j] using (ds j).bottom_lt_top
        height_pos := d.height_pos
        isCompact := (ds j).isCompact
        subset := by simpa only [hR j, hb j] using (ds j).subset }
    have hs := PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_supported_source hn p hp dj
    dsimp only [dj, PParabolic.Capacity.obstacle] at hs
    obtain ⟨σ, hσ, _hσuniq⟩ := hs
    have hσbase : IsLocallyFiniteMeasure σ ∧ Measure.Regular σ ∧
        ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) =
              ∫ z : Ω, φ.val z.val ∂σ := by
      exact ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩
    obtain ⟨m, _hm, hmuniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ (Pj j) (hWeakSeq j).1
    have heq : ν j = σ :=
      (hmuniq (ν j) (hνbase j)).trans (hmuniq σ hσbase).symm
    rw [heq]
    exact hσ.2.2.2
  have hμsupport : μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} := by
    have hs := PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_supported_source hn p hp d
    obtain ⟨σ, hσ, _hσuniq⟩ := hs
    have hσbase : IsLocallyFiniteMeasure σ ∧ Measure.Regular σ ∧
        ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
              ∫ z : Ω, φ.val z.val ∂σ := by
      exact ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩
    obtain ⟨m, _hm, hmuniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ P hμWeak
    have heq : μ = σ := (hmuniq μ hμbase).trans (hmuniq σ hσbase).symm
    rw [heq]
    exact hσ.2.2.2
  let S : Set Ω := {z : Ω | z.val ∈ Kj 0}
  let f : Kj 0 → Ω := fun z => ⟨z.val, hKjΩ 0 z.property⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = S := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hS : IsCompact S := by
    rw [← hrange]
    exact @isCompact_range (Kj 0) Ω inferInstance inferInstance
      (isCompact_iff_compactSpace.mp (ds 0).isCompact) f hf
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνbase j).1
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνbase j).2.1
  have hνS (j : ℕ) : (ν j).support ⊆ S := by
    intro z hz
    exact hdec (Nat.zero_le j) (hνsupport j hz)
  obtain ⟨_hμS, _hμzero, hνfinite, hμfinite, hmassLimit, _χ, _hχ,
    _hνχ, _hμχ⟩ := PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
      Ω hΩ ν μ S hS hνS hTest
  have hνmass (j : ℕ) : (ν j) (Subtype.val ⁻¹' Kj j) = (ν j) univ := by
    have hae : ∀ᵐ z ∂ν j, z ∈ (ν j).support := (ν j).support_mem_ae_of_regular
    apply measure_congr
    filter_upwards [hae] with z hz
    exact propext (iff_of_true (hνsupport j hz) (mem_univ z))
  have hμmass : μ (Subtype.val ⁻¹' d.compactSet) = μ univ := by
    have hae : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae_of_regular
    apply measure_congr
    filter_upwards [hae] with z hz
    exact propext (iff_of_true (hμsupport hz) (mem_univ z))
  refine ⟨μ, ν, hμloc, hμreg, hμbase.2.2, hμsupport, ?_, hνfinite,
    hμfinite, ?_, hμmass, ?_⟩
  · intro j
    exact ⟨(hνbase j).1, (hνbase j).2.1, (hνbase j).2.2, hνsupport j⟩
  · exact hνmass
  · change Tendsto (fun j => (ν j) (Subtype.val ⁻¹' Kj j)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' d.compactSet)))
    have heq : (fun j => (ν j) (Subtype.val ⁻¹' Kj j)) =
        (fun j => (ν j) univ) := funext hνmass
    rw [heq, hμmass]
    exact hmassLimit



/-- Assuming `μ` represents the weak equation for the compact potential
(`hμrep`), its mass on the compact source equals the finite-cylinder capacity. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom))
    (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (hμrep : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom)
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
          G φ) (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom)) ∧
        (∫ z in PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
          G φ z) = ∫ z : PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom, φ.val z.val ∂μ) :
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) = μ (Subtype.val ⁻¹' d.compactSet) := by
  classical
  have hKΩ : d.compactSet ⊆ PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom := by
    intro z hz
    have hzq := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzq
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzq.1, hzq.2.1⟩
  let f : d.compactSet → PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom := fun z => ⟨z.val, hKΩ z.property⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Subtype.val ⁻¹' d.compactSet := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  have hKsub : IsCompact (Subtype.val ⁻¹' d.compactSet : Set (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom)) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom) inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  let : IsLocallyFiniteMeasure μ := hμloc
  have hfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hKsub.measure_lt_top
  obtain ⟨_hsrc, huniq, _hcyl, _hmap, _hfinite, hmass, _hcyluniq⟩ :=
    PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d
  have heq := (huniq μ).1 ⟨hμloc, hμreg, hμrep, hfinite⟩
  rw [← heq] at hmass
  exact hmass



/-- The finite-cylinder capacitary Riesz masses of decreasing compact
obstacles converge to the mass of their actual intersection. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_capacity_decreasing_mass_limit_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (Kj : ℕ → Set (PParabolic.Space n × ℝ))
    (hKj : ∀ j, IsCompact (Kj j)) (hKjQ : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder d)
    (hdec : Antitone Kj) (hK : (⋂ j, Kj j) = d.compactSet) :
    let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
      { d with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j }
    (∀ j, (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
        (Subtype.val ⁻¹' Kj j) < ⊤) ∧
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
    Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
        (Subtype.val ⁻¹' Kj j)) atTop
      (𝓝 ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet))) ∧
    Tendsto (fun j => ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
        (Subtype.val ⁻¹' Kj j)).toReal) atTop
      (𝓝 (((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet)).toReal)) := by
  classical
  let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
    { d with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j }
  have hdata := Wiener.Capacity.compact_potential_decreasing_riesz_mass_source hn p hp dj d
    (fun _ => rfl) (fun _ => rfl) hdec (by simpa only [dj] using hK)
  obtain ⟨μ, ν, hμloc, hμreg, hμrep, _hμsupport, hνdata, hνfinite,
    hμfinite, hνmass, hμmass, hlim⟩ := hdata
  have hμcap : (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) = μ (Subtype.val ⁻¹' d.compactSet) := by
    apply PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp d μ hμloc hμreg
    simpa only [PParabolic.Capacity.continuation] using hμrep
  have hνcap (j : ℕ) :
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
          (Subtype.val ⁻¹' Kj j) = (ν j) (Subtype.val ⁻¹' Kj j) := by
    have hrep := (hνdata j).2.2.1
    have hm := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp (dj j) (ν j)
      (hνdata j).1 (hνdata j).2.1 (by
        simpa only [dj, PParabolic.Capacity.continuation, PParabolic.Capacity.obstacle] using hrep)
    simpa only [dj, PParabolic.Capacity.continuation] using hm
  have hfinite (j : ℕ) :
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
          (Subtype.val ⁻¹' Kj j) < ⊤ := by
    rw [hνcap j, hνmass j]
    exact hνfinite j
  have hfinite0 : (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
      (Subtype.val ⁻¹' d.compactSet) < ⊤ := by
    rw [hμcap, hμmass]
    exact hμfinite
  have hlimit : Tendsto (fun j =>
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
        (Subtype.val ⁻¹' Kj j)) atTop
      (𝓝 ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet))) := by
    have heq : (fun j =>
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
          (Subtype.val ⁻¹' Kj j)) =
        (fun j => (ν j) (Subtype.val ⁻¹' Kj j)) := funext hνcap
    rw [heq, hμcap]
    exact hlim
  exact ⟨hfinite, hfinite0, hlimit,
    (ENNReal.tendsto_toReal (ne_of_lt hfinite0)).comp hlimit⟩



/-- A compact obstacle admits a compact neighborhood inside any prescribed
open subset of its reference cylinder, with finite capacity arbitrarily close
to the capacity of the original obstacle. -/
private theorem compact_capacity_outer_neighborhood_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : d.compactSet ⊆ U) (hUQ : U ⊆ PParabolic.Capacity.cylinder d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Kplus : Set (PParabolic.Space n × ℝ)) (hKplus : IsCompact Kplus)
      (hKplusQ : Kplus ⊆ PParabolic.Capacity.cylinder d),
      d.compactSet ⊆ interior Kplus ∧ Kplus ⊆ U ∧
      let dplus : PParabolic.CapacityDatum n :=
        { d with compactSet := Kplus, isCompact := hKplus, subset := hKplusQ }
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dplus)
          (Subtype.val ⁻¹' Kplus) < ⊤ ∧
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dplus)
          (Subtype.val ⁻¹' Kplus)).toReal <
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet)).toReal + ε := by
  classical
  obtain ⟨χ, S, hScompact, hSU, hχ, hχanti, hχevent⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs U hU d.compactSet d.isCompact hKU
  let Kj : ℕ → Set (PParabolic.Space n × ℝ) := fun j => tsupport (χ j)
  have hKj (j : ℕ) : IsCompact (Kj j) := (hχ j).2.1
  have hKjU (j : ℕ) : Kj j ⊆ U := (hχ j).2.2.1.trans hSU
  have hKjQ (j : ℕ) : Kj j ⊆ PParabolic.Capacity.cylinder d := (hKjU j).trans hUQ
  have hinner (j : ℕ) : d.compactSet ⊆ interior (Kj j) := by
    have hlevel : {z : PParabolic.Space n × ℝ | χ j z = 1} ⊆ Kj j := by
      intro z hz
      apply subset_tsupport
      change χ j z ≠ 0
      rw [hz]
      norm_num
    exact (hχ j).2.2.2.1.trans (interior_mono hlevel)
  have hdec : Antitone Kj := by
    intro i j hij
    apply closure_mono
    intro z hz
    change χ j z ≠ 0 at hz
    change χ i z ≠ 0
    intro hi
    have hle := hχanti z hij
    change χ j z ≤ χ i z at hle
    have hnonneg := ((hχ j).2.2.2.2 z).1
    rw [hi] at hle
    have hj : χ j z = 0 := le_antisymm hle hnonneg
    exact hz hj
  have hinter : (⋂ j, Kj j) = d.compactSet := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hzK
      let O : Set (PParabolic.Space n × ℝ) := ({z} : Set (PParabolic.Space n × ℝ))ᶜ
      have hO : IsOpen O := isClosed_singleton.isOpen_compl
      have hKO : d.compactSet ⊆ O := by
        intro y hy
        change y ≠ z
        intro hEq
        subst y
        exact hzK hy
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hχevent O hO hKO)
      have hzN : z ∈ Kj N := Set.mem_iInter.mp hz N
      have hzO : z ∈ O := hN N le_rfl hzN
      exact hzO (Set.mem_singleton z)
    · intro z hz
      apply Set.mem_iInter.mpr
      intro j
      exact interior_subset (hinner j hz)
  let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
    { d with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j }
  have hmass := PParabolic.Capacity.Internal.Capacity.compact_capacity_decreasing_mass_limit_source hn p hp d Kj hKj hKjQ hdec hinter
  have hlimit := hmass.2.2.2
  let base : ℝ := ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
    (Subtype.val ⁻¹' d.compactSet)).toReal
  have hevent : ∀ᶠ j : ℕ in atTop,
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp (dj j))
        (Subtype.val ⁻¹' Kj j)).toReal < base + ε := by
    have hh := hlimit.eventually (Iio_mem_nhds (show base < base + ε by linarith))
    simpa only [Set.mem_Iio, dj, base] using hh
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨Kj N, hKj N, hKjQ N, hinner N, hKjU N, ?_, ?_⟩
  · exact hmass.1 N
  · exact hN N le_rfl



/-- At a positive radius the source's closed Euclidean ball is the closure
of its open Euclidean ball in coordinate space. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source {n : ℕ} (r : ℝ) (hr : 0 < r) :
    closure (PParabolic.euclideanBall (n := n) r) = {x | PParabolic.spatialLength x ≤ r} := by
  let F := PParabolic.HilbertVec.continuousLinearEquivVec n
  have hball : PParabolic.euclideanBall (n := n) r = F '' Metric.ball 0 r := by
    ext x
    simp only [PParabolic.euclideanBall, Set.mem_ofPred_eq, Set.mem_image, Metric.mem_ball,
      dist_zero_right]
    constructor
    · intro hx
      exact ⟨PParabolic.HilbertVec.ofVec x, (PParabolic.Analysis.spatialLength_eq_norm x).symm ▸ hx,
        PParabolic.HilbertVec.toVec_ofVec x⟩
    · rintro ⟨y, hy, rfl⟩
      change PParabolic.spatialLength (PParabolic.HilbertVec.toVec y) < r
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec] using hy
  have hmap := F.toHomeomorph.image_closure (Metric.ball (0 : PParabolic.HilbertVec n) r)
  change F '' closure (Metric.ball (0 : PParabolic.HilbertVec n) r) =
    closure (F '' Metric.ball (0 : PParabolic.HilbertVec n) r) at hmap
  rw [hball, ← hmap, closure_ball _ hr.ne']
  ext x
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change PParabolic.spatialLength (PParabolic.HilbertVec.toVec y) ≤ r
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec] using hy
  · intro hx
    refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hx

end Wiener.Capacity

namespace Wiener.Necessity

/-- A source threshold strictly above the intrinsic capacity supremum bounds
the capacity at its own intrinsic radius. This is the compact-capacity estimate
used when selecting the source tail; the compact set and cylinder are the
literal objects from `IntrinsicCapacity`. -/
private theorem intrinsic_capc_le_of_q_above_omega {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hωq : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q) :
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq ≤
      T.threshold * q *
        (PParabolic.intrinsicRadius p j q hq) ^ n := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hxa, _hcap⟩
      exact hxa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hqnot : q ∉ A := by
    intro hmem
    have hle : q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := by
      dsimp [A, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a]
      exact le_csSup hB (Or.inl hmem)
    exact (not_lt_of_ge hle) hωq
  by_contra h
  have hlarge :
      T.threshold * q *
        (PParabolic.intrinsicRadius p j q hq) ^ n <
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq :=
    lt_of_not_ge h
  exact hqnot ⟨hj, hq, hqa, hlarge⟩


/-- The regular-range source increment gives the failed-test bound at the
literal intrinsic radius used by `IntrinsicCapacity`. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hωq : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q) :
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq ≤
        T.threshold * q *
          (PParabolic.intrinsicRadius p j q hq) ^ n ∧
      PParabolic.intrinsicRadius p j q hq =
        PParabolic.Capacity.Necessity.intrinsicRadius p.val q (j : ℤ) := by
  have hcap := Wiener.Necessity.intrinsic_capc_le_of_q_above_omega hn p hp T a ha j hj q hq hqa hωq
  have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by
    simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have hradius : PParabolic.intrinsicRadius p j q hq =
      PParabolic.Capacity.Necessity.intrinsicRadius p.val q (j : ℤ) := by
    unfold PParabolic.intrinsicRadius PParabolic.Capacity.Necessity.intrinsicRadius
    rw [htime]
  exact ⟨hcap, hradius⟩


/-- The singular-range regularized radius is exactly the source intrinsic
radius for the regularized increment at the next dyadic index. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.regularized_wider_radius_eq_intrinsic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (A : ℝ) (hA : 0 < A)
    (a : ℤ) (K : ℝ)
    (hK : 0 < K) (hKlarge : 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val *
      PParabolic.Capacity.Necessity.regularizationGamma p.val) ≤ K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (hne : ∃ i, 0 < d i)
    (i : ℕ) (j : ℕ) (hj : 1 ≤ j) (hidx : a + (i + 1) = (j : ℤ))
    (hdi : 0 < d i)
    (hωd : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T A hA j < d i)
    (hqa : PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i ≤ A) :
    ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i,
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T A hA j <
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i ∧
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i =
        PParabolic.intrinsicRadius p j
          (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
          hq ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T A hA j
          (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) hq ≤
        T.threshold * PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i *
          (PParabolic.intrinsicRadius p j
            (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) hq) ^ n := by
  classical
  have hdom := PParabolic.Capacity.Internal.Necessity.regularized_dominates_d a p.val K p.pos hp2 hK hKlarge
    d hd hs i hdi
  have hqpos : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i :=
    lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) hdi) hdom.2.2.2
  have hqω : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T A hA j <
      PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i :=
    hωd.trans (lt_of_lt_of_le (by nlinarith [hdi]) hdom.2.2.2)
  have hbpos : 0 < PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i :=
    (PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) 
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2])))
      hK d hd hs hne).1 i
  have hrho : 0 < PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i := by
    dsimp [PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius]
    exact mul_pos (by norm_num) (PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val _ _ hbpos)
  have hscale := PParabolic.Capacity.Internal.Necessity.regularized_wider_scale a p.val K p.pos hp2 hK d hd hs hne i
  have htimepos : 0 < PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _
  have hrhopowpos : 0 < PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val :=
    Real.rpow_pos_of_pos hrho _
  have hbase : 0 < PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) /
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val := by
    exact div_pos htimepos hrhopowpos
  have hqpow : (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) ^ (2 - p.val) =
      PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) / PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val := by
    dsimp only [PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ]
    rw [← Real.rpow_mul hbase.le]
    rw [show (1 / (2 - p.val)) * (2 - p.val) = 1 by
      field_simp [ne_of_gt (by linarith : 0 < 2 - p.val)]]
    rw [Real.rpow_one]
  have hqinverse : (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) ^ (p.val - 2) =
      (PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) /
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val)⁻¹ := by
    rw [show p.val - 2 = -(2 - p.val) by ring,
      Real.rpow_neg hqpos.le, hqpow]
  have hrhopow : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val =
      (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) ^ (p.val - 2) *
        PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) := by
    rw [hqinverse]
    field_simp [ne_of_gt htimepos, ne_of_gt hrhopowpos]
  have hsourcepow := PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val
    (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) (a + (i + 1)) p.pos hqpos
  have hradpos := PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val
    (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) (a + (i + 1)) hqpos
  have hpow : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val =
      PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
        (a + (i + 1)) ^ p.val := by
    rw [hrhopow, hsourcepow]
  have hinjRadius : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i =
      PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
        (a + (i + 1)) := by
    have hrecover (x : ℝ) (hx : 0 < x) : (x ^ p.val) ^ (1 / p.val) = x := by
      rw [← Real.rpow_mul hx.le]
      rw [show p.val * (1 / p.val) = 1 by field_simp [p.pos.ne']]
      rw [Real.rpow_one]
    calc
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i =
          (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val) ^ (1 / p.val) :=
        (hrecover _ hrho).symm
      _ = (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
          (a + (i + 1)) ^ p.val) ^ (1 / p.val) := congrArg (fun x : ℝ => x ^ (1 / p.val)) hpow
      _ = PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
          (a + (i + 1)) := hrecover _ hradpos
  have hintrinsicTime : PParabolic.intrinsicTime j =
      PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) := by
    rw [hidx]
    simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have hsourceeq : PParabolic.intrinsicRadius p j
      (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) hqpos =
      PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
        (a + (i + 1)) := by
    unfold PParabolic.intrinsicRadius PParabolic.Capacity.Necessity.intrinsicRadius
    rw [hintrinsicTime]
  have hcap := Wiener.Necessity.intrinsic_capc_le_of_q_above_omega hn p hp T A hA
    j hj (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) hqpos hqa hqω
  exact ⟨hqpos, hqω, hinjRadius.trans hsourceeq.symm, hcap⟩

/-- Assuming `hEsource`, `hω`, and `hρ`, there is a tail `N` and compact
neighborhoods of the inner cores and outer remainders at every later index.
These neighborhoods lie in the stated dyadic bands, and one smooth obstacle
family is equal to `h` near each set and supported in the corresponding
neighborhoods. -/
private theorem exists_source_fixed_tail_obstacles {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val))
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (R0 h δ : ℝ) (hR0 : 0 < R0) (hh : 0 < h) (hδ : 0 < δ)
    (E : ℕ → Set (PParabolic.Space n × ℝ))
    (hEsource : E = fun i : ℕ => Θᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ))))
    (ω : ℕ → ℝ) (hω : Summable ω)
    (ρ : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∃ N : ℕ, 1 ≤ N ∧ (∑' j : ℕ, ω (j + N)) < δ ∧
      ∃ O L : ℕ → Set (PParabolic.Space n × ℝ),
        (∀ i, N ≤ i →
          IsCompact (O i) ∧ IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i) ⊆ interior (O i) ∧
          PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i) ⊆ interior (L i) ∧
          O i ⊆ PParabolic.euclideanBall (2 * ρ i) ×ˢ
            Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
          L i ⊆ {z | 3 * ρ i / 4 < PParabolic.spatialLength z.1 ∧
            z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
              (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)}) ∧
        ∃ R : ℝ, R0 < R ∧
          ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ i, N ≤ i →
            ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
            (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
            (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
              ∀ z ∈ V, ψ i z = h) ∧
            tsupport (ψ i) ⊆ O i ∪ L i ∧
            tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
  classical
  subst E
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i =>
    Θᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
  have htime_pos (i : ℕ) : 0 < PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) :=
    PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)
  have hpartial :
      Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, ω j) atTop
        (𝓝 (∑' j : ℕ, ω j)) :=
    hω.hasSum.tendsto_sum_nat
  let S : ℝ := ∑' j : ℕ, ω j
  have htaildiff :
      Tendsto (fun k : ℕ => S - ∑ j ∈ Finset.range k, ω j) atTop (𝓝 0) := by
    have hconstant : Tendsto (fun _ : ℕ => S) atTop (𝓝 S) := tendsto_const_nhds
    have h := hconstant.sub hpartial
    simpa [S] using h
  have heventually : ∀ᶠ k : ℕ in atTop,
      |S - ∑ j ∈ Finset.range k, ω j| < δ := by
    filter_upwards [htaildiff.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 heventually
  let N : ℕ := max N₀ 1
  have hNlower : 1 ≤ N := le_max_right N₀ 1
  have hNtail : N₀ ≤ N := le_max_left N₀ 1
  have hsmall : (∑' j : ℕ, ω (j + N)) < δ := by
    have hclose := hN₀ N hNtail
    have hsum := hω.sum_add_tsum_nat_add N
    have hEq : (∑' j : ℕ, ω (j + N)) =
        S - ∑ j ∈ Finset.range N, ω j := by
      dsimp [S]
      linarith
    rw [hEq]
    exact (abs_lt.mp hclose).2
  have hclosedBall_eq :
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} =
        (PParabolic.HilbertVec.continuousLinearEquivVec n) ''
          Metric.closedBall (0 : PParabolic.HilbertVec n) R0 := by
    ext x
    constructor
    · intro hx
      change PParabolic.spatialLength x ≤ R0 at hx
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVec_toVec] using hx
    · rintro ⟨x, hx, rfl⟩
      change PParabolic.spatialLength (PParabolic.HilbertVec.toVec x) ≤ R0
      simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVec_toVec] using hx
  have hclosedBallCompact : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} := by
    rw [hclosedBall_eq]
    exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) R0).image
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hbandCompact (i : ℕ) :
      IsCompact ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ))) := by
    exact hclosedBallCompact.prod isCompact_Icc
  have hEcompact (i : ℕ) : IsCompact (E i) := by
    have hclosed : IsClosed (E i) :=
      hΘ.isClosed_compl.inter (hbandCompact i).isClosed
    exact (hbandCompact i).of_isClosed_subset hclosed inter_subset_right
  have hspaceContinuous : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hcoreCompact (i : ℕ) : IsCompact (PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i)) := by
    apply (hEcompact i).inter_right
    exact isClosed_le hspaceContinuous continuous_const
  have houterCompact (i : ℕ) : IsCompact (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i)) := by
    apply (hEcompact i).inter_right
    exact isClosed_le continuous_const hspaceContinuous
  have htimeBand {i : ℕ} {z : PParabolic.Space n × ℝ} (hz : z ∈ E i) :
      z.2 ∈ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) := by
    change z ∈ Θᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ))) at hz
    exact hz.2.2
  have hspatialBound {i : ℕ} {z : PParabolic.Space n × ℝ} (hz : z ∈ E i) :
      PParabolic.spatialLength z.1 ≤ R0 := by
    change z ∈ Θᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ))) at hz
    exact hz.2.1
  have hOexists (i : ℕ) :
      ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i) ⊆ interior K ∧
        K ⊆ PParabolic.euclideanBall (2 * ρ i) ×ˢ
          Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) := by
    let U : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (n := n) (2 * ρ i) ×ˢ
      Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
    have hU : IsOpen U :=
      (PParabolic.Analysis.isOpen_euclideanBall (2 * ρ i)).prod isOpen_Ioo
    have hCU : PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i) ⊆ U := by
      intro z hz
      have hzE : z ∈ E i := hz.1
      have hzρ : PParabolic.spatialLength z.1 ≤ ρ i := hz.2
      have ht := htimeBand hzE
      refine ⟨?_, ?_⟩
      · change PParabolic.spatialLength z.1 < 2 * ρ i
        linarith [hρ i]
      · constructor <;> have hsi := htime_pos i <;> linarith [ht.1, ht.2]
    exact exists_compact_between (hcoreCompact i) hU hCU
  choose O hOcompact hOinner hOregion using hOexists
  have hLexists (i : ℕ) :
      ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i) ⊆ interior K ∧
        K ⊆ {z | 3 * ρ i / 4 < PParabolic.spatialLength z.1 ∧
          z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
            (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} := by
    have hr : 0 < ρ i / 2 := by linarith [hρ i]
    have hloc : ∀ z ∈ PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i),
        2 * (ρ i / 2) ≤ PParabolic.spatialLength z.1 := by
      intro z hz
      change z ∈ E i ∧ ρ i ≤ PParabolic.spatialLength z.1 at hz
      nlinarith [hz.2]
    have htime : ∀ z ∈ PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i),
        z.2 ∈ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) := by
      intro z hz
      exact htimeBand hz.1
    obtain ⟨K, hK, hFK, hKregion, _hEmpty⟩ :=
      PParabolic.Capacity.Internal.Necessity.exists_outer_neighborhood (ρ i / 2) (PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) hr
        (htime_pos i) (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i)) (houterCompact i) hloc htime
    refine ⟨K, hK, hFK, ?_⟩
    intro z hz
    exact ⟨by nlinarith [(hKregion hz).1], (hKregion hz).2⟩
  choose L hLcompact hLouter hLregion using hLexists
  have hcover (i : ℕ) : E i ⊆ interior (O i) ∪ interior (L i) := by
    intro z hz
    have hdecomp := (PParabolic.Capacity.Internal.Necessity.core_remainder_decomposition (E i) (ρ i)).1
    rw [← hdecomp] at hz
    rcases hz with hC | hF
    · exact Or.inl (hOinner i hC)
    · exact Or.inr (hLouter i hF)
  have hgeometry (i : ℕ) : E i ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ (univ : Set ℝ) := by
    intro z hz
    exact ⟨hspatialBound hz, mem_univ _⟩
  have hE (i : ℕ) (hi : N ≤ i) : IsCompact (E i) := hEcompact i
  have hO (i : ℕ) (hi : N ≤ i) : IsCompact (O i) := hOcompact i
  have hL (i : ℕ) (hi : N ≤ i) : IsCompact (L i) := hLcompact i
  obtain ⟨R, hR, ψ, hψ⟩ := PParabolic.Capacity.Internal.Necessity.exists_fixed_tail_smooth_obstacles N E O L h R0 hh hR0
    hE hO hL (fun i _ => hcover i) (fun i _ => hgeometry i)
  refine ⟨N, hNlower, hsmall, O, L, ?_, R, hR, ψ, ?_⟩
  · intro i hi
    exact ⟨hOcompact i, hLcompact i, hOinner i, hLouter i,
      hOregion i, hLregion i⟩
  · exact hψ



private theorem intrinsic_omega_bounds_for_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  constructor
  · change 0 ≤ sSup (A ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · change sSup (A ∪ {0}) ≤ a
    apply csSup_le (s := A ∪ {0}) (by exact ⟨0, Or.inr (Set.mem_singleton 0)⟩)
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le

private theorem regular_source_increment_pos {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) :
    0 < PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j +
      (a / 2) * ((1 / 2 : ℝ) ^ j) := by
  have hω := intrinsic_omega_bounds_for_tail hn p (Or.inr hp2) T a ha j
  have he : 0 < (a / 2) * ((1 / 2 : ℝ) ^ j) :=
    mul_pos (by linarith [ha]) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
  exact add_pos_of_nonneg_of_pos hω.1 he

/-- Assuming `hω`, `hEsource`, and the stated budget bounds, one tail has smooth
obstacles with the intrinsic failed-test capacity bound at every later index.
The capacity bound concerns the intrinsic compact set. -/
private theorem exists_regular_source_fixed_tail_obstacles {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (R0 h δ : ℝ) (hR0 : 0 < R0) (hh : 0 < h) (hδ : 0 < δ)
    (hδa : δ < a) (Csrc : ℝ) (hCsrc : 0 ≤ Csrc)
    (hbudget : Csrc * δ < h / 4)
    (E : ℕ → Set (PParabolic.Space n × ℝ))
    (hEsource : E = fun i : ℕ => Θᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let b : ℕ → ℝ := fun j => ω j + (a / 2) * ((1 / 2 : ℝ) ^ j)
    ∃ N : ℕ, 1 ≤ N ∧ (∑' j : ℕ, b (j + N)) < δ ∧
      Csrc * (∑' j : ℕ, b (j + N)) < h / 4 ∧
      (∀ i, N ≤ i →
        0 < b i ∧ ω i < b i ∧ b i < a ∧
        ∃ hq : 0 < b i,
          PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha i (b i) hq ≤
            T.threshold * b i * (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ)) ^ n ∧
          PParabolic.intrinsicRadius p i (b i) hq =
            PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ)) ∧
      ∃ O L : ℕ → Set (PParabolic.Space n × ℝ),
        (∀ i, N ≤ i →
          IsCompact (O i) ∧ IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore (E i) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ)) ⊆ interior (O i) ∧
          PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ)) ⊆ interior (L i) ∧
          O i ⊆ PParabolic.euclideanBall (2 * PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ)) ×ˢ
            Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
          L i ⊆ {z | 3 * PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ) / 4 <
              PParabolic.spatialLength z.1 ∧
            z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
              (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)}) ∧
        ∃ R : ℝ, R0 < R ∧
          ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ i, N ≤ i →
            ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
            (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
            (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
              ∀ z ∈ V, ψ i z = h) ∧
            tsupport (ψ i) ⊆ O i ∪ L i ∧
            tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
  let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
  let b : ℕ → ℝ := fun j => ω j + (a / 2) * ((1 / 2 : ℝ) ^ j)
  have hωbounds (j : ℕ) : 0 ≤ ω j ∧ ω j ≤ a :=
    intrinsic_omega_bounds_for_tail hn p hp T a ha j
  have hbpos (j : ℕ) : 0 < b j := by
    simpa only [b, ω] using regular_source_increment_pos hn p hp2 T a ha j
  have hepos (j : ℕ) : 0 < (a / 2) * ((1 / 2 : ℝ) ^ j) := by
    exact mul_pos (by linarith [ha]) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have heSummable : Summable (fun j : ℕ => (a / 2) * ((1 / 2 : ℝ) ^ j)) :=
    hgeom.mul_left (a / 2)
  have hbSummable : Summable b := by
    dsimp [b, ω]
    exact hω.add heSummable
  have hrho (j : ℕ) :
      0 < PParabolic.intrinsicRadius p j (b j) (hbpos j) :=
    (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (b j) (hbpos j)).2.1
  obtain ⟨N, hN, hsmall, O, L, hgeomOL, R, hR, ψ, hψ⟩ :=
    exists_source_fixed_tail_obstacles hn p hp Θ hΘ R0 h δ hR0 hh hδ E hEsource b
      hbSummable (fun j => PParabolic.intrinsicRadius p j (b j) (hbpos j)) hrho
  have htail : Summable (fun j : ℕ => b (j + N)) :=
    (summable_nat_add_iff N).2 hbSummable
  have htailterm (i : ℕ) (hi : N ≤ i) : b i ≤ ∑' j : ℕ, b (j + N) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    simpa only [Nat.add_comm] using
      (htail.le_tsum k (fun j _ => add_nonneg (hωbounds (j + N)).1
        (hepos (j + N)).le))
  have hqle (i : ℕ) (hi : N ≤ i) : b i < a :=
    lt_of_le_of_lt (htailterm i hi) (hsmall.trans hδa)
  have hsource (i : ℕ) (hi : N ≤ i) :
      0 < b i ∧ ω i < b i ∧ b i < a ∧
        ∃ hq : 0 < b i,
          PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha i (b i) hq ≤
            T.threshold * b i * (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ)) ^ n ∧
          PParabolic.intrinsicRadius p i (b i) hq =
            PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ) := by
    have hqω : ω i < b i := by
      dsimp [b]
      exact lt_add_of_pos_right _ (hepos i)
    have hqcap := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p hp T a ha i (by omega)
      (b i) (hbpos i) (le_of_lt (hqle i hi)) hqω
    have hradius := hqcap.2
    have hsourceRadius :
        PParabolic.intrinsicRadius p i (b i) (hbpos i) =
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (i : ℤ) := hradius
    exact ⟨hbpos i, hqω, hqle i hi, ⟨hbpos i,
      by simpa only [hsourceRadius] using hqcap.1, hsourceRadius⟩⟩
  have hgeomSource (i : ℕ) (hi : N ≤ i) := hgeomOL i hi
  refine ⟨N, hN, ?_, ?_, ?_, ?_⟩
  · exact hsmall
  · calc
      Csrc * (∑' j : ℕ, b (j + N)) ≤ Csrc * δ :=
        mul_le_mul_of_nonneg_left hsmall.le hCsrc
      _ < h / 4 := hbudget
  · exact hsource
  · refine ⟨O, L, ?_, ?_⟩
    · intro i hi
      have hgeom := hgeomSource i hi
      rcases hsource i hi with ⟨_, _, _, ⟨_, _, hradius⟩⟩
      simpa only [hradius] using hgeom
    · refine ⟨R, hR, ψ, ?_⟩
      intro i hi
      exact hψ i hi



private theorem regularized_sequence_le_tsum {α K : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (j : ℕ) :
    PParabolic.Capacity.Necessity.regularizedSequence α K d j ≤ K * ∑' i : ℕ, d i := by
  have hterm (i : ℕ) :
      0 ≤ PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i + 1) ∧
      PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i + 1) ≤ 1 := by
    unfold PParabolic.Capacity.Internal.Necessity.regularizationKernel
    exact ⟨pow_nonneg hα.le _, pow_le_one₀ hα.le hα1.le⟩
  have hrow : Summable (fun i : ℕ => PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i + 1) * d i) :=
    hs.of_nonneg_of_le
      (fun i => mul_nonneg (hterm i).1 (hd i))
      (fun i => mul_le_of_le_one_left (hd i) (hterm i).2)
  have hsum := Summable.tsum_le_tsum
    (fun i => mul_le_of_le_one_left (hd i) (hterm i).2) hrow hs
  unfold PParabolic.Capacity.Necessity.regularizedSequence
  exact mul_le_mul_of_nonneg_left hsum hK.le

/-- On the singular source range, a summable excess is regularized into the
actual wider source radii, with the failed-test capacity bound at each such
radius. The tail is selected from the source sequence itself. -/
private theorem exists_singular_source_radius_capacity_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (R0 : ℝ) (hR0 : 0 < R0)
    (E : ℕ → Set (PParabolic.Space n × ℝ))
    (hEsource : E = fun i : ℕ => Θᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    let γ : ℝ := PParabolic.Capacity.Necessity.regularizationGamma p.val
    let K : ℝ := 2 / (α * γ)
    let η : ℝ := a * α / 4
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < η ∧
      ∀ i : ℕ,
        ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i,
          ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i ∧
          PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i ≤ a ∧
          PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i =
            PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i)
              ((N0 + i : ℕ) : ℤ) ∧
          PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha (N0 + i)
              (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i) hq ≤
            T.threshold * PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i *
              (PParabolic.Capacity.Necessity.intrinsicRadius p.val
                (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i)
                ((N0 + i : ℕ) : ℤ)) ^ n := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inl ⟨hpc, hp2⟩
  let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let γ : ℝ := PParabolic.Capacity.Necessity.regularizationGamma p.val
  let K : ℝ := 2 / (α * γ)
  let η : ℝ := a * α / 4
  let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
  have hα : 0 < α := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hγ : 0 < γ := by
    dsimp [γ, PParabolic.Capacity.Necessity.regularizationGamma]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (by norm_num) (mul_pos hα hγ)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hωbounds (j : ℕ) : 0 ≤ ω j ∧ ω j ≤ a :=
    intrinsic_omega_bounds_for_tail hn p hp T a ha j
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hsourceSum : Summable dSource := by
    dsimp [dSource, ω]
    exact hω.add hgeom
  have hdSource (j : ℕ) : 0 < dSource j := by
    dsimp [dSource]
    exact add_pos_of_nonneg_of_pos (hωbounds j).1
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
  have hdSourceOmega (j : ℕ) : ω j < dSource j := by
    dsimp [dSource]
    exact lt_add_of_pos_right _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
  have hdSourceNonneg (j : ℕ) : 0 ≤ dSource j := (hdSource j).le
  have hOne : 0 < (1 : ℝ) := by norm_num
  obtain ⟨N0, hN0, hsmall, _O, _L, _hOL, _R, _hR, _ψ, _hψ⟩ :=
    exists_source_fixed_tail_obstacles hn p hp Θ hΘ R0 1 η hR0 hOne hη E hEsource
      dSource hsourceSum (fun _ => 1) (fun _ => hOne)
  let d : ℕ → ℝ := fun i => dSource (i + N0)
  have hd : ∀ i, 0 ≤ d i := fun i => (hdSource (i + N0)).le
  have hds : Summable d := (summable_nat_add_iff N0).2 hsourceSum
  have hdi : ∀ i, 0 < d i := fun i => hdSource (i + N0)
  have hne : ∃ i, 0 < d i := ⟨0, hdi 0⟩
  have htail : (∑' i : ℕ, d i) < η := by
    simpa only [d] using hsmall
  have hKlarge : 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val) ≤ K := by
    dsimp [K, α, γ]
    exact le_rfl
  let base : ℤ := (N0 : ℤ) - 1
  have hsourceIndex (i : ℕ) : base + (i + 1) = ((N0 + i : ℕ) : ℤ) := by
    dsimp [base]
    omega
  have hqdata (i : ℕ) :
      0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
      ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
      PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ≤ a := by
    have hdom := PParabolic.Capacity.Internal.Necessity.regularized_dominates_d base p.val K p.pos hp2 hK hKlarge
      d hd hds i (hdi i)
    have hqpos : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i :=
      lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) (hdi i)) hdom.2.2.2
    have hqiOmega : ω (N0 + i) < d i := by
      dsimp [d]
      simpa only [Nat.add_comm] using hdSourceOmega (N0 + i)
    have hdouble : d i < 2 * d i := by nlinarith [hdi i]
    have hqiOmega' : ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i :=
      lt_of_lt_of_le hqiOmega (le_trans hdouble.le hdom.2.2.2)
    have hscale := PParabolic.Capacity.Internal.Necessity.regularized_wider_scale base p.val K p.pos hp2 hK d hd hds hne i
    have hseq := regularized_sequence_le_tsum hα hα1 hK d hd hds i
    have hsumsmall : PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) < a := by
      have hmult := mul_lt_mul_of_pos_left htail (mul_pos hγ hK)
      dsimp [η] at hmult
      have hred : PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (a * α / 4) = a / 2 := by
        dsimp [K]
        field_simp [ne_of_gt hα, ne_of_gt hγ]
        ring
      have hmult' : PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) < a / 2 := by
        nlinarith [hmult, hred]
      linarith
    have hqle : PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ≤ a := by
      rw [hscale.2]
      have hseq' : PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i ≤
          K * ∑' k : ℕ, d k := by
        simpa only [α] using hseq
      nlinarith [hseq', hγ, hK]
    exact ⟨hqpos, hqiOmega', hqle⟩
  have hsource (i : ℕ) :
      ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
        ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ≤ a ∧
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i =
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i)
            ((N0 + i : ℕ) : ℤ) ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha (N0 + i)
            (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq ≤
          T.threshold * PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i *
            (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i)
              ((N0 + i : ℕ) : ℤ)) ^ n := by
    obtain ⟨hqpos, hqomega, hqle⟩ := hqdata i
    have hregularized := PParabolic.Capacity.Internal.Necessity.regularized_wider_radius_eq_intrinsic hn p hp hp2 T a ha
      base K hK hKlarge d hd hds hne i (N0 + i) (by omega)
      (hsourceIndex i) (hdi i) (by simpa only [d, Nat.add_comm] using hdSourceOmega (N0 + i))
      hqle
    rcases hregularized with ⟨_hpos, _hqomega, hradius, hcap⟩
    have hDirect := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p hp T a ha
      (N0 + i) (by omega) (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hqpos
      hqle hqomega
    have hrad : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i =
        PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i)
          ((N0 + i : ℕ) : ℤ) := hradius.trans hDirect.2
    exact ⟨hqpos, hqomega, hqle, hrad, by simpa only [hDirect.2] using hDirect.1⟩
  refine ⟨N0, hN0, ?_, ?_⟩
  · simpa only [dSource] using hsmall
  · intro i
    simpa only [base, d] using hsource i


/-- The actual inner core has a compact neighborhood in the prescribed
spatial and temporal margins, with the source doubled capacity bound. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hωq : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q) (R0 : ℝ) :
    let ρ := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * s) (-2 * s))
    ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder d),
      (PParabolic.Capacity.Internal.Necessity.innerCore E ρ ≠ ∅ → PParabolic.intrinsicTestSet T j q hq ⊆ interior O) ∧
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior O ∧
      (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O = ∅) ∧
      O ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ Ioo (-9 * s / 2) (-3 * s / 2) ∧
      let dO : PParabolic.CapacityDatum n :=
        { d with compactSet := O, isCompact := hO, subset := hOQ }
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
          (Subtype.val ⁻¹' O) < ⊤ ∧
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
          (Subtype.val ⁻¹' O)).toReal ≤ 2 * T.threshold * q * ρ ^ n := by
  classical
  let ρ := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
    Icc (-4 * s) (-2 * s))
  have hρ : 0 < ρ := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hs : 0 < s := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j : ℤ)
  have htime : PParabolic.intrinsicTime j = s := by
    simp [s, PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have hQopen : IsOpen (PParabolic.Capacity.cylinder d) := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  let U : Set (PParabolic.Space n × ℝ) :=
    (PParabolic.euclideanBall (2 * ρ) ×ˢ Ioo (-9 * s / 2) (-3 * s / 2)) ∩
      PParabolic.Capacity.cylinder d
  have hUopen : IsOpen U :=
    ((PParabolic.Analysis.isOpen_euclideanBall (2 * ρ)).prod isOpen_Ioo).inter hQopen
  have hKU : d.compactSet ⊆ U := by
    intro z hz
    have hK : z ∈ PParabolic.intrinsicTestSet T j q hq := hz
    have hx : PParabolic.spatialLength z.1 ≤ ρ := by
      have hh := hK.2.1
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source ρ hρ] at hh
      exact hh
    have ht : z.2 ∈ Icc (-4 * s) (-2 * s) := by
      have hh := hK.2.2
      simpa only [htime] using hh
    refine ⟨⟨?_, ?_⟩, d.subset hz⟩
    · change PParabolic.spatialLength z.1 < 2 * ρ
      linarith
    · exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hCoreK : PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ PParabolic.intrinsicTestSet T j q hq := by
    intro z hz
    have hE : z ∈ E := hz.1
    have hx : PParabolic.spatialLength z.1 ≤ ρ := hz.2
    have hclose : z.1 ∈ closure (PParabolic.euclideanBall ρ) := by
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source ρ hρ]
      exact hx
    change z ∈ T.thetaᶜ ∧
      z.1 ∈ closure (PParabolic.euclideanBall ρ) ∧
      z.2 ∈ Icc (-4 * PParabolic.intrinsicTime j)
        (-2 * PParabolic.intrinsicTime j)
    refine ⟨hE.1, hclose, ?_⟩
    simpa only [htime] using hE.2.2
  let B : ℝ := T.threshold * q * ρ ^ n
  have hB : 0 < B := by
    dsimp [B]
    exact mul_pos (mul_pos T.threshold_pos hq) (pow_pos hρ n)
  have hcap :
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet)).toReal ≤ B := by
    simpa only [d, B, ρ, PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a] using
      Wiener.Necessity.intrinsic_capc_le_of_q_above_omega hn p hp T a ha j hj q hq hqa hωq
  by_cases hEmpty : PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅
  · refine ⟨∅, isCompact_empty, empty_subset _, ?_, ?_, ?_, empty_subset _, ?_, ?_⟩
    · exact fun hne => (hne hEmpty).elim
    · rw [hEmpty]
      exact empty_subset _
    · intro _
      rfl
    · simp only [preimage_empty, measure_empty, ENNReal.zero_lt_top]
    · simp only [preimage_empty, measure_empty, ENNReal.toReal_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) T.threshold_pos.le)
        hq.le) (pow_nonneg hρ.le _)
  · obtain ⟨O, hO, hOQ, hKinside, hOU, hfinite, hclose⟩ :=
      Wiener.Capacity.compact_capacity_outer_neighborhood_source hn p hp d U hUopen
        hKU inter_subset_right B hB
    refine ⟨O, hO, hOQ, fun _ => hKinside, hCoreK.trans hKinside,
      fun he => (hEmpty he).elim, ?_, hfinite, ?_⟩
    · exact hOU.trans inter_subset_left
    · dsimp [B] at hclose hcap
      linarith



/-- For a source tail of increments above `omega_a`, choose the actual inner
neighborhoods with the doubled finite-cylinder capacity estimate, the outer
separation neighborhoods, and one fixed smooth obstacle family. -/
private theorem fixed_source_tail_with_inner_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (N : ℕ) (hN : 1 ≤ N) (q : {i : ℕ // N ≤ i} → ℝ)
    (hq : ∀ i, 0 < q i) (hqa : ∀ i, q i ≤ a)
    (hωq : ∀ i, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i.val < q i)
    (R0 h : ℝ) (hR0 : 0 < R0) (hh : 0 < h) :
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ O L : ℕ → Set (PParabolic.Space n × ℝ),
      (∀ i (hi : N ≤ i),
        let qi := q ⟨i, hi⟩
        let hqi := hq ⟨i, hi⟩
        let ρ := PParabolic.intrinsicRadius p i qi hqi
        let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
        ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
          IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
          (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
          O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
            Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
          PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
          (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
          L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
            z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
              (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
          let dO : PParabolic.CapacityDatum n :=
            { d with compactSet := O i, isCompact := hO, subset := hOQ }
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
              (Subtype.val ⁻¹' O i) < ⊤ ∧
          ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
              (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
      ∃ R : ℝ, R0 < R ∧
        ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ i, N ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = h) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
  classical
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
  let ρ (i : ℕ) (hi : N ≤ i) :=
    PParabolic.intrinsicRadius p i (q ⟨i, hi⟩) (hq ⟨i, hi⟩)
  let d (i : ℕ) (hi : N ≤ i) :=
    PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i (q ⟨i, hi⟩) (hq ⟨i, hi⟩)
  have hρ (i : ℕ) (hi : N ≤ i) : 0 < ρ i hi :=
    (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p i (q ⟨i, hi⟩) (hq ⟨i, hi⟩)).2.1
  have hball : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} := by
    rw [← PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R0 hR0]
    exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) R0).isCompact_closure
  have hE (i : ℕ) : IsCompact (E i) := by
    have hband : IsCompact ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ))) :=
      hball.prod isCompact_Icc
    have hclosed : IsClosed (E i) := T.isOpen.isClosed_compl.inter hband.isClosed
    exact hband.of_isClosed_subset hclosed inter_subset_right
  have hspace : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hOexists (i : ℕ) : ∃ O : Set (PParabolic.Space n × ℝ), IsCompact O ∧
      ∀ hi : N ≤ i, ∃ hOQ : O ⊆ PParabolic.Capacity.cylinder (d i hi),
        PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i hi) ⊆ interior O ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i hi) = ∅ → O = ∅) ∧
        O ⊆ PParabolic.euclideanBall (2 * ρ i hi) ×ˢ
          Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
        ∃ hO : IsCompact O,
          let dO : PParabolic.CapacityDatum n :=
            { d i hi with compactSet := O, isCompact := hO, subset := hOQ }
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
              (Subtype.val ⁻¹' O) < ⊤ ∧
          ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
              (Subtype.val ⁻¹' O)).toReal ≤
            2 * T.threshold * q ⟨i, hi⟩ * (ρ i hi) ^ n := by
    by_cases hi : N ≤ i
    · obtain ⟨O, hO, hOQ, _hK, hcore, hempty, hregion, hfinite, hcap⟩ :=
        PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source hn p hp T a ha i (by omega)
          (q ⟨i, hi⟩) (hq ⟨i, hi⟩) (hqa ⟨i, hi⟩) (hωq ⟨i, hi⟩) R0
      refine ⟨O, hO, ?_⟩
      intro hi'
      exact ⟨hOQ, hcore, hempty, hregion, hO, hfinite, hcap⟩
    · exact ⟨∅, isCompact_empty, fun hi' => (hi hi').elim⟩
  choose O hOcompact hOprop using hOexists
  have hLexists (i : ℕ) : ∃ L : Set (PParabolic.Space n × ℝ), IsCompact L ∧
      ∀ hi : N ≤ i,
        PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i hi) ⊆ interior L ∧
        (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i hi) = ∅ → L = ∅) ∧
        L ⊆ {z | 3 * ρ i hi / 4 < PParabolic.spatialLength z.1 ∧
          z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
            (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} := by
    by_cases hi : N ≤ i
    · have hFcompact : IsCompact (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i hi)) :=
        (hE i).inter_right (isClosed_le continuous_const hspace)
      have hloc : ∀ z ∈ PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i hi),
          2 * (ρ i hi / 2) ≤ PParabolic.spatialLength z.1 := by
        intro z hz
        change z ∈ E i ∧ ρ i hi ≤ PParabolic.spatialLength z.1 at hz
        linarith [hz.2]
      have htime : ∀ z ∈ PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i hi),
          z.2 ∈ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) :=
        fun _ hz => hz.1.2.2
      obtain ⟨L, hL, hFL, hregion, hempty⟩ := PParabolic.Capacity.Internal.Necessity.exists_outer_neighborhood
        (ρ i hi / 2) (PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (by linarith [hρ i hi])
        (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _) (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i hi)) hFcompact hloc htime
      refine ⟨L, hL, ?_⟩
      intro hi'
      refine ⟨hFL, hempty, ?_⟩
      intro z hz
      exact ⟨by linarith [(hregion hz).1], (hregion hz).2⟩
    · exact ⟨∅, isCompact_empty, fun hi' => (hi hi').elim⟩
  choose L hLcompact hLprop using hLexists
  have hcover (i : ℕ) (hi : N ≤ i) : E i ⊆ interior (O i) ∪ interior (L i) := by
    obtain ⟨_hOQ, hcore, _hempty, _hregion, _hO, _hfinite, _hcap⟩ := hOprop i hi
    have houter := (hLprop i hi).1
    intro z hz
    have heq := (PParabolic.Capacity.Internal.Necessity.core_remainder_decomposition (E i) (ρ i hi)).1
    rw [← heq] at hz
    rcases hz with hz | hz
    · exact Or.inl (hcore hz)
    · exact Or.inr (houter hz)
  have hgeometry (i : ℕ) (_hi : N ≤ i) : E i ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ (univ : Set ℝ) := by
    intro z hz
    exact ⟨hz.2.1, mem_univ _⟩
  obtain ⟨R, hR, ψ, hψ⟩ := PParabolic.Capacity.Internal.Necessity.exists_fixed_tail_smooth_obstacles N E O L h R0 hh hR0
    (fun i _ => hE i) (fun i _ => hOcompact i) (fun i _ => hLcompact i)
    hcover hgeometry
  refine ⟨O, L, ?_, R, hR, ψ, hψ⟩
  intro i hi
  obtain ⟨hOQ, hcore, hOempty, hOregion, hO, hfinite, hcap⟩ := hOprop i hi
  obtain ⟨houter, hLempty, hLregion⟩ := hLprop i hi
  exact ⟨hO, hOQ, hLcompact i, hcore, hOempty, hOregion, houter, hLempty,
    hLregion, hfinite, hcap⟩



/-- The regular source tail is selected from the convergent Wiener series,
with its small-budget bound and fixed inner-capacity-controlled obstacles. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.regular_source_tail_fixed_inner_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (R0 h Csrc : ℝ) (hR0 : 0 < R0) (hh : 0 < h) (hCsrc : 0 ≤ Csrc) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
    let b : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j +
      (a / 2) * ((1 / 2 : ℝ) ^ j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N : ℕ, 1 ≤ N ∧ Csrc * (∑' j : ℕ, b (j + N)) < h / 4 ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N ≤ i),
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i < b i ∧ b i < a ∧
          ∃ hbi : 0 < b i,
            let ρ := PParabolic.intrinsicRadius p i (b i) hbi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i (b i) hbi
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * b i * ρ ^ n) ∧
        (∀ i, N ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = h) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
  let b : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j +
    (a / 2) * ((1 / 2 : ℝ) ^ j)
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
  let δ : ℝ := min (a / 2) (h / (8 * (Csrc + 1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · linarith
    · exact div_pos hh (by positivity)
  have hδa : δ < a := by
    dsimp [δ]
    exact (min_le_left _ _).trans_lt (by linarith [ha])
  have hbudget : Csrc * δ < h / 4 := by
    have hden : 0 < Csrc + 1 := by linarith
    have hfrac : Csrc / (Csrc + 1) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
    have hscaled : Csrc * (h / (8 * (Csrc + 1))) = h / 8 * (Csrc / (Csrc + 1)) := by
      field_simp [ne_of_gt hden]
    have hsmall : Csrc * (h / (8 * (Csrc + 1))) ≤ h / 8 := by
      rw [hscaled]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hfrac (show 0 ≤ h / 8 by positivity)
    calc
      Csrc * δ ≤ Csrc * (h / (8 * (Csrc + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hCsrc
      _ ≤ h / 8 := hsmall
      _ < h / 4 := by linarith
  obtain ⟨N, hN, _hsmall, hbudgetN, hsource, _O, _L, _hOL, _R, _hR, _ψ, _hψ⟩ :=
    Wiener.Necessity.exists_regular_source_fixed_tail_obstacles hn p hp2 T a ha hω T.theta T.isOpen
      R0 h δ hR0 hh hδ hδa Csrc hCsrc hbudget E rfl
  let q : {i : ℕ // N ≤ i} → ℝ := fun i => b i.val
  have hq (i : {i : ℕ // N ≤ i}) : 0 < q i :=
    Wiener.Necessity.regular_source_increment_pos hn p hp2 T a ha i.val
  have hqa (i : {i : ℕ // N ≤ i}) : q i ≤ a :=
    (hsource i.val i.property).2.2.1.le
  have hωq (i : {i : ℕ // N ≤ i}) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i.val < q i :=
    (hsource i.val i.property).2.1
  obtain ⟨O, L, hOL, R, hR, ψ, hψ⟩ :=
    Wiener.Necessity.fixed_source_tail_with_inner_capacity hn p hp T a ha N hN q hq hqa hωq
      R0 h hR0 hh
  refine ⟨N, hN, hbudgetN, O, L, R, ψ, hR, ?_, hψ⟩
  intro i hi
  have hs := hsource i hi
  obtain ⟨hO, hOQ, hRest⟩ := hOL i hi
  exact ⟨hs.2.1, hs.2.2.1, hq ⟨i, hi⟩, hO, hOQ, hRest⟩


/-- On the singular source range, a summable excess is regularized into the
actual wider source radii, with the failed-test capacity bound at each such
radius. The tail is selected from the source sequence itself. -/
private theorem exists_singular_source_radius_capacity_small_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (δ : ℝ) (hδ : 0 < δ)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (R0 : ℝ) (hR0 : 0 < R0)
    (E : ℕ → Set (PParabolic.Space n × ℝ))
    (hEsource : E = fun i : ℕ => Θᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    let γ : ℝ := PParabolic.Capacity.Necessity.regularizationGamma p.val
    let K : ℝ := 2 / (α * γ)
    let η : ℝ := min (a * α / 4) δ
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < η ∧
      ∀ i : ℕ,
        ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i,
          ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i ∧
          PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i < a ∧
          PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i =
            PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i)
              ((N0 + i : ℕ) : ℤ) ∧
          PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha (N0 + i)
              (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i) hq ≤
            T.threshold * PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i *
              (PParabolic.Capacity.Necessity.intrinsicRadius p.val
                (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N0 : ℤ) - 1) p.val K (fun k : ℕ => dSource (k + N0)) i)
                ((N0 + i : ℕ) : ℤ)) ^ n := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inl ⟨hpc, hp2⟩
  let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let γ : ℝ := PParabolic.Capacity.Necessity.regularizationGamma p.val
  let K : ℝ := 2 / (α * γ)
  let η : ℝ := min (a * α / 4) δ
  let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
  have hα : 0 < α := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hγ : 0 < γ := by
    dsimp [γ, PParabolic.Capacity.Necessity.regularizationGamma]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (by norm_num) (mul_pos hα hγ)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by positivity) hδ
  have hωbounds (j : ℕ) : 0 ≤ ω j ∧ ω j ≤ a :=
    intrinsic_omega_bounds_for_tail hn p hp T a ha j
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hsourceSum : Summable dSource := by
    dsimp [dSource, ω]
    exact hω.add hgeom
  have hdSource (j : ℕ) : 0 < dSource j := by
    dsimp [dSource]
    exact add_pos_of_nonneg_of_pos (hωbounds j).1
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
  have hdSourceOmega (j : ℕ) : ω j < dSource j := by
    dsimp [dSource]
    exact lt_add_of_pos_right _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
  have hdSourceNonneg (j : ℕ) : 0 ≤ dSource j := (hdSource j).le
  have hOne : 0 < (1 : ℝ) := by norm_num
  obtain ⟨N0, hN0, hsmall, _O, _L, _hOL, _R, _hR, _ψ, _hψ⟩ :=
    exists_source_fixed_tail_obstacles hn p hp Θ hΘ R0 1 η hR0 hOne hη E hEsource
      dSource hsourceSum (fun _ => 1) (fun _ => hOne)
  let d : ℕ → ℝ := fun i => dSource (i + N0)
  have hd : ∀ i, 0 ≤ d i := fun i => (hdSource (i + N0)).le
  have hds : Summable d := (summable_nat_add_iff N0).2 hsourceSum
  have hdi : ∀ i, 0 < d i := fun i => hdSource (i + N0)
  have hne : ∃ i, 0 < d i := ⟨0, hdi 0⟩
  have htail : (∑' i : ℕ, d i) < η := by
    simpa only [d] using hsmall
  have hKlarge : 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val) ≤ K := by
    dsimp [K, α, γ]
    exact le_rfl
  let base : ℤ := (N0 : ℤ) - 1
  have hsourceIndex (i : ℕ) : base + (i + 1) = ((N0 + i : ℕ) : ℤ) := by
    dsimp [base]
    omega
  have hqdata (i : ℕ) :
      0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
      ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
      PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i < a := by
    have hdom := PParabolic.Capacity.Internal.Necessity.regularized_dominates_d base p.val K p.pos hp2 hK hKlarge
      d hd hds i (hdi i)
    have hqpos : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i :=
      lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) (hdi i)) hdom.2.2.2
    have hqiOmega : ω (N0 + i) < d i := by
      dsimp [d]
      simpa only [Nat.add_comm] using hdSourceOmega (N0 + i)
    have hdouble : d i < 2 * d i := by nlinarith [hdi i]
    have hqiOmega' : ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i :=
      lt_of_lt_of_le hqiOmega (le_trans hdouble.le hdom.2.2.2)
    have hscale := PParabolic.Capacity.Internal.Necessity.regularized_wider_scale base p.val K p.pos hp2 hK d hd hds hne i
    have hseq := regularized_sequence_le_tsum hα hα1 hK d hd hds i
    have hsumsmall : PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) < a := by
      have htailA : (∑' k : ℕ, d k) < a * α / 4 :=
        htail.trans_le (min_le_left _ _)
      have hmult := mul_lt_mul_of_pos_left htailA (mul_pos hγ hK)
      have hred : PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (a * α / 4) = a / 2 := by
        dsimp [K]
        field_simp [ne_of_gt hα, ne_of_gt hγ]
        ring
      have hmult' : PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) < a / 2 := by
        nlinarith [hmult, hred]
      linarith
    have hqle : PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i < a := by
      rw [hscale.2]
      have hseq' : PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i ≤
          K * ∑' k : ℕ, d k := by
        simpa only [α] using hseq
      nlinarith [hseq', hγ, hK]
    exact ⟨hqpos, hqiOmega', hqle⟩
  have hsource (i : ℕ) :
      ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
        ω (N0 + i) < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i < a ∧
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i =
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i)
            ((N0 + i : ℕ) : ℤ) ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha (N0 + i)
            (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq ≤
          T.threshold * PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i *
            (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i)
              ((N0 + i : ℕ) : ℤ)) ^ n := by
    obtain ⟨hqpos, hqomega, hqle⟩ := hqdata i
    have hregularized := PParabolic.Capacity.Internal.Necessity.regularized_wider_radius_eq_intrinsic hn p hp hp2 T a ha
      base K hK hKlarge d hd hds hne i (N0 + i) (by omega)
      (hsourceIndex i) (hdi i) (by simpa only [d, Nat.add_comm] using hdSourceOmega (N0 + i))
      hqle.le
    rcases hregularized with ⟨_hpos, _hqomega, hradius, hcap⟩
    have hDirect := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p hp T a ha
      (N0 + i) (by omega) (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hqpos
      hqle.le hqomega
    have hrad : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i =
        PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i)
          ((N0 + i : ℕ) : ℤ) := hradius.trans hDirect.2
    exact ⟨hqpos, hqomega, hqle, hrad, by simpa only [hDirect.2] using hDirect.1⟩
  refine ⟨N0, hN0, ?_, ?_⟩
  · simpa only [dSource] using hsmall
  · intro i
    simpa only [base, d] using hsource i




/-- The singular source tail uses the regularized wider radii to choose one
fixed family of inner-capacity-controlled neighborhoods and smooth obstacles. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (δ : ℝ) (hδ : 0 < δ) (R0 : ℝ) (hR0 : 0 < R0) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < δ ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k + N0)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       (∑' k : ℕ, bseq k) ≤
         K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) / (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) *
           (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧
         PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k + 1) ∧
         bseq (k + 1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N0 ≤ i),
          let dseq : ℕ → ℝ := fun k => dSource (k + N0)
          let base : ℤ := (N0 : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq (i - N0)
          ω i < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) = ρ ∧
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N0 ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inl ⟨hpc, hp2⟩
  let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let γ : ℝ := PParabolic.Capacity.Necessity.regularizationGamma p.val
  let K : ℝ := 2 / (α * γ)
  let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
  obtain ⟨N0, hN0, hsmall, hsource⟩ :=
    Wiener.Necessity.exists_singular_source_radius_capacity_small_tail hn p hpc hp2 T a ha hω δ hδ
      T.theta T.isOpen R0 hR0 E rfl
  have hsmallδ : (∑' j : ℕ, dSource (j + N0)) < δ := by
    exact hsmall.trans_le (min_le_right _ _)
  let dseq : ℕ → ℝ := fun k => dSource (k + N0)
  have hα : 0 < α := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hγ : 0 < γ := by
    dsimp [γ, PParabolic.Capacity.Necessity.regularizationGamma]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (by norm_num) (mul_pos hα hγ)
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hdsSource : Summable dSource := by
    dsimp [dSource, ω]
    exact hω.add hgeom
  have hds : Summable dseq := (summable_nat_add_iff N0).2 hdsSource
  have hdpositive (k : ℕ) : 0 < dseq k := by
    dsimp [dseq, dSource]
    exact add_pos_of_nonneg_of_pos
      (Wiener.Necessity.intrinsic_omega_bounds_for_tail hn p hp T a ha (k + N0)).1
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + N0))
  have hdnonneg (k : ℕ) : 0 ≤ dseq k := (hdpositive k).le
  have hne : ∃ k, 0 < dseq k := ⟨0, hdpositive 0⟩
  have hsum := PParabolic.Capacity.Internal.Necessity.regularized_sequence_sum α K hα hα1 hK dseq hdnonneg hds
  have hratio := PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK dseq hdnonneg hds hne
  let base : ℤ := (N0 : ℤ) - 1
  let q : {i : ℕ // N0 ≤ i} → ℝ := fun i =>
    PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq (i.val - N0)
  have hq (i : {i : ℕ // N0 ≤ i}) : 0 < q i :=
    (hsource (i.val - N0)).choose
  have hidx (i : {i : ℕ // N0 ≤ i}) : N0 + (i.val - N0) = i.val := by omega
  have hωq (i : {i : ℕ // N0 ≤ i}) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i.val < q i := by
    have hs := (hsource (i.val - N0)).choose_spec.1
    simpa only [q, dseq, dSource, ω, base, K, α, γ, hidx i] using hs
  have hqalt (i : {i : ℕ // N0 ≤ i}) : q i < a := by
    have hs := (hsource (i.val - N0)).choose_spec.2.1
    simpa only [q, dseq, dSource, ω, base, K, α, γ] using hs
  have hqa (i : {i : ℕ // N0 ≤ i}) : q i ≤ a := (hqalt i).le
  obtain ⟨O, L, hOL, R, hR, ψ, hψ⟩ :=
    Wiener.Necessity.fixed_source_tail_with_inner_capacity hn p hp T a ha N0 hN0 q hq hqa hωq
      R0 a hR0 ha
  refine ⟨N0, hN0, hsmallδ, ?_, O, L, R, ψ, hR, ?_, hψ⟩
  · refine ⟨hsum.1, hsum.2.2, ?_⟩
    intro k
    exact ⟨hratio.1 k, (hratio.2 k).1, (hratio.2 k).2⟩
  · intro i hi
    let t : {i : ℕ // N0 ≤ i} := ⟨i, hi⟩
    have hdir := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p hp T a ha i (by omega)
      (q t) (hq t) (hqa t) (hωq t)
    have hwide0 := (hsource (i - N0)).choose_spec.2.2.1
    have hwide : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) =
        PParabolic.intrinsicRadius p i (q t) (hq t) := by
      have hid : N0 + (i - N0) = i := by omega
      have hwide' : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) =
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (q t) (i : ℤ) := by
        simpa only [q, t, dseq, dSource, ω, base, K, α, γ, hid] using hwide0
      exact hwide'.trans hdir.2.symm
    obtain ⟨hO, hOQ, hRest⟩ := hOL i hi
    exact ⟨hωq t, hqalt t, hq t, hwide, hO, hOQ, hRest⟩

end Wiener.Necessity
end


namespace Wiener.Necessity
open MeasureTheory Wiener
open scoped Topology

/-- For a continuous obstacle, the limit is the exact reduction potential on
the source continuation cylinder. Its value at every point is also the
source canonical representative. This identifies the potential used at a
finite maximum with the source obstacle, rather than an arbitrary bounded
supersolution. -/
private theorem continuous_obstacle_source_potential_canonical_value {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a T : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (hbT : b < T) (hcT : c < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ (Ue8 U : PParabolic.Space n × ℝ → ℝ),
      ContinuousOn Ue8 (closure (PParabolic.euclideanBall R) ×ˢ Set.Icc b T) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Set.Icc b T) ∧
      (∀ z ∈ Q, Ue8 z = U z ∧
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = (Ue8 z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (Ue8 z : EReal)) ∧
      (∀ z ∈ Q, 0 ≤ U z ∧ U z ≤ a) ∧
      (∀ z (hz : z ∈ Q),
        (U z : EReal) = PParabolic.pastEssLiminf Q U ⟨z, hz⟩ ∧
        (U z : EReal) = PParabolic.essLiminf Q U ⟨z, hz⟩) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hQ : IsOpen Q := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Set.Ioo b T)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨Ue8, hUe8cont, _hEnvelope, _hEnvelopeAE, hE8red, _hE8limit⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification
      hn p hp R b c a T hR hbc ha hbT hcT ψ hψ hψcompact hψsupport hψbounds
  obtain ⟨U, hUcont, _hweak, hUrange, _hbottom, _hlateral, _htrace,
      _hcontact, _hoffsource, _hweakMinimal, hUsuper, _hpointwiseMinimal, hRed⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source
      hn p hp R b T a hR hbT ha ψ hψ hψcompact
      (hψsupport.trans (by
        intro z hz
        exact ⟨hz.1, hz.2.1, hz.2.2.trans hcT⟩)) hψbounds
  have hUeq (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : Ue8 z = U z := by
    apply EReal.coe_injective
    exact (hE8red z hz).1.symm.trans (hRed z hz).1
  have hloc : ∀ z ∈ Q, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ Q, |U y| ≤ M := by
    intro z hz
    refine ⟨Q, hQ.mem_nhds hz, a, ?_⟩
    intro y hy
    have hyC : y ∈ closure (PParabolic.euclideanBall R) ×ˢ Set.Icc b T :=
      ⟨subset_closure hy.2.1, hy.2.2.1.le, hy.2.2.2.le⟩
    have hb := hUrange y hyC
    rw [abs_of_nonneg hb.1]
    exact hb.2.1
  have hcanonical :=
    PParabolic.Perron.Internal.Legacy.Capacity.bounded_superparabolic_pointwise_canonical_source
      hn p hp Q hQ U hUsuper hloc
  refine ⟨Ue8, U, hUe8cont, hUcont, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨hUeq z hz, (hE8red z hz).1, (hE8red z hz).2⟩
  · intro z hz
    exact ⟨(hUrange z (by
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)).1,
      (hUrange z (by
        exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)).2.1⟩
  · intro z hz
    exact hcanonical z hz

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- The regular source tail and fixed inner-capacity-controlled neighborhoods
and obstacles are selected from the convergent Wiener series. -/
private theorem necessity_step1_header_regular_fixed_obstacles {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (R0 h : ℝ) (hR0 : 0 < R0) (hh : 0 < h) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
    let b : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j +
      (a / 2) * ((1 / 2 : ℝ) ^ j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N : ℕ, 1 ≤ N ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N ≤ i),
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i < b i ∧ b i < a ∧
          ∃ hbi : 0 < b i,
            let ρ := PParabolic.intrinsicRadius p i (b i) hbi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i (b i) hbi
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * b i * ρ ^ n) ∧
        (∀ i, N ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = h) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) := by
  obtain ⟨N, hN, _hbudget, hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.regular_source_tail_fixed_inner_capacity hn p hp2 T a ha hω R0 h 0 hR0 hh (by norm_num)
  exact ⟨N, hN, hrest⟩

/-- The singular source tail uses the regularized wider radii to choose one
fixed family of inner-capacity-controlled neighborhoods and smooth obstacles. -/
private theorem necessity_step1_header_singular_fixed_obstacles {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < (a / 2) ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k + N0)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       (∑' k : ℕ, bseq k) ≤
         K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) / (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) *
           (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧
         PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k + 1) ∧
         bseq (k + 1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N0 ≤ i),
          let dseq : ℕ → ℝ := fun k => dSource (k + N0)
          let base : ℤ := (N0 : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq (i - N0)
          ω i < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) = ρ ∧
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N0 ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) := by
  exact PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity hn p hpc hp2 T a ha hω (a / 2) (by linarith) R0 hR0

end Wiener.Necessity
