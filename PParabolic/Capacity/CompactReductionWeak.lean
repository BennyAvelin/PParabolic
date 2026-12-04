/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.Properties
import PParabolic.Perron.Comparison.LowerPoissonTail
import PParabolic.Equation.Weak.OpenDomainNecessity
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Capacity.DecreasingCompactCutoffs
import PParabolic.Obstacle.Reduction.SemicontinuousEnvelope
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Capacity

open Wiener.Comparison

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hc hp hb z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hc hp ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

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

/-- For compact data `d`, the pointwise balayage on the continuation cylinder
is superparabolic and has a weak supersolution representative whose canonical
lower representative equals the reduced continuation. -/
theorem _root_.PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) :
    PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d)
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)) ∧
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.Capacity.continuation d, (u z.val : EReal) = PParabolic.Capacity.reducedContinuation p d z) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) u ∧
      (∀ z : PParabolic.Capacity.continuation d,
        PParabolic.essLiminf (PParabolic.Capacity.continuation d) u z =
          PParabolic.Capacity.reducedContinuation p d z) := by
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
        PParabolic.IsSuperparabolic p Ω (fun z => (V z : EReal)) ∧
        PParabolic.IsWeakSupersolution p Ω V ∧
        (∀ z ∈ Ω, 0 ≤ V z ∧ V z ≤ d.height ∧ ψj j z ≤ V z) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψj j), ∀ z ∈ Ω,
          (V z : EReal) ≤ v z) ∧
        (∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψj j) z = (V z : EReal)) := by
    obtain ⟨V, hcont, hweak, hbounds, _hbottom, _hfrontier, _htrace,
        _hcontact, _hoffsource, hsuper, hleast, hred, _hstrip, _hdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source (n := n) hn p hp d.radius d.bottom d.height d.radius_pos d.height_pos.le
        (ψj j) (hψcont j) (hψcompact j) (hψsupp j) (hψbounds j)
    exact ⟨V, hcont, hsuper, hweak, hbounds, hleast, fun z hz => (hred z hz).1⟩
  choose P hPcont hPsuper hPweak hPbound hPleast hPreduce using hResult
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
  obtain ⟨H, hRawLimit, _hLimitData⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ d.height P G u0
      hPraw hPboundAE hu0LimitAE
  have hu0weak : PParabolic.IsWeakSupersolution p Ω u0 :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ u0).mpr ⟨H, hRawLimit⟩
  have hlower : ∀ z ∈ Ω, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Ω).restrict V, m ≤ u0 y := by
    intro z hz
    refine ⟨Ω, hΩ.mem_nhds hz, 0, ?_⟩
    have hrestrict : (volume.restrict Ω).restrict Ω = volume.restrict Ω :=
      Measure.restrict_restrict_of_subset subset_rfl
    rw [hrestrict]
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact (hu0bounds y hy).1
  obtain ⟨V, hVcanonical, hVsuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p Ω hΩ u0 hu0weak hlower
  have hΩclosure : Ω ⊆ closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2 at hz
    exact ⟨subset_closure hz.1, le_of_lt hz.2⟩
  have hPotContinuous (j : ℕ) : ContinuousOn (P j) Ω :=
    (hPcont j).mono hΩclosure
  have hu0USC : UpperSemicontinuousOn (fun z => (u0 z : EReal)) Ω := by
    intro z hz a ha
    obtain ⟨c, huc, hca⟩ := EReal.exists_between_coe_real ha
    have hex : ∃ j, P j z < c := by
      by_contra hnone
      have hcInf : c ≤ u0 z := by
        apply le_csInf (Set.range_nonempty fun j => P j z)
        rintro y ⟨j, rfl⟩
        exact le_of_not_gt (fun hj => hnone ⟨j, hj⟩)
      exact (not_le_of_gt (EReal.coe_lt_coe_iff.mp huc)) hcInf
    obtain ⟨j, hj⟩ := hex
    have hOpenCut : IsOpen (Ω ∩ {y | P j y < c}) := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hAt : ContinuousAt (P j) y :=
        (hPotContinuous j y hy.1).continuousAt (hΩ.mem_nhds hy.1)
      have hnear := hAt.eventually (Iio_mem_nhds hy.2)
      filter_upwards [hΩ.mem_nhds hy.1, hnear] with w hwΩ hwc
      exact ⟨hwΩ, hwc⟩
    have hzCut : z ∈ Ω ∩ {y | P j y < c} := ⟨hz, hj⟩
    have hnearCut : ∀ᶠ y in 𝓝[Ω] z, y ∈ Ω ∩ {y | P j y < c} :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (hOpenCut.mem_nhds hzCut)
    filter_upwards [hnearCut] with y hy
    have huInf : u0 y ≤ P j y := csInf_le (hSeqBdd y hy.1) ⟨j, rfl⟩
    exact (EReal.coe_lt_coe_iff.mpr (huInf.trans_lt hy.2)).trans hca
  have hEnvelope :=
    PParabolic.Obstacle.Internal.Comparison.ordinary_envelope_eq_canonical_of_upperSemicontinuous Ω hΩ u0 hu0USC
  have hRegCongr (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z =
        PParabolic.Analysis.Comparison.lowerRegularization Ω (fun y => (u0 y : EReal)) z := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    congr 1
    funext r
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    congr 1
    funext y
    exact (hRawEq y.1 (r.property.2 y.property)).symm
  have hVbal (z : Ω) : V z.val =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val := by
    calc
      V z.val = PParabolic.essLiminf Ω u0 z := hVcanonical z
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω (fun y => (u0 y : EReal)) z.val :=
        (hEnvelope z).symm
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z.val :=
        (hRegCongr z z.property).symm
      _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val := rfl
  have hBalSuper : PParabolic.IsSuperparabolic p Ω
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)) :=
    Wiener.Capacity.superparabolic_congr_on hVsuper (fun z hz => hVbal ⟨z, hz⟩)
  obtain ⟨_hObstacle, _hClass, _hRawBound, hReductionBound, _hRedpotBound⟩ :=
    PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d
  let uout : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have huoutRange (z : Ω) : 0 ≤ uout z.val ∧ uout z.val ≤ d.height := by
    have hred := hReductionBound z
    change 0 ≤ PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val ∧
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val ≤ (d.height : EReal) at hred
    have hfinite : ((uout z.val : ℝ) : EReal) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val :=
      EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hred.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hred.1))
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero, hfinite]
      exact hred.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hfinite]
      exact hred.2
  have huoutCast (z : Ω) : (uout z.val : EReal) =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val := by
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top d.height)
        (show PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val ≤
          (d.height : EReal) from (hReductionBound z).2))
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hReductionBound z).1))
  have huoutSuper : PParabolic.IsSuperparabolic p Ω (fun z => (uout z : EReal)) :=
    Wiener.Capacity.superparabolic_congr_on hBalSuper
      (fun z hz => (huoutCast ⟨z, hz⟩).symm)
  have huoutBound : ∃ M : ℝ, ∀ z ∈ Ω, |uout z| ≤ M := by
    refine ⟨d.height, ?_⟩
    intro z hz
    have hrange := huoutRange ⟨z, hz⟩
    rw [abs_of_nonneg hrange.1]
    exact hrange.2
  have hBridge :=
    (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp Ω hΩ).1
      uout huoutSuper huoutBound
  refine ⟨hBalSuper, uout, ?_, hBridge.1, ?_⟩
  · intro z
    change (uout z.val : EReal) =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val
    exact huoutCast z
  · intro z
    calc
      PParabolic.essLiminf Ω uout z = (uout z.val : EReal) := hBridge.2 z
      _ = PParabolic.Capacity.reducedContinuation p d z := huoutCast z

end Wiener.Capacity
