/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReductionWeak
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import PParabolic.Capacity.DecreasingCompactCutoffs
import PParabolic.Obstacle.Reduction.SemicontinuousEnvelope
import PParabolic.Perron.Comparison.LowerPoissonTail
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
namespace Wiener.Sufficiency
open Wiener.Comparison Wiener.Capacity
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


private theorem compact_reduction_local_parabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (W : Set (PParabolic.Space n × ℝ)) (hW : IsOpen W)
    (hWdisj : closure W ⊆ PParabolic.Capacity.continuation d \ d.compactSet) :
    ∃ f : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p W f ∧
      ∀ z ∈ W, (f z : EReal) = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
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
    exact real_coe_inf_range _ (hSeqBdd z hz)
  have hShiftMajorant (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) (O : Set (PParabolic.Space n × ℝ))
      (j : ℕ) (hSupport : tsupport (ψj j) ⊆ O)
      (hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y) :
      (fun y => v.val y + (ε : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψj j) := by
    refine ⟨superparabolic_add_const_probe (c := ε) v.property.1, ?_⟩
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
  have hWΩ : W ⊆ Ω := fun z hz => (hWdisj (subset_closure hz)).1
  have hKnotW : d.compactSet ⊆ (closure W)ᶜ := by
    intro z hzK hzW
    exact (hWdisj hzW).2 hzK
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hχevent (closure W)ᶜ isClosed_closure.isOpen_compl hKnotW)
  let seq : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => P (j + N)
  have hseq (j : ℕ) : PParabolic.IsPParabolic p W (seq j) := by
    have hsub : W ⊆ Ω \ tsupport (ψj (j + N)) := by
      intro z hz
      refine ⟨hWΩ hz, ?_⟩
      intro hzS
      have hnot := hN (j + N) (Nat.le_add_left N j) (tsupport_mul_subset_right hzS)
      exact hnot (subset_closure hz)
    have hcont : ContinuousOn (P (j + N)) (Ω \ tsupport (ψj (j + N))) :=
      (hPcont (j + N)).mono (Set.sdiff_subset.trans hΩclosure)
    exact PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p _ W hsub _ ⟨hcont, hPoff (j + N)⟩
  obtain ⟨v, f, φ, hv, hφ, hf, hsub⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hp).2.2.1 W hW seq
      (fun j => (hseq j).2) (fun E hE hEW => ⟨d.height, d.height_pos.le, fun j =>
        (ae_restrict_mem hE.measurableSet).mono (fun z hz => by
          rw [abs_of_nonneg (hPbound (j + N) z (hWΩ (hEW hz))).1]
          exact (hPbound (j + N) z (hWΩ (hEW hz))).2.1)⟩)
  have hvEq (j : ℕ) : EqOn (v j) (seq j) W :=
    Measure.eqOn_open_of_ae_eq (hv j).1 hW (hv j).2.1 (hseq j).1
  have hfEq (z : PParabolic.Space n × ℝ) (hz : z ∈ W) : f z = u0 z := by
    have hvlim : Tendsto (fun j => v (φ j) z) atTop (𝓝 (f z)) :=
      (hsub {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
    have hseqLim : Tendsto (fun j => v (φ j) z) atTop (𝓝 (u0 z)) := by
      have ht := (hPointLimit z (hWΩ hz)).comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
      apply ht.congr'
      filter_upwards [] with j
      exact (hvEq (φ j) hz).symm
    exact tendsto_nhds_unique hvlim hseqLim
  refine ⟨f, hf, ?_⟩
  intro z hz
  have hcontu : ContinuousAt u0 z := by
    have hcontf : ContinuousAt f z := (hf.1 z hz).continuousAt (hW.mem_nhds hz)
    apply hcontf.congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds hz] with y hy
    exact (hfEq y hy).symm
  calc
    (f z : EReal) = (u0 z : EReal) := by rw [hfEq z hz]
    _ = PParabolic.essLiminf Ω u0 ⟨z, hWΩ hz⟩ :=
      (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Ω hΩ u0
        ⟨z, hWΩ hz⟩ hcontu).symm
    _ = PParabolic.Analysis.Comparison.lowerRegularization Ω (fun y => (u0 y : EReal)) z := (hEnvelope ⟨z,hWΩ hz⟩).symm
    _ = PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z :=
      (hRegCongr z (hWΩ hz)).symm
    _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := rfl

/-- The literal compact-reduction potential is parabolic on every source-free open set. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.compact_reduction_parabolic_off_compact {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hUoff : U ⊆ PParabolic.Capacity.continuation d \ d.compactSet) :
    PParabolic.IsPParabolic p U
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hUΩ : U ⊆ Ω := hUoff.trans Set.sdiff_subset
  obtain ⟨_hsuper, u, huRep, huWeak, _hcanonical⟩ := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d
  have huP (z : Ω) : u z.val = P z.val := by
    have h := congrArg EReal.toReal (huRep z)
    simpa [PParabolic.Capacity.reducedContinuation, P] using h
  have huAE : u =ᵐ[volume.restrict Ω] P := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact huP ⟨z, hz⟩
  have hweakΩ : PParabolic.IsWeakSupersolution p Ω P :=
    PParabolic.IsWeakSupersolution.congr_ae_open p Ω hΩ u P huWeak huAE
  have hweak : PParabolic.IsWeakSupersolution p U P :=
    PParabolic.IsWeakSupersolution.restrict_open p Ω U hΩ hU hUΩ P hweakΩ
  have hlocal (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ V ⊆ U ∧
        ∃ f : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p V f ∧ EqOn P f V := by
    obtain ⟨V, hV, hEV, hVU, _hVc⟩ := exists_open_between_and_isCompact_closure hE hU hEU
    have hVU' : V ⊆ U := subset_closure.trans hVU
    obtain ⟨f, hf, hfe⟩ := Wiener.Sufficiency.compact_reduction_local_parabolic hn p hp d V hV (hVU.trans hUoff)
    refine ⟨V, hV, hEV, hVU', f, hf, ?_⟩
    intro z hz
    have h := congrArg EReal.toReal (hfe z hz)
    simpa [P] using h.symm
  have hcont : ContinuousOn P U := by
    intro z hz
    obtain ⟨V, hV, hzV, _hVU, f, hf, heq⟩ := hlocal {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    have hzV' : z ∈ V := hzV (mem_singleton z)
    have hfAt : ContinuousAt f z := (hf.1 z hzV').continuousAt (hV.mem_nhds hzV')
    have hPAt : ContinuousAt P z := by
      apply hfAt.congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hzV'] with y hy
      exact heq hy
    exact hPAt.continuousWithinAt
  obtain ⟨hSob, G, hG, _hineq⟩ := hweak
  refine ⟨hcont, hSob, G, hG, ?_⟩
  intro φ
  obtain ⟨V, hV, hφV, hVU, f, hf, heq⟩ := hlocal (tsupport φ.val) φ.property.2.1 φ.property.2.2
  have hAE : P =ᵐ[volume.restrict V] f := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact heq hz
  have hGf : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD b c hbc hc hcl
    have hcyl : PParabolic.spaceTimeCylinder D b c ⊆ V := subset_closure.trans hcl
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c ≤ volume.restrict V := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono hcyl le_rfl
    have hAEc := hAE.filter_mono (ae_mono hμ)
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD b c hbc hc (hcl.trans hVU))) hAEc EventuallyEq.rfl)
  obtain ⟨_hfSob, H, hH, heqH⟩ := hf.2
  let ψ : PParabolic.Analysis.smoothTestSubmodule V := ⟨φ.val, φ.property.1, φ.property.2.1, hφV⟩
  have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p V hV f hf.2.1 G H hGf hH ψ
  have hzU (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G φ.val
      (fun hm => hy (φ.property.2.2 hm))
  have hzV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G ψ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G ψ.val
      (fun hm => hy (ψ.property.2.2 hm))
  have hUV : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ y) =
      ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G ψ y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzU,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzV]
  have hvalues : (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G ψ y) =
      ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G ψ y := by
    apply integral_congr_ae
    filter_upwards [hAE] with y hy
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  exact hUV.trans (hvalues.trans (hpair.trans (heqH ψ)))

private theorem local_competitor_of_parabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (P : PParabolic.Space n × ℝ → ℝ)
    (hParabolic : PParabolic.IsPParabolic p U P) (H M f0 ε : ℝ)
    (hPbounds : ∀ z : U, 0 ≤ P z.val ∧ P z.val ≤ H) :
    PParabolic.IsSuperparabolic p U (fun z => ((min M (f0 + ε + H - P z) : ℝ) : EReal)) := by
  obtain ⟨hSob, G, hG, hEq⟩ := hParabolic.2
  have hNegWeak : PParabolic.IsWeakSupersolution p U (fun z => -P z) := by
    refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg hSob, ?_⟩
    refine ⟨fun z => -G z, PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG, ?_⟩
    intro φ hφ
    have hNegEq :
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -P z)
          (fun z => -G z) φ y) = 0 := by
      calc
        _ = ∫ y in U, -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ y := by
          congr 1
          funext y
          exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p P G φ y
        _ = -(∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ y) := by
          rw [integral_neg]
        _ = 0 := by rw [hEq φ]; simp
    rw [hNegEq]
  have hLowerNeg : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ -P y := by
    intro z hz
    refine ⟨univ, univ_mem, -H, ?_⟩
    have hAEU : ∀ᵐ y ∂volume.restrict U, y ∈ U :=
      ae_restrict_mem hU.measurableSet
    have hAE : ∀ᵐ y ∂(volume.restrict U).restrict univ, y ∈ U := by
      simpa only [Measure.restrict_univ] using hAEU
    filter_upwards [hAE] with y hy
    exact neg_le_neg (hPbounds ⟨y, hy⟩).2
  obtain ⟨v, hvValue, hv⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU
      (fun z => -P z) hNegWeak hLowerNeg
  have hVeq (z : U) : v z.val = ((-P z.val : ℝ) : EReal) := by
    rw [hvValue z]
    exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt U hU
      (fun y => -P y) z
      ((hParabolic.1.neg z.val z.property).continuousAt (hU.mem_nhds z.property))
  have hNegP : PParabolic.IsSuperparabolic p U
      (fun z => ((-P z : ℝ) : EReal)) :=
    superparabolic_congr_on hv (fun z hz => hVeq ⟨z, hz⟩)
  have hHminusP₀ := PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
    p U (fun z => -P z) hNegP H
  have hHminusP : PParabolic.IsSuperparabolic p U
      (fun z => ((H - P z : ℝ) : EReal)) := by
    apply superparabolic_congr_on hHminusP₀
    intro z hz
    exact congrArg (fun x : ℝ => (x : EReal)) (by ring)
  have hShift₀ := PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
    p U (fun z => H - P z) hHminusP (f0 + ε)
  have hShift : PParabolic.IsSuperparabolic p U
      (fun z => ((f0 + ε + H - P z : ℝ) : EReal)) := by
    apply superparabolic_congr_on hShift₀
    intro z hz
    exact congrArg (fun x : ℝ => (x : EReal)) (by ring)
  have hConstant : PParabolic.IsSuperparabolic p U
      (fun _ => (M : EReal)) :=
    PParabolic.IsSuperparabolic.const p U hU M
  have hMinimum := (PParabolic.Supersolutions.Internal.Comparison.minimum_sign_and_constants p U hU).1
    (fun _ => (M : EReal))
    (fun z => ((f0 + ε + H - P z : ℝ) : EReal)) hConstant hShift
  have hMinCast (z : PParabolic.Space n × ℝ) :
      ((min M (f0 + ε + H - P z) : ℝ) : EReal) =
        min (M : EReal) ((f0 + ε + H - P z : ℝ) : EReal) := by
    rcases le_total M (f0 + ε + H - P z) with h | h
    · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
    · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
  simpa [hMinCast] using hMinimum

/-- The first source competitor is superparabolic on the literal local carrier. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_sourcePotential_perronUseSite {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Theta : Set (PParabolic.Space n × ℝ)) (hTheta : IsOpen Theta) (d : PParabolic.CapacityDatum n)
    (hKoutside : d.compactSet ⊆ Thetaᶜ) (M f0 ε : ℝ) :
    PParabolic.IsSuperparabolic p
      ((Theta ∩ {z : PParabolic.Space n × ℝ | z.2 < 0}) ∩ PParabolic.Capacity.cylinder d)
      (fun z => ((min M (f0 + ε + d.height -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) : ℝ) : EReal)) ∧
    Disjoint ((Theta ∩ {z : PParabolic.Space n × ℝ | z.2 < 0}) ∩ PParabolic.Capacity.cylinder d) d.compactSet := by
  let U : Set (PParabolic.Space n × ℝ) := (Theta ∩ {z : PParabolic.Space n × ℝ | z.2 < 0}) ∩ PParabolic.Capacity.cylinder d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let F : PParabolic.Space n × ℝ → EReal := fun z => ((min M (f0 + ε + d.height - P z) : ℝ) : EReal)
  have htime : IsOpen {z : PParabolic.Space n × ℝ | z.2 < 0} := isOpen_Iio.preimage continuous_snd
  have hQ : IsOpen (PParabolic.Capacity.cylinder d) := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hU : IsOpen U := (hTheta.inter htime).inter hQ
  have hUΩ : U ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    have h := hz.2
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at h
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨h.1, h.2.1⟩
  have hDisjoint : Disjoint U d.compactSet := by
    rw [Set.disjoint_left]
    intro z hzU hzK
    exact (hKoutside hzK) hzU.1.1
  have hUoff : U ⊆ PParabolic.Capacity.continuation d \ d.compactSet := by
    intro z hz
    exact ⟨hUΩ hz, fun hzK => Set.disjoint_left.mp hDisjoint hz hzK⟩
  have hParabolic : PParabolic.IsPParabolic p U P :=
    PParabolic.Boundary.Internal.Sufficiency.compact_reduction_parabolic_off_compact hn p hp d U hU hUoff
  have hPbounds (z : U) : 0 ≤ P z.val ∧ P z.val ≤ d.height := by
    have hzQ : z.val ∈ PParabolic.Capacity.cylinder d := z.property.2
    have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.2 ⟨z.val, hzQ⟩
    have hpcast : (P z.val : EReal) = PParabolic.capacitaryPotential p d ⟨z.val, hzQ⟩ := by
      dsimp [P, PParabolic.capacitaryPotential]
      exact EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hb.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1))
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero, hpcast]
      exact hb.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hpcast]
      exact hb.2
  have hF : PParabolic.IsSuperparabolic p U F := by
    simpa [F] using Wiener.Sufficiency.local_competitor_of_parabolic hn p U hU P hParabolic d.height M f0 ε hPbounds
  exact ⟨hF, hDisjoint⟩

/-- If the compact set lies outside `Θ`, the truncated competitor `min M (f₀ + ε + H - R)` built from its capacitary
potential `R` is superparabolic on all of `Θ ∩ Q*`, at every time, and `Θ ∩ Q*` misses the compact set
(proof of `prop:sufficiency`). -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_sourcePotential_perronUseSite_cylinder {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Theta : Set (PParabolic.Space n × ℝ)) (hTheta : IsOpen Theta) (d : PParabolic.CapacityDatum n)
    (hKoutside : d.compactSet ⊆ Thetaᶜ) (M f0 ε : ℝ) :
    PParabolic.IsSuperparabolic p (Theta ∩ PParabolic.Capacity.cylinder d)
      (fun z => ((min M (f0 + ε + d.height -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) : ℝ) : EReal)) ∧
    Disjoint (Theta ∩ PParabolic.Capacity.cylinder d) d.compactSet := by
  let U : Set (PParabolic.Space n × ℝ) := Theta ∩ PParabolic.Capacity.cylinder d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQ : IsOpen (PParabolic.Capacity.cylinder d) := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hU : IsOpen U := hTheta.inter hQ
  have hUΩ : U ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    have h := hz.2
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at h
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨h.1, h.2.1⟩
  have hDisjoint : Disjoint U d.compactSet := by
    rw [Set.disjoint_left]
    intro z hzU hzK
    exact (hKoutside hzK) hzU.1
  have hUoff : U ⊆ PParabolic.Capacity.continuation d \ d.compactSet := by
    intro z hz
    exact ⟨hUΩ hz, fun hzK => Set.disjoint_left.mp hDisjoint hz hzK⟩
  have hParabolic : PParabolic.IsPParabolic p U P :=
    PParabolic.Boundary.Internal.Sufficiency.compact_reduction_parabolic_off_compact hn p hp d U hU hUoff
  have hPbounds (z : U) : 0 ≤ P z.val ∧ P z.val ≤ d.height := by
    have hzQ : z.val ∈ PParabolic.Capacity.cylinder d := z.property.2
    have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.2 ⟨z.val, hzQ⟩
    have hpcast : (P z.val : EReal) = PParabolic.capacitaryPotential p d ⟨z.val, hzQ⟩ := by
      dsimp [P, PParabolic.capacitaryPotential]
      exact EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hb.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1))
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero, hpcast]
      exact hb.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hpcast]
      exact hb.2
  exact ⟨Wiener.Sufficiency.local_competitor_of_parabolic hn p U hU P hParabolic
    d.height M f0 ε hPbounds, hDisjoint⟩

end Wiener.Sufficiency
end
