/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Supersolutions.RieszMeasure.CarrierApplication
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set Wiener
namespace Wiener.Capacity

/-- Exactly the primitive source data a>0, R>0, b<c, compact K compactly
contained in B_R × (b,c). No PDE conclusion is a field. -/
structure _root_.PParabolic.CapacityDatum (n : ℕ) where
  radius : ℝ
  bottom : ℝ
  top : ℝ
  height : ℝ
  compactSet : Set (PParabolic.Space n × ℝ)
  radius_pos : 0 < radius
  bottom_lt_top : bottom < top
  height_pos : 0 < height
  isCompact : IsCompact compactSet
  subset : compactSet ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall radius) bottom top

@[expose] def _root_.PParabolic.Capacity.cylinder {n : ℕ} (d : PParabolic.CapacityDatum n) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) d.bottom d.top

@[expose] def _root_.PParabolic.Capacity.continuation {n : ℕ} (d : PParabolic.CapacityDatum n) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom

@[expose] def _root_.PParabolic.Capacity.obstacle {n : ℕ} (d : PParabolic.CapacityDatum n) : PParabolic.Space n × ℝ → ℝ :=
  d.compactSet.indicator (fun _ => d.height)

@[expose] def _root_.PParabolic.Capacity.obstacleClass {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d)

@[expose] def _root_.PParabolic.Capacity.rawReduction {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    PParabolic.Capacity.continuation d → EReal :=
  fun z => PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z.val

@[expose] def _root_.PParabolic.Capacity.reducedContinuation {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    PParabolic.Capacity.continuation d → EReal :=
  fun z => PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val

/-- The source regularizes on the continuation cylinder first and then
restricts to Q. In particular the upper time endpoint is not a boundary
of the regularization domain. -/
@[expose] def _root_.PParabolic.capacitaryPotential {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    PParabolic.Capacity.cylinder d → EReal :=
  fun z => PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val

theorem _root_.PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    PParabolic.Analysis.Comparison.IsBalayageObstacle d.radius d.bottom (PParabolic.Capacity.obstacle d) ∧
    (PParabolic.Capacity.obstacleClass p d).Nonempty ∧
    (∀ z : PParabolic.Capacity.continuation d, 0 ≤ PParabolic.Capacity.rawReduction p d z ∧
      PParabolic.Capacity.rawReduction p d z ≤ (d.height : EReal)) ∧
    (∀ z : PParabolic.Capacity.continuation d, 0 ≤ PParabolic.Capacity.reducedContinuation p d z ∧
      PParabolic.Capacity.reducedContinuation p d z ≤ (d.height : EReal)) ∧
    (∀ z : PParabolic.Capacity.cylinder d, 0 ≤ PParabolic.capacitaryPotential p d z ∧ PParabolic.capacitaryPotential p d z ≤ (d.height : EReal)) := by
  classical
  have hnonneg (z : PParabolic.Space n × ℝ) : 0 ≤ PParabolic.Capacity.obstacle d z := by
    by_cases hz : z ∈ d.compactSet
    · simp [PParabolic.Capacity.obstacle, hz, d.height_pos.le]
    · simp [PParabolic.Capacity.obstacle, hz]
  have hbound (z : PParabolic.Space n × ℝ) : PParabolic.Capacity.obstacle d z ≤ d.height := by
    by_cases hz : z ∈ d.compactSet
    · simp [PParabolic.Capacity.obstacle, hz]
    · simp [PParabolic.Capacity.obstacle, hz, d.height_pos.le]
  have hsupp : Function.support (PParabolic.Capacity.obstacle d) ⊆ d.compactSet := by
    intro z hz
    by_contra hzK
    have hzero : PParabolic.Capacity.obstacle d z = 0 := by simp [PParabolic.Capacity.obstacle, hzK]
    exact hz (by simpa only [Function.mem_support] using hzero)
  have htsupp : tsupport (PParabolic.Capacity.obstacle d) ⊆ d.compactSet := by
    change closure (Function.support (PParabolic.Capacity.obstacle d)) ⊆ d.compactSet
    exact closure_minimal hsupp d.isCompact.isClosed
  have hQsub : PParabolic.Capacity.cylinder d ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hz.1, hz.2.1⟩
  have hvalid : PParabolic.Analysis.Comparison.IsBalayageObstacle d.radius d.bottom (PParabolic.Capacity.obstacle d) := by
    refine ⟨hnonneg, ?_, ?_, ?_⟩
    · refine ⟨d.height, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hbound z
    · exact HasCompactSupport.of_support_subset_isCompact d.isCompact hsupp
    · exact htsupp.trans (d.subset.trans hQsub)
  have hU : IsOpen (PParabolic.Capacity.continuation d) := by
    exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius).prod isOpen_Ioi
  obtain ⟨c, hc, hψc, hcmem⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.pointwiseMajorants_nonempty p d.radius d.bottom d.radius_pos
      (PParabolic.Capacity.obstacle d) hvalid
  have hconst : (fun _ : PParabolic.Space n × ℝ => (d.height : EReal)) ∈
      PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) := by
    exact PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p (PParabolic.Capacity.continuation d) hU
      (PParabolic.Capacity.obstacle d) d.height d.height_pos.le (fun z _ => hbound z)
  have hclass : (PParabolic.Capacity.obstacleClass p d).Nonempty := by
    change (PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d)).Nonempty
    exact ⟨(fun _ => (c : EReal)), hcmem⟩
  have hraw0 (z : PParabolic.Capacity.continuation d) : 0 ≤ PParabolic.Capacity.rawReduction p d z := by
    change 0 ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z.val
    apply le_iInf
    intro v
    exact (v.property.2 z.val z.property).1
  have hrawTop (z : PParabolic.Capacity.continuation d) :
      PParabolic.Capacity.rawReduction p d z ≤ (d.height : EReal) := by
    change PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z.val ≤ _
    exact iInf_le_of_le ⟨fun _ => (d.height : EReal), hconst⟩ le_rfl
  have hred0 (z : PParabolic.Capacity.continuation d) : 0 ≤ PParabolic.Capacity.reducedContinuation p d z := by
    change 0 ≤ PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Capacity.continuation d)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d)) z.val
    obtain ⟨r, hr, hball⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z.val (hU.mem_nhds z.property)
    refine le_iSup_of_le ⟨r, hr, hball⟩ ?_
    apply le_iInf
    intro y
    exact hraw0 ⟨y.val, hball y.property⟩
  have hredTop (z : PParabolic.Capacity.continuation d) :
      PParabolic.Capacity.reducedContinuation p d z ≤ (d.height : EReal) := by
    change PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Capacity.continuation d)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d)) z.val ≤ _
    apply iSup_le
    intro r
    exact le_trans (iInf_le_of_le ⟨z.val,
      PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z.val r.property.1⟩ le_rfl)
      (hrawTop ⟨z.val, r.property.2 (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z.val r.property.1)⟩)
  refine ⟨hvalid, hclass, ?_, ?_, ?_⟩
  · exact fun z => ⟨hraw0 z, hrawTop z⟩
  · exact fun z => ⟨hred0 z, hredTop z⟩
  · intro z
    exact ⟨hred0 ⟨z.val, hQsub z.property⟩, hredTop ⟨z.val, hQsub z.property⟩⟩

end Wiener.Capacity
