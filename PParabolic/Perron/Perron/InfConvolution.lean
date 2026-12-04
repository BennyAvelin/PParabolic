/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Comparison.BoundaryMetricMinorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Filter Wiener
open scoped Topology ENNReal

/-- A single enlargement, fixed before the data, and its literal metric minorants. -/
theorem _root_.PParabolic.Perron.Internal.Comparison.perron_extended_boundary_minorants {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (s b : ℝ) (had : ∀ i, a i < d i) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U) :
    ∃ c : ℝ, b < c ∧ IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U ∧
      IsCompact (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) →
      (∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M) →
      ∃ hsc : s < c, ∃ hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty,
      ∃ hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c),
      (∀ (k : ℕ) z, IsGLB ((fun y : PParabolic.Analysis.Comparison.comparisonBoundary a d s c =>
          u y + (k : ℝ) * Real.sqrt (PParabolic.spatialLength (z.1-y.val.1)^2 +
            (z.2-y.val.2)^2)) '' univ)
        (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z)) ∧
      (∀ (k : ℕ) x y, |PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k x -
          PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k y| ≤
          (k : ℝ) * Real.sqrt (PParabolic.spatialLength (x.1-y.1)^2 + (x.2-y.2)^2)) ∧
      (∃ M : ℝ, ∀ (k : ℕ) z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
        |PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z| ≤ M) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        Monotone (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z)) ∧
      (∀ (k : ℕ) z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z ≤ u z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        Tendsto (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z)
          atTop (𝓝 (u z))) := by
  obtain ⟨c,hbc,hCc,hCU⟩ := PParabolic.Supersolutions.Internal.Comparison.exists_extended_comparisonBox U hU a d s b hsb hQ
  have hsc : s < c := hsb.trans hbc
  have hBC : IsCompact (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    apply IsCompact.union
    · exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).prod isCompact_singleton
    · exact ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).of_isClosed_subset
        isClosed_frontier frontier_subset_closure).prod isCompact_Icc
  have hBU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U := by
    intro z hz
    apply hCU
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
    rcases hz with hz | hz
    · exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2, mem_Icc] using
        (show s ≤ s ∧ s ≤ c from ⟨le_rfl, hsc.le⟩)⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hmid : (fun i => (a i+d i)/2) ∈ PParabolic.Analysis.Comparison.spatialBox a d := by
    intro i
    constructor <;> linarith only [had i]
  have hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty :=
    ⟨((fun i => (a i+d i)/2),s), Or.inl ⟨subset_closure hmid,rfl⟩⟩
  refine ⟨c,hbc,hCc,hCU,hBC,?_⟩
  intro u hu hb
  have hls : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    intro z hz q hq
    have he := hu.1 z (hBU hz) (q : EReal) (EReal.coe_lt_coe_iff.mpr hq)
    exact (he.filter_mono (nhdsWithin_mono z hBU)).mono
      (fun _ hh => EReal.coe_lt_coe_iff.mp hh)
  obtain ⟨M,hM⟩ := hb
  have hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (abs_le.mp (hM z (hBU hz))).1
  refine ⟨hsc,hne,hlower,fun k z => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s c had hsc hne u hlower k z,?_,?_,
    fun z _ => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_monotone a d s c had hsc hne u hlower z,
    fun k z hz => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le a d s c had hsc hne u hlower k z hz,
    fun z hz => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne u hlower hls z hz⟩
  · intro k x y
    let e : PParabolic.Space n × ℝ → WithLp 2 (PParabolic.HilbertVec n × ℝ) :=
      fun z => WithLp.toLp 2 (PParabolic.HilbertVec.ofVec z.1,z.2)
    have hs (x y : PParabolic.Space n × ℝ) :
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k x ≤
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k y +
        (k:ℝ)*dist (e x) (e y) := by
      apply sub_le_iff_le_add.mp
      apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s c had hsc hne u hlower k y).2
      rintro _ ⟨z,_,rfl⟩
      have hx := (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s c had hsc hne u hlower k x).1
        (mem_image_of_mem _ (mem_univ z))
      dsimp only at hx ⊢
      rw [PParabolic.Supersolutions.Internal.Comparison.spaceTime_sqrt_eq_dist] at hx ⊢
      have ht := mul_le_mul_of_nonneg_left (dist_triangle (e x) (e y) (e z)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
      change PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k x ≤ u z + (k:ℝ)*dist (e x) (e z) at hx
      change _ ≤ u z + (k:ℝ)*dist (e y) (e z)
      linarith only [hx,ht]
    rw [PParabolic.Supersolutions.Internal.Comparison.spaceTime_sqrt_eq_dist]
    apply abs_le.mpr
    constructor
    · have h := hs y x
      rw [dist_comm (e y) (e x)] at h
      linarith only [h]
    · have h := hs x y
      linarith only [h]
  · refine ⟨M,?_⟩
    intro k z hz
    apply abs_le.mpr
    constructor
    · apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s c had hsc hne u hlower k z).2
      rintro _ ⟨y,_,rfl⟩
      exact (abs_le.mp (hM y (hBU y.property))).1.trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
    · exact (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le a d s c had hsc hne u hlower k z hz).trans
        (abs_le.mp (hM z (hBU hz))).2
end Wiener.Comparison
