/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Majorants
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant {n : ℕ} (a d : PParabolic.Space n) (s t : ℝ)
    (_had : ∀ i, a i < d i) (_hst : s < t)
    (_hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s t).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (_hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (k : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
  sInf ((fun y : PParabolic.Analysis.Comparison.comparisonBoundary a d s t => u y + (k : ℝ) * Real.sqrt (PParabolic.spatialLength (z.1 - y.val.1) ^ 2 + (z.2 - y.val.2) ^ 2)) '' univ)

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB {n : ℕ} (a d : PParabolic.Space n) (s t : ℝ)
    (had : ∀ i, a i < d i) (hst : s < t)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s t).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (k : ℕ) (z : PParabolic.Space n × ℝ) :
    IsGLB ((fun y : PParabolic.Analysis.Comparison.comparisonBoundary a d s t =>
      u y + (k : ℝ) * Real.sqrt (PParabolic.spatialLength (z.1 - y.val.1)^2 +
        (z.2 - y.val.2)^2)) '' univ)
      (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hlower k z) := by
  have hne' : ((fun y : PParabolic.Analysis.Comparison.comparisonBoundary a d s t =>
      u y + (k : ℝ) * Real.sqrt (PParabolic.spatialLength (z.1-y.val.1)^2 +
        (z.2-y.val.2)^2)) '' univ).Nonempty := by
    rcases hne with ⟨y, hy⟩
    exact ⟨_, mem_image_of_mem _ (mem_univ (⟨y, hy⟩ : PParabolic.Analysis.Comparison.comparisonBoundary a d s t))⟩
  have hbd : BddBelow ((fun y : PParabolic.Analysis.Comparison.comparisonBoundary a d s t =>
      u y + (k : ℝ) * Real.sqrt (PParabolic.spatialLength (z.1-y.val.1)^2 +
        (z.2-y.val.2)^2)) '' univ) := by
    refine ⟨sInf (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t), ?_⟩
    rintro _ ⟨y, _, rfl⟩
    calc
      sInf (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t) ≤ u y :=
        csInf_le hlower (mem_image_of_mem u y.property)
      _ ≤ _ := le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))
  exact isGLB_csInf hne' hbd

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le {n : ℕ} (a d : PParabolic.Space n) (s t : ℝ)
    (had : ∀ i, a i < d i) (hst : s < t)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s t).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s t) :
    PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hlower k z ≤ u z := by
  have hh := (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne u hlower k z).1
    (mem_image_of_mem (fun y : PParabolic.Analysis.Comparison.comparisonBoundary a d s t =>
      u y + (k : ℝ) * Real.sqrt (PParabolic.spatialLength (z.1-y.val.1)^2 +
        (z.2-y.val.2)^2)) (mem_univ (⟨z, hz⟩ : PParabolic.Analysis.Comparison.comparisonBoundary a d s t)))
  simpa only [sub_self, PParabolic.spatialLength, Pi.zero_apply, Finset.sum_const_zero, Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, Real.sqrt_zero, mul_zero] using hh

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_monotone {n : ℕ} (a d : PParabolic.Space n) (s t : ℝ)
    (had : ∀ i, a i < d i) (hst : s < t)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s t).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (z : PParabolic.Space n × ℝ) :
    Monotone (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hlower k z) := by
  intro j k hjk
  apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne u hlower k z).2
  rintro _ ⟨y, _, rfl⟩
  exact ((PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne u hlower j z).1
    (mem_image_of_mem _ (mem_univ y))).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk)
      (Real.sqrt_nonneg _)) _)
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_extended_comparisonBox {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (s b : ℝ) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U) :
    ∃ c : ℝ, b < c ∧ IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U := by
  have hK := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d
  have hnear : ∀ᶠ t in 𝓝 b, ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a d), (x,t) ∈ U := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hm : (x,b) ∈ U := hQ (by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsb]
      exact ⟨hx, hsb.le, le_rfl⟩)
    exact (hU.preimage continuous_swap).mem_nhds hm
  obtain ⟨c, hbc, hc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds hnear)
  refine ⟨c, hbc, ?_, ?_⟩
  · rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d (hsb.trans hbc)]
    exact hK.prod isCompact_Icc
  · rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d (hsb.trans hbc)]
    rintro ⟨x,t⟩ ⟨hx, ht⟩
    by_cases htb : t ≤ b
    · apply hQ
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsb]
      exact ⟨hx, ht.1, htb⟩
    · exact hc ⟨(lt_of_not_ge htb).le, ht.2⟩ x hx
private theorem exists_extended_box_boundary_data {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (s b : ℝ) (had : ∀ i, a i < d i) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hb : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M) :
    ∃ c : ℝ, b < c ∧ IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U ∧
      IsCompact (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) ∧
      (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty ∧
      LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) ∧
      (∃ M : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, |u z| ≤ M) ∧
      s < c ∧ BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
  obtain ⟨c, hbc, hCc, hCU⟩ := PParabolic.Supersolutions.Internal.Comparison.exists_extended_comparisonBox U hU a d s b hsb hQ
  have hsc : s < c := hsb.trans hbc
  have hBU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U := by
    intro z hz
    apply hCU
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
    rcases hz with hz | hz
    · exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2, mem_Icc] using
        (show s ≤ s ∧ s ≤ c from ⟨le_rfl, hsc.le⟩)⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hBC : IsCompact (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    apply IsCompact.union
    · exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).prod isCompact_singleton
    · exact ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).of_isClosed_subset
        isClosed_frontier frontier_subset_closure).prod isCompact_Icc
  have hmid : (fun i => (a i+d i)/2) ∈ PParabolic.Analysis.Comparison.spatialBox a d := by
    intro i
    constructor <;> linarith only [had i]
  have hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty :=
    ⟨((fun i => (a i+d i)/2), s), Or.inl ⟨subset_closure hmid, rfl⟩⟩
  have hls : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    intro z hz q hq
    have he := hu.1 z (hBU hz) (q : EReal) (EReal.coe_lt_coe_iff.mpr hq)
    exact (he.filter_mono (nhdsWithin_mono z hBU)).mono
      (fun _ hh => EReal.coe_lt_coe_iff.mp hh)
  obtain ⟨M, hM⟩ := hb
  have hbb : ∃ M : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, |u z| ≤ M :=
    ⟨M, fun z hz => hM z (hBU hz)⟩
  have hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (hM z (hBU hz))).1
  exact ⟨c, hbc, hCc, hCU, hBC, hne, hls, hbb, hsc, hlower⟩
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_mono_data {n : ℕ} (a d : PParabolic.Space n) (s t : ℝ)
    (had : ∀ i, a i < d i) (hst : s < t)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s t).Nonempty)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (hv : BddBelow (v '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (huv : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s t, u y ≤ v y)
    (k : ℕ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hu k z ≤
      PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne v hv k z := by
  apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne v hv k z).2
  rintro _ ⟨y, _, rfl⟩
  exact ((PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne u hu k z).1
    (mem_image_of_mem _ (mem_univ y))).trans
    (add_le_add_left (huv y y.property) _)
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.spaceTime_sqrt_eq_dist {n : ℕ} (x y : PParabolic.Space n × ℝ) :
    Real.sqrt (PParabolic.spatialLength (x.1-y.1)^2+(x.2-y.2)^2) =
      dist (WithLp.toLp 2 (PParabolic.HilbertVec.ofVec x.1,x.2))
        (WithLp.toLp 2 (PParabolic.HilbertVec.ofVec y.1,y.2)) := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, dist_eq_norm, Real.norm_eq_abs, sq_abs,
    PParabolic.Analysis.spatialLength_eq_norm]
  rfl
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_continuous {n : ℕ} (a d : PParabolic.Space n) (s t : ℝ)
    (had : ∀ i, a i < d i) (hst : s < t)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s t).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (k : ℕ) : Continuous (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hlower k) := by
  let E := WithLp 2 (PParabolic.HilbertVec n × ℝ)
  let e : PParabolic.Space n × ℝ → E := fun z => WithLp.toLp 2 (PParabolic.HilbertVec.ofVec z.1,z.2)
  let inv : E → PParabolic.Space n × ℝ := fun z => (z.fst.toVec,z.snd)
  have hei (x : E) : e (inv x) = x := by
    apply WithLp.ofLp_injective 2
    change (PParabolic.HilbertVec.ofVec x.fst.toVec, x.snd) = WithLp.ofLp x
    rw [PParabolic.HilbertVec.ofVec_toVec]
    rfl
  let f : E → ℝ := fun x => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hlower k (inv x)
  have hf : LipschitzWith (k : NNReal) f := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    change f x ≤ f y + (k : ℝ)*dist x y
    apply sub_le_iff_le_add.mp
    apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne u hlower k (inv y)).2
    rintro _ ⟨z, _, rfl⟩
    have hx := (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne u hlower k (inv x)).1
      (mem_image_of_mem _ (mem_univ z))
    rw [PParabolic.Supersolutions.Internal.Comparison.spaceTime_sqrt_eq_dist, show (WithLp.toLp 2
      (PParabolic.HilbertVec.ofVec (inv x).1, (inv x).2)) = x from hei x] at hx
    dsimp only
    rw [PParabolic.Supersolutions.Internal.Comparison.spaceTime_sqrt_eq_dist, show (WithLp.toLp 2
      (PParabolic.HilbertVec.ofVec (inv y).1, (inv y).2)) = y from hei y]
    have htri := mul_le_mul_of_nonneg_left (dist_triangle x y (e z)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    change f x ≤ u z + (k:ℝ)*dist x (e z) at hx
    linarith only [hx, htri]
  have he : Continuous e :=
    (WithLp.prod_continuous_toLp 2 (PParabolic.HilbertVec n) ℝ).comp
      (((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).prodMk continuous_snd)
  have hfe : (fun z => f (e z)) = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hlower k := by
    funext z
    rfl
  rw [← hfe]
  exact hf.continuous.comp he
private theorem dist_le_spaceTime_sqrt {n : ℕ} (x y : PParabolic.Space n × ℝ) :
    dist x y ≤ Real.sqrt (PParabolic.spatialLength (x.1-y.1)^2+(x.2-y.2)^2) := by
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (PParabolic.spatialLength (x.1-y.1)))
    (sq_nonneg (x.2-y.2)))
  have hnon := Real.sqrt_nonneg (PParabolic.spatialLength (x.1-y.1)^2+(x.2-y.2)^2)
  have hsp : 0 ≤ PParabolic.spatialLength (x.1-y.1) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hnorm : ‖x.1-y.1‖ ≤ PParabolic.spatialLength (x.1-y.1) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x.1-y.1)) i
  rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
  apply max_le
  · apply hnorm.trans
    nlinarith only [hs, hnon, hsp, sq_nonneg (x.2-y.2)]
  · have habs := abs_nonneg (x.2-y.2)
    have habssq := sq_abs (x.2-y.2)
    nlinarith only [hs, hnon, habs, habssq, sq_nonneg (PParabolic.spatialLength (x.1-y.1))]

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto {n : ℕ} (a d : PParabolic.Space n) (s t : ℝ)
    (had : ∀ i, a i < d i) (hst : s < t)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s t).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (hls : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s t))
    (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s t) :
    Tendsto (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s t had hst hne u hlower k z)
      atTop (𝓝 (u z)) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    obtain ⟨q', hqq', hq'u⟩ := exists_between hq
    obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.mp (hls z hz q' hq'u)
    obtain ⟨L, hL⟩ := (show BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s t) from hlower)
    obtain ⟨N, hN⟩ := exists_nat_ge ((q'-L)/δ)
    filter_upwards [eventually_ge_atTop N] with k hk
    apply hqq'.trans_le
    apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s t had hst hne u hlower k z).2
    rintro _ ⟨y, _, rfl⟩
    have hd := Real.sqrt_nonneg (PParabolic.spatialLength (z.1-y.val.1)^2+(z.2-y.val.2)^2)
    by_cases hclose : dist y.val z < δ
    · have hval : q' < u y := hnear ⟨hclose, y.property⟩
      exact hval.le.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hd))
    · have hfar : δ ≤ Real.sqrt (PParabolic.spatialLength (z.1-y.val.1)^2+(z.2-y.val.2)^2) :=
        (le_of_not_gt hclose).trans (by
          simpa only [dist_comm] using Wiener.Comparison.dist_le_spaceTime_sqrt z y.val)
      have hNk : (N:ℝ) ≤ k := Nat.cast_le.mpr hk
      have hscale : q'-L ≤ (N:ℝ)*δ := (div_le_iff₀ hδ).mp hN
      have hmul := mul_le_mul hNk hfar hδ.le (Nat.cast_nonneg k)
      have hlow := hL (mem_image_of_mem u y.property)
      linarith only [hscale, hmul, hlow]
  · intro q hq
    exact Eventually.of_forall (fun k =>
      (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le a d s t had hst hne u hlower k z hz).trans_lt hq)
private theorem exists_extended_box_boundary_minorants {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (s b : ℝ) (had : ∀ i, a i < d i) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hb : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M) :
    ∃ c : ℝ, b < c ∧ IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U ∧
      IsCompact (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) ∧
      (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty ∧
      LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) ∧
      (∃ M : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, |u z| ≤ M) ∧
      ∃ hsc : s < c, ∃ hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty,
      ∃ hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c),
      (∀ (k : ℕ) z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
        IsGLB ((fun y : PParabolic.Analysis.Comparison.comparisonBoundary a d s c =>
          u y + (k : ℝ) * Real.sqrt (PParabolic.spatialLength (z.1 - y.val.1) ^ 2 + (z.2 - y.val.2) ^ 2)) '' univ) (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z)) ∧
      (∀ k, ContinuousOn (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k)
        (PParabolic.Analysis.Comparison.comparisonBoundary a d s c)) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        Monotone (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z)) ∧
      (∀ (k : ℕ) z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z ≤ u z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        Tendsto (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z) atTop (𝓝 (u z))) := by
  obtain ⟨c, hbc, hCc, hCU, hBC, hne, hls, hbb, hsc, hlower⟩ :=
    exists_extended_box_boundary_data p U hU a d s b had hsb hQ u hu hb
  have hreg :
      (∀ k, ContinuousOn (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k)
        (PParabolic.Analysis.Comparison.comparisonBoundary a d s c)) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        Tendsto (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z)
          atTop (𝓝 (u z))) := by
    exact ⟨fun k => (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_continuous a d s c had hsc hne u hlower k).continuousOn,
      fun z hz => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne u hlower hls z hz⟩
  refine ⟨c, hbc, hCc, hCU, hBC, hne, hls, hbb, hsc, hne, hlower,
    ?_, hreg.1, ?_, ?_, hreg.2⟩
  · exact fun k z _ => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s c had hsc hne u hlower k z
  · exact fun z _ => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_monotone a d s c had hsc hne u hlower z
  · exact fun k z hz => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le a d s c had hsc hne u hlower k z hz

end Wiener.Comparison
