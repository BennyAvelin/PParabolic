/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacity
import PParabolic.Capacity.WholeSpace.WholeSpaceFamilyExistence
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonBallParent
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity
open scoped ENNReal Topology

private theorem height_comparison_rhs_simplifies (p a h C M : ℝ)
    (hp : 2 < p) (ha : 0 < a) (hh : 0 < h) (hle : h ≤ a)
    (hC : 0 ≤ C) (hM : 0 ≤ M) :
    C * ((h/a) ^ (p-1) + (h/a) ^ (1/(p-1))) * M ≤
      (2*C) * (h/a) ^ (1/(p-1)) * M := by
  have hq : 0 < h/a := div_pos hh ha
  have hq1 : h/a ≤ 1 := (div_le_one ha).2 hle
  have he : 1/(p-1) ≤ p-1 := by
    apply (div_le_iff₀ (by linarith : 0 < p-1)).2
    nlinarith
  have hpows : (h/a) ^ (p-1) ≤ (h/a) ^ (1/(p-1)) :=
    Real.rpow_le_rpow_of_exponent_ge hq hq1 he
  have hs : (h/a) ^ (p-1) + (h/a) ^ (1/(p-1)) ≤
      2 * (h/a) ^ (1/(p-1)) := by linarith
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) hM
  calc
    C * ((h/a) ^ (p-1) + (h/a) ^ (1/(p-1))) * M ≤
        C * (2 * (h/a) ^ (1/(p-1))) * M := hm
    _ = (2*C) * (h/a) ^ (1/(p-1)) * M := by ring

/-- A single ball stabilizes the two compact potentials and their Riesz
measures and transfers the finite-ball height comparison to whole space. -/
private theorem whole_space_height_comparison_bridge {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
 :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (a h : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
      ∃ (T : ℝ) (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ K a hK ha)
        (G : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ K h hK hh)
        (d : PParabolic.CapacityDatum n),
      ∃ _hstart : F.sourceStart = G.sourceStart,
      ∃ _hdK : d.compactSet = K, ∃ _hda : d.height = a,
      ∃ _hdb : d.bottom = F.sourceStart,
      let dh : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
      (∀ z ∈ K, z.2 < T) ∧ T < d.top ∧
      (∀ z, z.2 ≤ T → F.sourceStart < z.2 → z.1 ∈ PParabolic.euclideanBall d.radius →
        F.potential T z = (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ∧
        G.potential T z = (PParabolic.balayage p dh.radius dh.bottom (PParabolic.Capacity.obstacle dh) z).toReal) ∧
      Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) d) = F.rieszMeasure ∧
      Measure.map (Subtype.val : PParabolic.Capacity.cylinder dh → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dh) = G.rieszMeasure ∧
      PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d ∧
      PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K h hK hh = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dh ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K h hK hh).toReal ≤
        C * ((h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K h hK hh).toReal ≤
        C * (h/a) ^ (1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ∧
      C * ((h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ≤
        (2*C) * (h/a) ^ (1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal := by
  classical
  obtain ⟨C,hC,hball⟩ := PParabolic.Capacity.Internal.Necessity.height_comparison_ball_common_constant_source hn p hp2
  refine ⟨C,hC,?_⟩
  intro K hK a h ha hh hha
  have hspace := (hK.image continuous_fst).image (PParabolic.HilbertVec.ofVecL n).continuous
  obtain ⟨B,hB⟩ := hspace.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
  obtain ⟨D,hD⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  let R := |B|+1
  let t₁ := -(|D|+1)
  let t₂ := |D|+1
  let b := t₁-1
  let T := t₂+1
  have hR : 0 < R := by dsimp [R]; linarith [abs_nonneg B]
  have hbt : b < t₁ := by dsimp [b]; linarith
  have htt : t₁ ≤ t₂ := by dsimp [t₁,t₂]; linarith [abs_nonneg D]
  have hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    intro z hz
    have hv := hB ⟨z.1,⟨z,hz,rfl⟩,rfl⟩
    have hx : PParabolic.spatialLength z.1 ≤ B := by
      simpa only [Metric.mem_closedBall,dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using hv
    have ht : |z.2| ≤ D := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hD ⟨z,hz,rfl⟩
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R
      dsimp [R]; linarith [le_abs_self B]
    · dsimp [t₁]; linarith [neg_abs_le z.2,le_abs_self D]
    · dsimp [t₂]; linarith [le_abs_self z.2,le_abs_self D]
  have hKT : ∀ z ∈ K, z.2 < T := by
    intro z hz
    have := (hKbox hz).2.2
    dsimp [T]; linarith
  obtain ⟨F,hFb⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source hn ⟨p,hp2⟩ R a b t₁ t₂ hR ha hbt htt K hK hKbox
  obtain ⟨G,hGb⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source hn ⟨p,hp2⟩ R h b t₁ t₂ hR hh hbt htt K hK hKbox
  obtain ⟨RF,hRF⟩ := F.finite_horizon_stabilization T hKT
  obtain ⟨RG,hRG⟩ := G.finite_horizon_stabilization T hKT
  let L := max (max RF RG) R + 1
  have hL : 0 < L := by dsimp [L]; linarith [le_max_right (max RF RG) R]
  have hFL : RF ≤ L := by dsimp [L]; linarith [le_max_left RF RG,le_max_left (max RF RG) R]
  have hGL : RG ≤ L := by dsimp [L]; linarith [le_max_right RF RG,le_max_left (max RF RG) R]
  have hRL : R < L := by dsimp [L]; linarith [le_max_right (max RF RG) R]
  have hbT : b < T := by dsimp [b,T]; linarith
  let d : PParabolic.CapacityDatum n := ⟨L,b,T+1,a,K,hL,by linarith,ha,hK,
    fun z hz => ⟨(hKbox hz).1.trans hRL,hbt.trans_le (hKbox hz).2.1,(hKT z hz).trans (by linarith)⟩⟩
  let dh : PParabolic.CapacityDatum n := {d with height := h, height_pos := hh}
  have hF := hRF d rfl rfl hFb.symm hFL (by dsimp [d]; linarith)
  have hG := hRG dh rfl rfl hGb.symm hGL (by dsimp [dh,d]; linarith)
  have hcapF : PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d := by
    rw [(PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp2⟩ K a hK ha).2.1 F, ← hF.2]
    rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
    rfl
  have hcapG : PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K h hK hh = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dh := by
    rw [(PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp2⟩ K h hK hh).2.1 G, ← hG.2]
    rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
    rfl
  have hbound := hball d h hh (by simpa [d] using hha)
  refine ⟨T,F,G,d,hFb.trans hGb.symm,rfl,rfl,hFb.symm,hKT,by dsimp [d]; linarith,?_,hF.2,hG.2,hcapF,hcapG,?_,?_,?_⟩
  · intro z hz hbz hx
    exact ⟨(hF.1 z hz).2 hbz hx,(hG.1 z hz).2 (by simpa [hFb,hGb] using hbz) hx⟩
  · simpa only [hcapF,hcapG] using hbound.1
  · simpa only [hcapF,hcapG] using hbound.2
  · exact height_comparison_rhs_simplifies p.val a h C
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal hp2 ha hh hha hC.le ENNReal.toReal_nonneg

/-- Whole-space height comparison for every compact source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_height_comparison_parent_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
 :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (a h : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K h hK hh).toReal ≤
        C * ((h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K h hK hh).toReal ≤
        C * (h/a) ^ (1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ∧
      C * ((h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ≤
        (2*C) * (h/a) ^ (1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal := by
  obtain ⟨C,hC,hwhole⟩ := Wiener.Necessity.whole_space_height_comparison_bridge hn p hp2
  refine ⟨C,hC,?_⟩
  intro K hK a h ha hh hha
  obtain ⟨_T,_F,_G,_d,_hstart,_hdK,_hda,_hdb,_hKT,_htop,_hpot,_hmapF,_hmapG,_hcapF,_hcapG,hmain,hsimple,hchain⟩ :=
    hwhole K hK a h ha hh hha
  exact ⟨hmain,hsimple,hchain⟩

end Wiener.Necessity
