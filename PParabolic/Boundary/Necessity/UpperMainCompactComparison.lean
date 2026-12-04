/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CumulativeUpperDiscussion
public import PParabolic.Boundary.Necessity.RemovalBothReferenceComplete
public import PParabolic.Boundary.Necessity.StagedRemainderWaitingStatement
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison

/-- A dominating obstacle yields a dominating pointwise reduction. -/
private theorem reduction_order_for_obstacles {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n × ℝ)) (φ ψ : PParabolic.Space n × ℝ → ℝ)
    (h : ∀ z ∈ D, φ z ≤ ψ z) (z : PParabolic.Space n × ℝ) :
    PParabolic.Supersolutions.Comparison.pointwiseReduction p D φ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p D ψ z := by
  apply le_iInf
  intro v
  have hv : v.val ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p D φ := by
    refine ⟨v.property.1, ?_⟩
    intro x hx
    exact ⟨(v.property.2 x hx).1,
      (EReal.coe_le_coe_iff.mpr (h x hx)).trans (v.property.2 x hx).2⟩
  exact iInf_le_of_le ⟨v.val,hv⟩ le_rfl

/-- The regularized compact reduction is bounded by the pointwise reduction
of every obstacle that dominates its indicator on the continuation cylinder. -/
private theorem compact_balayage_le_dominating_reduction {n : ℕ} (p : PParabolic.Exponent)
    (R b h : ℝ) (K : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, K.indicator (fun _ => h) z ≤ ψ z)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.balayage p R b (K.indicator (fun _ => h)) z ≤
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := by
  have hr := reduction_order_for_obstacles p (PParabolic.Analysis.Comparison.continuationCylinder R b)
    (K.indicator (fun _ => h)) ψ hψ z
  have hl : PParabolic.balayage p R b (K.indicator (fun _ => h)) z ≤
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (K.indicator (fun _ => h)) z := by
    change PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b) _ z ≤ _
    apply iSup_le
    intro r
    exact iInf_le_of_le ⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1⟩ le_rfl
  exact hl.trans hr
/-- Comparison with the actual compact reduction when the dominating
obstacle's pointwise reduction is represented by a real potential. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.compact_reduction_le_obstacle_potential {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.CapacityDatum n) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ0 : ∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ ψ z)
    (hψK : ∀ z ∈ d.compactSet, d.height ≤ ψ z)
    (z : PParabolic.Capacity.continuation d) (u : ℝ)
    (hu : PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) ψ z.val = (u : EReal)) :
    (PParabolic.Capacity.reducedContinuation p d z).toReal ≤ u := by
  classical
  have hdom : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom,
      d.compactSet.indicator (fun _ => d.height) y ≤ ψ y := by
    intro y hy
    by_cases hyK : y ∈ d.compactSet
    · simpa [hyK] using hψK y hyK
    · simpa [hyK] using hψ0 y hy
  have hle := Wiener.Necessity.compact_balayage_le_dominating_reduction p d.radius d.bottom
    d.height d.compactSet ψ hdom z.val
  change PParabolic.Capacity.reducedContinuation p d z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) ψ z.val at hle
  rw [hu] at hle
  have hnonneg := ((PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z).1
  have hbot : PParabolic.Capacity.reducedContinuation p d z ≠ ⊥ := by
    intro h
    rw [h] at hnonneg
    simp at hnonneg
  have htop : (u : EReal) ≠ ⊤ := by simp
  have hh := EReal.toReal_le_toReal hle hbot htop
  simpa using hh
/-- The same comparison after moving the compact potential's start earlier. -/
private theorem compact_reduction_le_obstacle_potential_cross_start {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (b₀ : ℝ) (hbb : b₀ ≤ d.bottom)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ0 : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder d.radius b₀, 0 ≤ ψ z)
    (hψK : ∀ z ∈ d.compactSet, d.height ≤ ψ z)
    (z : PParabolic.Capacity.continuation d) (u : ℝ)
    (hu : PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder d.radius b₀) ψ z.val = (u : EReal)) :
    (PParabolic.Capacity.reducedContinuation p d z).toReal ≤ u := by
  let d₀ : PParabolic.CapacityDatum n := { d with
    bottom := b₀
    bottom_lt_top := hbb.trans_lt d.bottom_lt_top
    subset := by
      intro y hy
      have h := d.subset hy
      exact ⟨h.1,hbb.trans_lt h.2.1,h.2.2⟩ }
  have hz₀ : z.val ∈ PParabolic.Capacity.continuation d₀ := by
    exact ⟨z.property.1, hbb.trans_lt z.property.2⟩
  have hcomparison := PParabolic.Boundary.Internal.Necessity.compact_reduction_le_obstacle_potential p d₀ ψ hψ0 hψK ⟨z.val,hz₀⟩ u hu
  have heq := PParabolic.Capacity.Internal.Capacity.compact_potential_cross_start hn p hp d b₀ hbb z.val z.property
  change PParabolic.Capacity.reducedContinuation p d₀ ⟨z.val,hz₀⟩ =
    PParabolic.Capacity.reducedContinuation p d z at heq
  rw [heq] at hcomparison
  exact hcomparison
/-- Assuming the plateau conditions for `ψ` and `θ` (`hV` and `hW`), their
finite maximum reaches the common height on every covered source piece. -/
private theorem paired_obstacle_maximum_plateau {n : ℕ} (I : Finset ℕ) (hI : I.Nonempty)
    (h : ℝ) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (E V W : ℕ → Set (PParabolic.Space n × ℝ))
    (hcover : ∀ j ∈ I, E j ⊆ V j ∪ W j)
    (hψ : ∀ j ∈ I, ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h)
    (hθ : ∀ j ∈ I, ∀ z, 0 ≤ θ j z ∧ θ j z ≤ h)
    (hV : ∀ j ∈ I, EqOn (ψ j) (fun _ => h) (V j))
    (hW : ∀ j ∈ I, EqOn (θ j) (fun _ => h) (W j)) :
    let f := I.sup' hI ψ
    let g := I.sup' hI θ
    (∀ z, 0 ≤ max f g z ∧ max f g z ≤ h) ∧
      ∀ j ∈ I, ∀ z ∈ E j, max f g z = h := by
  dsimp only
  have hbound (z : PParabolic.Space n × ℝ) :
      0 ≤ max (I.sup' hI ψ) (I.sup' hI θ) z ∧
        max (I.sup' hI ψ) (I.sup' hI θ) z ≤ h := by
    have hIcopy := hI
    obtain ⟨j,hj⟩ := hIcopy
    have hl : ψ j z ≤ (I.sup' hI ψ) z := (Finset.le_sup' ψ hj) z
    have hf : (I.sup' hI ψ) z ≤ h := by
      rw [Finset.sup'_apply]
      exact Finset.sup'_le hI _ (fun i hi => (hψ i hi z).2)
    have hg : (I.sup' hI θ) z ≤ h := by
      rw [Finset.sup'_apply]
      exact Finset.sup'_le hI _ (fun i hi => (hθ i hi z).2)
    change 0 ≤ max ((I.sup' hI ψ) z) ((I.sup' hI θ) z) ∧ _
    exact ⟨le_trans (le_trans (hψ j hj z).1 hl) (le_max_left _ _), max_le hf hg⟩
  refine ⟨hbound, ?_⟩
  intro j hj z hz
  apply le_antisymm (hbound z).2
  rcases hcover j hj hz with hzV | hzW
  · have hl : ψ j z ≤ (I.sup' hI ψ) z := (Finset.le_sup' ψ hj) z
    change h ≤ max ((I.sup' hI ψ) z) ((I.sup' hI θ) z)
    rw [hV j hj hzV] at hl
    exact hl.trans (le_max_left _ _)
  · have hl : θ j z ≤ (I.sup' hI θ) z := (Finset.le_sup' θ hj) z
    change h ≤ max ((I.sup' hI ψ) z) ((I.sup' hI θ) z)
    rw [hW j hj hzW] at hl
    exact hl.trans (le_max_right _ _)
/-- A stabilized whole-space compact potential is bounded by a dominating
continuous-obstacle reduction on a common ball, with an earlier start allowed. -/
private theorem whole_space_compact_le_obstacle_reduction {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (K : Set (PParabolic.Space n × ℝ)) (h : ℝ) (hK : IsCompact K) (hh : 0 < h)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh)
    (T : ℝ) (hKT : ∀ z ∈ K, z.2 < T)
    : ∃ R₀ : ℝ, ∀ (d : PParabolic.CapacityDatum n) (_hdK : d.compactSet = K)
    (_hdh : d.height = h) (_hdb : d.bottom = F.sourceStart)
    (_hlarge : R₀ ≤ d.radius)
    (_hT : T < d.top) (b₀ : ℝ) (_hbb : b₀ ≤ d.bottom)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (_hψ0 : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder d.radius b₀, 0 ≤ ψ z)
    (_hψK : ∀ z ∈ K, h ≤ ψ z)
    (z : PParabolic.Space n × ℝ) (_hzT : z.2 ≤ T)
    (_hzx : z.1 ∈ PParabolic.euclideanBall d.radius) (_hzb : d.bottom < z.2)
    (u : ℝ) (_hu : PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder d.radius b₀) ψ z = (u : EReal)),
    F.potential T z ≤ u := by
  obtain ⟨R₀,hR₀⟩ := F.finite_horizon_stabilization T hKT
  refine ⟨R₀, ?_⟩
  intro d hdK hdh hdb hlarge hT b₀ hbb ψ hψ0 hψK z hzT hzx hzb u hu
  have hz : z ∈ PParabolic.Capacity.continuation d := ⟨hzx,hzb⟩
  have hc := compact_reduction_le_obstacle_potential_cross_start hn p.val
    (Or.inr p.property) d b₀ hbb ψ hψ0 (by simpa [hdK, hdh] using hψK) ⟨z,hz⟩ u hu
  have hF := hR₀ d hdK hdh hdb hlarge hT
  have hpin := (hF.1 z hzT).2 (by simpa [hdb] using hzb) hzx
  change F.potential T z = (PParabolic.Capacity.reducedContinuation p.val d ⟨z,hz⟩).toReal at hpin
  exact hpin ▸ hc
/-- The stabilized compact potential is bounded by a dominating obstacle
reduction regardless of the relative order of their source start times. -/
private theorem whole_space_compact_le_obstacle_any_start {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (K : Set (PParabolic.Space n × ℝ)) (h : ℝ) (hK : IsCompact K) (hh : 0 < h)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh)
    (T : ℝ) (hKT : ∀ z ∈ K, z.2 < T) :
    ∃ R₀ : ℝ, ∀ (d : PParabolic.CapacityDatum n),
    d.compactSet = K → d.height = h → d.bottom = F.sourceStart →
    R₀ ≤ d.radius → T < d.top →
    ∀ (b : ℝ), (∀ z ∈ K, b < z.2) →
    ∀ (ψ : PParabolic.Space n × ℝ → ℝ),
    (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder d.radius b, 0 ≤ ψ z) →
    (∀ z ∈ K, h ≤ ψ z) →
    ∀ (z : PParabolic.Space n × ℝ), z.2 ≤ T → z.1 ∈ PParabolic.euclideanBall d.radius →
      d.bottom < z.2 → b < z.2 →
    ∀ u : ℝ, PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder d.radius b) ψ z = (u : EReal) →
      F.potential T z ≤ u := by
  obtain ⟨R₀,hR₀⟩ := F.finite_horizon_stabilization T hKT
  refine ⟨R₀, ?_⟩
  intro d hdK hdh hdb hlarge hT b hbK ψ hψ0 hψK z hzT hzx hzd hzb u hu
  have hpin := ((hR₀ d hdK hdh hdb hlarge hT).1 z hzT).2
    (by simpa [hdb] using hzd) hzx
  by_cases hbd : b ≤ d.bottom
  · have hcomp := compact_reduction_le_obstacle_potential_cross_start hn p.val
      (Or.inr p.property) d b hbd ψ hψ0 (by simpa [hdK, hdh] using hψK)
      ⟨z, ⟨hzx,hzd⟩⟩ u hu
    change F.potential T z = (PParabolic.Capacity.reducedContinuation p.val d ⟨z,⟨hzx,hzd⟩⟩).toReal at hpin
    exact hpin ▸ hcomp
  · have hdb' : d.bottom ≤ b := le_of_not_ge hbd
    let e : PParabolic.CapacityDatum n := { d with
      bottom := b
      bottom_lt_top := by linarith
      subset := by
        intro y hy
        have hy' := d.subset hy
        exact ⟨hy'.1, hbK y (hdK ▸ hy), hy'.2.2⟩ }
    have hez : z ∈ PParabolic.Capacity.continuation e := ⟨hzx,hzb⟩
    have hcomp := PParabolic.Boundary.Internal.Necessity.compact_reduction_le_obstacle_potential p.val e ψ hψ0
      (by simpa [e, hdK, hdh] using hψK) ⟨z,hez⟩ u hu
    have hcross := PParabolic.Capacity.Internal.Capacity.compact_potential_cross_start hn p.val
      (Or.inr p.property) e d.bottom hdb' z hez
    change PParabolic.Capacity.reducedContinuation p.val d ⟨z,⟨hzx,hzd⟩⟩ =
      PParabolic.Capacity.reducedContinuation p.val e ⟨z,hez⟩ at hcross
    rw [← hcross] at hcomp
    change F.potential T z = (PParabolic.Capacity.reducedContinuation p.val d ⟨z,⟨hzx,hzd⟩⟩).toReal at hpin
    exact hpin ▸ hcomp
open Wiener.LocalEnergy.Degenerate

/-- Assuming `U` agrees with the finite-cylinder reductions (`hpin`), a compact
whole-space potential is bounded at the origin by the reduction of a bounded
obstacle that dominates it. -/
private theorem whole_space_compact_le_pinned_obstacle_origin {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (K : Set (PParabolic.Space n × ℝ)) (h : ℝ) (hK : IsCompact K) (hh : 0 < h)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh)
    (hKend : ∀ z ∈ K, z.2 < 0) (hstart : F.sourceStart < 0)
    (R b t₂ : ℝ) (hR : 0 < R) (hb : b < 0)
    (hbK : ∀ z ∈ K, b < z.2)
    (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h) (hψK : ∀ z ∈ K, h ≤ ψ z)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
      ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1)) :
    F.potential 0 (0,0) ≤ U (0,0) := by
  classical
  obtain ⟨R₀,hcompare⟩ := whole_space_compact_le_obstacle_any_start hn p K h hK hh F 0 hKend
  have hspaceCompact := (hK.image continuous_fst).image (PParabolic.HilbertVec.ofVecL n).continuous
  obtain ⟨B,hB⟩ := hspaceCompact.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
  let k : ℝ := ((p.val.val-1)/(p.val.val-2))^(p.val.val-1)*h^(p.val.val-2)
  have hk : 0 < k := by
    dsimp [k]
    apply mul_pos
    · apply Real.rpow_pos_of_pos
      exact div_pos (by linarith [p.property]) (by linarith [p.property])
    · exact Real.rpow_pos_of_pos hh _
  let H : ℝ := (|R₀| + |B| + |3*R+4| + |b| + 1)/k + 1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcalc : k*H = |R₀| + |B| + |3*R+4| + |b| + 1 + k := by
    dsimp [H]
    field_simp
  let L : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
  have hLform : L = 3*R+4+k*(max H t₂+1-b) := by
    dsimp [L, PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius, k]
    ring
  have hLK : max R₀ B < L := by
    rw [hLform]
    have hm := le_max_left H t₂
    have hmult : k*H ≤ k*(max H t₂ + 1 - b) :=
      mul_le_mul_of_nonneg_left (by linarith) hk.le
    have h₁ := le_abs_self R₀
    have h₂ := le_abs_self B
    have h₃ := neg_le_abs (3*R+4)
    have h₄ := le_abs_self b
    apply max_lt <;> linarith [hcalc, abs_nonneg R₀, abs_nonneg B, abs_nonneg b, abs_nonneg (3*R+4)]
  have hLpos : 0 < L := by
    rw [hLform]
    have hm := le_max_left H t₂
    have hm0 : 0 ≤ max H t₂ := hH.trans hm
    have hm1 : 0 < max H t₂ + 1 - b := by linarith
    nlinarith [mul_pos hk hm1]
  have hKL (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : z.1 ∈ PParabolic.euclideanBall L := by
    have hv := hB ⟨z.1, ⟨z,hz,rfl⟩, rfl⟩
    have hs : PParabolic.spatialLength z.1 ≤ B := by
      simpa only [Metric.mem_closedBall,dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using hv
    change PParabolic.spatialLength z.1 < L
    exact hs.trans_lt (lt_of_le_of_lt (le_max_right _ _) hLK)
  let d : PParabolic.CapacityDatum n := ⟨L,F.sourceStart,1,h,K,hLpos,by linarith,hh,hK,
    by intro z hz; exact ⟨hKL z hz,F.sourceStart_before_K z hz,by linarith [hKend z hz]⟩⟩
  have hz0 : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < L
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVec,WithLp.toLp_zero,norm_zero] using hLpos
  have hp := hpin H (0,0) hH
  have hp' : U (0,0) = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (0,0)).toReal := by
    change U (0,0) = (if (0 : ℝ) ≤ b then 0 else (PParabolic.euclideanBall L).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,0)).toReal) 0) at hp
    rw [if_neg (not_le.mpr hb), Set.indicator_of_mem hz0] at hp
    exact hp
  let red := PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (0,0)
  have hzero : 0 ≤ red := by
    apply le_iInf
    intro v
    exact (v.property.2 (0,0) ⟨hz0,hb⟩).1
  have hD : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) L b) := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  have hc := PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) hD ψ h hh.le
    (fun y _ => (hψ y).2)
  have htop : red ≤ (h : EReal) := by
    change PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (0,0) ≤ _
    exact iInf_le_of_le ⟨fun _ : PParabolic.Space n × ℝ => (h : EReal),hc⟩ le_rfl
  have hnebot : red ≠ ⊥ := by intro he; rw [he] at hzero; simp at hzero
  have hnetop : red ≠ ⊤ := by intro he; rw [he] at htop; simp at htop
  have hu : PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (0,0) = (U (0,0) : EReal) := by
    change red = _
    rw [hp']
    exact (EReal.coe_toReal hnetop hnebot).symm
  exact hcompare d rfl rfl rfl (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hLK))
    (by norm_num) b hbK ψ (fun z _ => (hψ z).1) hψK (0,0) le_rfl hz0 hstart hb _ hu
/-- The origin comparison also covers families whose start lies after zero. -/
private theorem whole_space_compact_le_pinned_obstacle_origin_all_starts {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (K : Set (PParabolic.Space n × ℝ)) (h : ℝ) (hK : IsCompact K) (hh : 0 < h)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh)
    (hKend : ∀ z ∈ K, z.2 < 0)
    (R b t₂ : ℝ) (hR : 0 < R) (hb : b < 0) (hbK : ∀ z ∈ K, b < z.2)
    (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h) (hψK : ∀ z ∈ K, h ≤ ψ z)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
      ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1)) :
    F.potential 0 (0,0) ≤ U (0,0) := by
  by_cases hs : F.sourceStart < 0
  · exact whole_space_compact_le_pinned_obstacle_origin hn p K h hK hh F hKend hs
      R b t₂ hR hb hbK ψ U hψ hψK hpin
  · have hF : F.potential 0 (0,0) = 0 := F.zero_prehistory 0 (0,0) (le_of_not_gt hs)
    rw [hF]
    let L : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max 0 t₂ + 1) + 3
    have hL : 0 < L := by
      have ht : b ≤ max 0 t₂ + 1 := by linarith [le_max_left (0 : ℝ) t₂]
      have hl := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R) h b
        (max 0 t₂ + 1) hh.le ht
      dsimp only [L]
      linarith
    have hz0 : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L := by
      change PParabolic.spatialLength (0 : PParabolic.Space n) < L
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVec,WithLp.toLp_zero,norm_zero] using hL
    have hp := hpin 0 (0,0) le_rfl
    change U (0,0) = (if (0 : ℝ) ≤ b then 0 else (PParabolic.euclideanBall L).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,0)).toReal) 0) at hp
    rw [if_neg (not_le.mpr hb), Set.indicator_of_mem hz0] at hp
    rw [hp]
    let red := PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (0,0)
    have hzero : 0 ≤ red := by
      apply le_iInf
      intro v
      exact (v.property.2 (0,0) ⟨hz0,hb⟩).1
    have hD : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) L b) := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
    have hc := PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) hD ψ h hh.le
      (fun y _ => (hψ y).2)
    have htop : red ≤ (h : EReal) := by
      change PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (0,0) ≤ _
      exact iInf_le_of_le ⟨fun _ : PParabolic.Space n × ℝ => (h : EReal),hc⟩ le_rfl
    have hnebot : red ≠ ⊥ := by intro he; rw [he] at hzero; simp at hzero
    have hnetop : red ≠ ⊤ := by intro he; rw [he] at htop; simp at htop
    change 0 ≤ red.toReal
    apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_zero, EReal.coe_toReal hnetop hnebot] using hzero
/-- Assuming `U` agrees with the finite-cylinder reductions of `max f g`
(`hpin`), the paired support band gives the start-time premise at the compact
source and bounds its whole-space potential by the paired reduction. -/
private theorem whole_space_compact_le_paired_obstacle_origin {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (K : Set (PParabolic.Space n × ℝ)) (h : ℝ) (hK : IsCompact K) (hh : 0 < h)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh)
    (hKend : ∀ z ∈ K, z.2 < 0)
    (R b t₁ t₂ : ℝ) (hR : 0 < R) (hbt : b < t₁) (htt : t₁ ≤ t₂) (ht0 : t₂ < 0)
    (f g U : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ h) (hg : ∀ z, 0 ≤ g z ∧ g z ≤ h)
    (hfs : tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂)
    (hgs : tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂)
    (hKplateau : ∀ z ∈ K, max f g z = h)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
      ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) :
    F.potential 0 (0,0) ≤ U (0,0) := by
  classical
  have hbK : ∀ z ∈ K, b < z.2 := by
    intro z hz
    have hp := hKplateau z hz
    change max (f z) (g z) = h at hp
    have hne : f z ≠ 0 ∨ g z ≠ 0 := by
      by_contra hbad
      push Not at hbad
      rw [hbad.1,hbad.2] at hp
      simp only [max_self] at hp
      linarith
    rcases hne with hfne | hgne
    · have hzfs : z ∈ tsupport f := (subset_tsupport f) (by simpa only [Function.mem_support] using hfne)
      have ht := (hfs hzfs).2.1
      linarith
    · have hzgs : z ∈ tsupport g := (subset_tsupport g) (by simpa only [Function.mem_support] using hgne)
      have ht := (hgs hzgs).2.1
      linarith
  have hb : b < 0 := (hbt.trans_le htt).trans ht0
  have hbound : ∀ z, 0 ≤ max f g z ∧ max f g z ≤ h := by
    intro z
    exact ⟨le_trans (hf z).1 (le_max_left _ _), max_le (hf z).2 (hg z).2⟩
  apply whole_space_compact_le_pinned_obstacle_origin_all_starts hn p K h hK hh F hKend
    R b t₂ hR hb hbK (max f g) U hbound _ hpin
  intro z hz
  exact (hKplateau z hz).ge
/-- A bounded obstacle's reduction equals its height at a point where the
obstacle attains that height. -/
private theorem reduction_eq_at_height {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n × ℝ)) (hD : IsOpen D) (h : ℝ) (hh : 0 ≤ h)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ∀ z ∈ D, 0 ≤ ψ z ∧ ψ z ≤ h)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ D) (hψz : ψ z = h) :
    PParabolic.Supersolutions.Comparison.pointwiseReduction p D ψ z = (h : EReal) := by
  apply le_antisymm
  · have hc := PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p D hD ψ h hh (fun y hy => (hψ y hy).2)
    exact iInf_le_of_le ⟨fun _ => (h : EReal),hc⟩ le_rfl
  · apply le_iInf
    intro v
    have hv := (v.property.2 z hz).2
    simpa only [hψz] using hv

/-- Assuming `U` agrees with the finite-cylinder reductions (`hpin`), it equals
the obstacle height near every point where the obstacle locally equals that
height. -/
private theorem pinned_obstacle_height_neighborhood {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R b t₂ h : ℝ) (hR : 0 < R) (hh : 0 < h)
    (ψ U : PParabolic.Space n × ℝ → ℝ) (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
      ∀ y, y.2 ≤ H → U y = (if y.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) y.1))
    (z : PParabolic.Space n × ℝ) (hzb : b < z.2)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V) (hzV : z ∈ V)
    (hψV : EqOn ψ (fun _ => h) V) :
    ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧ EqOn U (fun _ => h) W := by
  let k : ℝ := ((p.val.val-1)/(p.val.val-2))^(p.val.val-1)*h^(p.val.val-2)
  have hk : 0 < k := by
    dsimp [k]
    exact mul_pos (Real.rpow_pos_of_pos (div_pos (by linarith [p.property]) (by linarith [p.property])) _)
      (Real.rpow_pos_of_pos hh _)
  let H₀ : ℝ := (|PParabolic.spatialLength z.1| + |3*R+4| + |b| + 1)/k + 1
  have hkH₀ : k*H₀ = |PParabolic.spatialLength z.1| + |3*R+4| + |b| + 1 + k := by
    dsimp [H₀]
    field_simp
  let H : ℝ := max (H₀ + |b|) (|z.2|+1)
  have hH₀ : H₀ + |b| ≤ H := le_max_left _ _
  have hzH : z.2 < H := by dsimp [H]; linarith [le_max_right (H₀ + |b|) (|z.2|+1),le_abs_self z.2]
  let L : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
  have hLform : L = 3*R+4+k*(max H t₂+1-b) := by
    dsimp [L, PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius, k]
    ring
  have hzL : PParabolic.spatialLength z.1 < L := by
    rw [hLform]
    have hm := le_max_left H t₂
    have hmult : k*H₀ ≤ k*(max H t₂ + 1 - b) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self b]) hk.le
    linarith [hkH₀, le_abs_self (PParabolic.spatialLength z.1), neg_le_abs (3*R+4),
      abs_nonneg (PParabolic.spatialLength z.1), abs_nonneg b, abs_nonneg (3*R+4)]
  let W := V ∩ (PParabolic.euclideanBall L ×ˢ Ioo b H)
  have hW : IsOpen W := hV.inter ((PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo)
  have hzW : z ∈ W := ⟨hzV, hzL, hzb, hzH⟩
  refine ⟨W,hW,hzW,?_⟩
  intro y hy
  have hyD : y ∈ PParabolic.Analysis.Comparison.continuationCylinder L b := ⟨hy.2.1,hy.2.2.1⟩
  have hD : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) L b) := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  have hred := reduction_eq_at_height p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) hD h hh.le ψ
    (fun x _ => hψ x) y hyD (hψV hy.1)
  have hU := hpin H y hy.2.2.2.le
  change U y = (if y.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
    (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) y.1) at hU
  rw [if_neg (not_le.mpr hy.2.2.1), Set.indicator_of_mem hy.2.1, hred] at hU
  simpa using hU
/-- Open height plateaus of the two finite obstacle families pass to their
paired maximum. -/
private theorem paired_obstacle_near_height {n : ℕ} (I : Finset ℕ) (hI : I.Nonempty)
    (h : ℝ) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (E : ℕ → Set (PParabolic.Space n × ℝ))
    (hψ : ∀ j ∈ I, ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h)
    (hθ : ∀ j ∈ I, ∀ z, 0 ≤ θ j z ∧ θ j z ≤ h)
    (hnear : ∀ j ∈ I, ∀ z ∈ E j, ∃ V : Set (PParabolic.Space n × ℝ),
      IsOpen V ∧ z ∈ V ∧ (EqOn (ψ j) (fun _ => h) V ∨ EqOn (θ j) (fun _ => h) V)) :
    let f := I.sup' hI ψ
    let g := I.sup' hI θ
    (∀ z, 0 ≤ max f g z ∧ max f g z ≤ h) ∧
      ∀ z ∈ ⋃ j ∈ I, E j, ∃ V : Set (PParabolic.Space n × ℝ),
        IsOpen V ∧ z ∈ V ∧ EqOn (max f g) (fun _ => h) V := by
  dsimp only
  have hb (z : PParabolic.Space n × ℝ) :
      0 ≤ max (I.sup' hI ψ) (I.sup' hI θ) z ∧
        max (I.sup' hI ψ) (I.sup' hI θ) z ≤ h := by
    have hIcopy := hI
    obtain ⟨j,hj⟩ := hIcopy
    have hl : ψ j z ≤ (I.sup' hI ψ) z := (Finset.le_sup' ψ hj) z
    have hf : (I.sup' hI ψ) z ≤ h := by
      rw [Finset.sup'_apply]
      exact Finset.sup'_le hI _ (fun i hi => (hψ i hi z).2)
    have hg : (I.sup' hI θ) z ≤ h := by
      rw [Finset.sup'_apply]
      exact Finset.sup'_le hI _ (fun i hi => (hθ i hi z).2)
    change 0 ≤ max ((I.sup' hI ψ) z) ((I.sup' hI θ) z) ∧ _
    exact ⟨le_trans (le_trans (hψ j hj z).1 hl) (le_max_left _ _), max_le hf hg⟩
  refine ⟨hb, ?_⟩
  intro z hz
  simp only [mem_iUnion] at hz
  obtain ⟨j,hj,hzj⟩ := hz
  obtain ⟨V,hV,hzV,hplateau⟩ := hnear j hj z hzj
  refine ⟨V,hV,hzV,?_⟩
  intro y hy
  apply le_antisymm (hb y).2
  rcases hplateau with hψV | hθV
  · have hl : ψ j y ≤ (I.sup' hI ψ) y := (Finset.le_sup' ψ hj) y
    change h ≤ max ((I.sup' hI ψ) y) ((I.sup' hI θ) y)
    rw [hψV hy] at hl
    exact hl.trans (le_max_left _ _)
  · have hl : θ j y ≤ (I.sup' hI θ) y := (Finset.le_sup' θ hj) y
    change h ≤ max ((I.sup' hI ψ) y) ((I.sup' hI θ) y)
    rw [hθV hy] at hl
    exact hl.trans (le_max_right _ _)
/-- Assuming `U` agrees with the finite-cylinder reductions of the paired
obstacles (`hpin`), finite paired obstacle families give the compact-potential
comparison and height neighborhoods. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.paired_obstacle_majorant_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (I : Finset ℕ) (hI : I.Nonempty)
    (h : ℝ) (hh : 0 < h) (E : ℕ → Set (PParabolic.Space n × ℝ))
    (hK : IsCompact (⋃ j ∈ I, E j))
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) h hK hh)
    (hKend : ∀ z ∈ ⋃ j ∈ I, E j, z.2 < 0)
    (R b t₁ t₂ : ℝ) (hR : 0 < R) (hbt : b < t₁) (htt : t₁ ≤ t₂) (ht0 : t₂ < 0)
    (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ j ∈ I, ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h)
    (hθ : ∀ j ∈ I, ∀ z, 0 ≤ θ j z ∧ θ j z ≤ h)
    (hnear : ∀ j ∈ I, ∀ z ∈ E j, ∃ V : Set (PParabolic.Space n × ℝ),
      IsOpen V ∧ z ∈ V ∧ (EqOn (ψ j) (fun _ => h) V ∨ EqOn (θ j) (fun _ => h) V))
    (hfs : tsupport (I.sup' hI ψ) ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂)
    (hgs : tsupport (I.sup' hI θ) ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
      ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
          (max (I.sup' hI ψ) (I.sup' hI θ)) (x,z.2)).toReal) z.1)) :
    F.potential 0 (0,0) ≤ U (0,0) ∧
      ∀ z ∈ ⋃ j ∈ I, E j, ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
        EqOn U (fun _ => h) W := by
  classical
  let f := I.sup' hI ψ
  let g := I.sup' hI θ
  obtain ⟨hbg,hng⟩ := Wiener.Necessity.paired_obstacle_near_height I hI h ψ θ E hψ hθ hnear
  have hf (z : PParabolic.Space n × ℝ) : 0 ≤ f z ∧ f z ≤ h := by
    have hIcopy := hI
    obtain ⟨j,hj⟩ := hIcopy
    have hl : ψ j z ≤ f z := (Finset.le_sup' ψ hj) z
    exact ⟨(hψ j hj z).1.trans hl, (le_max_left (f z) (g z)).trans (hbg z).2⟩
  have hg (z : PParabolic.Space n × ℝ) : 0 ≤ g z ∧ g z ≤ h := by
    have hIcopy := hI
    obtain ⟨j,hj⟩ := hIcopy
    have hl : θ j z ≤ g z := (Finset.le_sup' θ hj) z
    exact ⟨(hθ j hj z).1.trans hl, (le_max_right (f z) (g z)).trans (hbg z).2⟩
  have hKplateau (z : PParabolic.Space n × ℝ) (hz : z ∈ ⋃ j ∈ I, E j) : max f g z = h := by
    obtain ⟨V,_,hzV,hV⟩ := hng z hz
    exact hV hzV
  have hbK (z : PParabolic.Space n × ℝ) (hz : z ∈ ⋃ j ∈ I, E j) : b < z.2 := by
    have hp := hKplateau z hz
    change max (f z) (g z) = h at hp
    have hne : f z ≠ 0 ∨ g z ≠ 0 := by
      by_contra hbad
      push Not at hbad
      rw [hbad.1,hbad.2] at hp
      simp only [max_self] at hp
      linarith
    rcases hne with hfne | hgne
    · have ht := (hfs ((subset_tsupport f) (by simpa only [Function.mem_support] using hfne))).2.1
      linarith
    · have ht := (hgs ((subset_tsupport g) (by simpa only [Function.mem_support] using hgne))).2.1
      linarith
  refine ⟨Wiener.Necessity.whole_space_compact_le_paired_obstacle_origin hn p _ h hK hh F hKend
    R b t₁ t₂ hR hbt htt ht0 f g U hf hg hfs hgs hKplateau hpin, ?_⟩
  intro z hz
  obtain ⟨V,hV,hzV,hVeq⟩ := hng z hz
  exact Wiener.Necessity.pinned_obstacle_height_neighborhood p R b t₂ h hR hh (max f g) U hbg hpin
    z (hbK z hz) V hV hzV hVeq
/-- Removal of an arbitrarily small additive error with a fixed coefficient. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.le_of_all_positive_linear_errors (x y C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C*ε) : x ≤ y := by
  by_contra hxy
  have hgap : 0 < x-y := by linarith
  let ε : ℝ := (x-y)/(2*(C+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hden : 0 < 2*(C+1) := by linarith
  have hratio : C*ε ≤ (x-y)/2 := by
    dsimp [ε]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [hgap]
  have hbound := h ε hε
  linarith
/-- An arbitrarily small restoration excess can be removed after comparison. -/
private theorem le_of_arbitrarily_small_majorants (x S C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, x ≤ u ∧ u ≤ C*S + C*ε) :
    x ≤ C*S := by
  apply PParabolic.Boundary.Internal.Necessity.le_of_all_positive_linear_errors x (C*S) C hC
  intro ε hε
  obtain ⟨u,hxu,hu⟩ := h ε hε
  exact hxu.trans hu
end Wiener.Necessity
end
