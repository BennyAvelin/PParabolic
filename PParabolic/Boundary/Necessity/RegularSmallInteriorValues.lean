/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.UpperMainSmallTailFixedFamily
public import PParabolic.Boundary.Necessity.SameObstacleFiniteSupremum
public import PParabolic.Boundary.Necessity.PastRepresentativeDisplay
public import PParabolic.Boundary.Necessity.IntrinsicNecessityComplementDyadicCover
import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceAnyBall
import PParabolic.Capacity.ContinuousContinuationCrossStart
import PParabolic.Obstacle.Reduction.BoundedReduction
import PParabolic.Obstacle.Penalty.ContinuationObstacle
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- The source finite-small potentials can be selected together, retaining their source identities. -/
private theorem upper_main_finite_small_identified_family {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    ∃ (A : ℝ) (_hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (_hq : ∀ j, 0 < q j)
      (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (U : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
      C * (∑' j : ℕ, q (j+N)) < (a/A)/4 ∧
      (∀ m, U m (0,0) ≤ C * ∑ j ∈ Finset.Icc N m.val, q j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ j, N ≤ j →
        ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
        (∀ z, 0 ≤ max (ψ j z) (θ j z) ∧ max (ψ j z) (θ j z) ≤ a/A) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
            Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) ⊆ V ∧
          ∀ z ∈ V, max (ψ j z) (θ j z) = a/A) ∧
      (∀ m, U m (0,0) < (a/A)/4) ∧
      ((⨆ m : {m : ℕ // N ≤ m}, (U m (0,0) : EReal)) ≤ ((a/A)/4 : ℝ)) ∧
      ∀ m, let I := Finset.Icc N m.val
        let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
        let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
        ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
          tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
          tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
          ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂+1)+3
            ∀ z, z.2 ≤ H → U m z =
              (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  dsimp only
  obtain ⟨A,hA,C,hC,hmain⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_small_tail_fixed_family hn p
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout⟩ :=
    hmain T hTL hTC a R₀ ha hR₀ hω
  have hex (m : {m : ℕ // N ≤ m}) : ∃ u : PParabolic.Space n × ℝ → ℝ,
      u (0,0) < (a/A)/4 ∧ u (0,0) ≤ C * ∑ j ∈ Finset.Icc N m.val, q j ∧
      let I := Finset.Icc N m.val
      let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
      let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
      ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
        tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂+1)+3
          ∀ z, z.2 ≤ H → u z =
            (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
              (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
    obtain ⟨R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,V,u,hV,hzero,hpin,hupper,heq,hpower,hmax,hsmall⟩ := hout m.val m.property
    exact ⟨u,hsmall,hupper.trans_eq heq,R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,fun H z hz => (hpin H z hz).2⟩
  choose U hU using hex
  have hcover : ∀ j, N ≤ j →
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
      (∀ z, 0 ≤ max (ψ j z) (θ j z) ∧ max (ψ j z) (θ j z) ≤ a/A) ∧
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) ⊆ V ∧
        ∀ z ∈ V, max (ψ j z) (θ j z) = a/A := by
    intro j hj
    have hs := hsite j hj
    dsimp only at hs
    obtain ⟨hgeo,hψ,hθ,_⟩ := hs
    obtain ⟨_hψc,_hψk,_hψs,hψb,Vψ,hVψ,hF,hψv⟩ := hψ
    obtain ⟨_hθc,_hθk,_hθs,hθb,Vθ,hVθ,hK,hθv⟩ := hθ
    refine ⟨_hψc,_hψk,_hθc,_hθk,?_,Vψ ∪ Vθ,hVψ.union hVθ,?_,?_⟩
    · intro z
      exact ⟨le_max_of_le_left (hψb z).1, max_le (hψb z).2 (hθb z).2⟩
    · intro z hz
      by_cases hzcore : PParabolic.spatialLength z.1 ≤ PParabolic.intrinsicRadius p.val j (q j) (hq j)
      · exact Or.inr (hK ⟨hz,hzcore⟩)
      · exact Or.inl (hF ⟨hz,le_of_not_ge hzcore⟩)
    · intro z hz
      rcases hz with hz | hz
      · have hp : ψ j z = a/A := hψv hz
        rw [hp, max_eq_left (hθb z).2]
      · have ht : θ j z = a/A := hθv hz
        rw [ht, max_eq_right (hψb z).2]
  refine ⟨N,hN,q,hq,ψ,θ,U,hbudget,fun m => (hU m).2.1,hsupport,hcover,fun m => (hU m).1,?_,?_⟩
  · exact iSup_le (fun m => EReal.coe_le_coe_iff.mpr (hU m).1.le)
  intro m
  exact (hU m).2.2
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- The two source indexings define the same finite-max obstacle. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.finite_max_tail_shift {α : Type*} (N k : ℕ) (χ : ℕ → α → ℝ) :
    (Finset.Icc N (N+k)).sup'
      ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N k⟩⟩ (fun i => χ i) =
    (Finset.Icc 0 k).sup'
      ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le k⟩⟩ (fun i => χ (N+i)) := by
  classical
  funext x
  have hl := Finset.sup'_apply
    (s := Finset.Icc N (N+k))
    (⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N k⟩⟩)
    (fun i : ℕ => χ i) x
  have hr := Finset.sup'_apply
    (s := Finset.Icc 0 k)
    (⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le k⟩⟩)
    (fun i : ℕ => χ (N+i)) x
  rw [hl,hr]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    have h := Finset.mem_Icc.mp hi
    have him : i-N ∈ Finset.Icc 0 k := by
      apply Finset.mem_Icc.mpr
      omega
    have hs := Finset.le_sup' (fun j => χ (N+j) x) him
    simpa only [Nat.add_sub_of_le h.1] using hs
  · apply Finset.sup'_le
    intro i hi
    have h := Finset.mem_Icc.mp hi
    have him : N+i ∈ Finset.Icc N (N+k) := by
      apply Finset.mem_Icc.mpr
      omega
    exact Finset.le_sup' (fun j => χ j x) him
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem compactLowerRegularization_congr_on_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (f g : PParabolic.Space n × ℝ → EReal)
    (hfg : ∀ z ∈ U, f z = g z) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U f z = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z := by
  unfold PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
  apply iSup_congr
  intro ρ
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply iInf_congr
  intro y
  exact hfg y.val (ρ.property.2 (subset_closure y.property))

private theorem bounded_balayage_source_reduction_identity {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ z ∈ U, PParabolic.boundedBalayage p U ψ a z =
      PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := by
  obtain ⟨_, _, hredEq, henv, _⟩ :=
    PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψ hψ
  intro z hz
  change PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z = _
  calc
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z =
        PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z :=
      compactLowerRegularization_congr_on_source U _ _
        (fun y hy => hredEq y hy) z
    _ = PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := henv _ z hz


/-- On the same continuation cylinder, the bounded and pointwise reductions agree. -/
private theorem continuous_obstacle_continuation_reduction_identity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ a z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := by
  classical
  have hΩ : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  obtain ⟨V,_hcont,_hweak,_hbound,_hbottom,_hlateral,_htrace,_hcontact,_hoff,
    _hsuper,_hminimal,hVred,_hpre,_hside⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ hψ hcψ hsψ hbψ
  intro z hz
  calc
    PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ a z =
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z :=
      bounded_balayage_source_reduction_identity p _ hΩ ψ a ha (fun y _ => hbψ y) z hz
    _ = (V z : EReal) := (hVred z hz).2
    _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := (hVred z hz).1.symm
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- Stabilized source potentials have the same origin value at any two sufficiently large radii. -/
private theorem continuous_obstacle_stabilized_origin_same_bottom {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R L₁ L₂ a b t₁ t₂ T : ℝ)
    (hR : 0 < R) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂ : t₂ < 0) (hT : 0 < T)
    (hL₁ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L₁)
    (hL₂ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b) ψ (0,0)).toReal =
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b) ψ (0,0)).toReal := by
  have hb0 : b < 0 := hbt₁.trans (ht₁t₂.trans_lt ht₂)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbT : b ≤ T := (hb0.trans hT).le
  have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbT
  have hL₁pos : 0 < L₁ := by linarith
  have hL₂pos : 0 < L₂ := by linarith
  have hzero₁ : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L₁ := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < L₁
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using hL₁pos
  have hzero₂ : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L₂ := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < L₂
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using hL₂pos
  have heq := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_any_stabilizing_balls_potential_agree hn p R L₁ L₂ a b t₁ t₂ T
    hR hbt₁ ht₁t₂ (ht₂.trans hT) hL₁ hL₂ ψ hψc hψb hψs 0 ⟨hb0,hT⟩
  have hpoint := congrFun heq (0 : PParabolic.Space n)
  simpa only [Set.indicator_of_mem hzero₁, Set.indicator_of_mem hzero₂] using hpoint
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Capacity Wiener.Evolution.Penalty
open scoped Topology ENNReal

/-- Moving the zero-data start earlier does not change the continuous obstacle reduction. -/
private theorem continuous_obstacle_reduction_cross_start {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b₀ b c a : ℝ) (hR : 0 < R) (hbb : b₀ ≤ b) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b₀) ψ z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := by
  classical
  have hs₀ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b₀ := by
    intro z hz
    have h := hsψ hz
    exact ⟨h.1,hbb.trans_lt h.2.1⟩
  have hs : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    have h := hsψ hz
    exact ⟨h.1,h.2.1⟩
  obtain ⟨U₀,_hc₀,_hw₀,_hb₀,_hbottom₀,_hside₀,_ht₀,_hcontact₀,_hoff₀,
    _hsuper₀,_hmin₀,hred₀,_hpre₀,_hlat₀⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b₀ a hR ha ψ hψ hcψ hs₀ hψa
  obtain ⟨U,_hc,_hw,_hb,_hbottom,_hside,_ht,_hcontact,_hoff,
    _hsuper,_hmin,hred,_hpre,_hlat⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ hψ hcψ hs hψa
  intro z hz
  have hz₀ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b₀ := ⟨hz.1,hbb.trans_lt hz.2⟩
  have hcross := PParabolic.Capacity.Internal.Capacity.continuous_obstacle_continuation_cross_start hn p hp R b₀ b c a hR hbb hbc ha ψ hψ hcψ hsψ hψa z hz
  calc
    PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b₀) ψ z = (U₀ z : EReal) := (hred₀ z hz₀).1
    _ = PParabolic.balayage p R b₀ ψ z := (hred₀ z hz₀).2.symm
    _ = PParabolic.balayage p R b ψ z := hcross
    _ = (U z : EReal) := (hred z hz).2
    _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := (hred z hz).1.symm
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Sufficiency Wiener.Comparison Wiener.Capacity Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- Stabilized origin values agree for two starts below the same source support. -/
private theorem continuous_obstacle_stabilized_origin_cross_start {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R L₁ L₂ a b₁ b₂ t₁ t₂ T : ℝ)
    (hR : 0 < R) (hb₁ : b₁ < t₁) (hb₂ : b₂ < t₁)
    (ht₁t₂ : t₁ ≤ t₂) (ht₂ : t₂ < 0) (hT : 0 < T)
    (hL₁ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b₁ T + 2 < L₁)
    (hL₂ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b₂ T + 2 < L₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b₁) ψ (0,0)).toReal =
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂) ψ (0,0)).toReal := by
  classical
  let L := max L₁ L₂
  have hb₁0 : b₁ < 0 := (hb₁.trans_le ht₁t₂).trans ht₂
  have hb₂0 : b₂ < 0 := (hb₂.trans_le ht₁t₂).trans ht₂
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b₁ T ha (hb₁0.trans hT).le
  have hRL : R < L := by dsimp [L]; linarith [le_max_left L₁ L₂]
  have hL : 0 < L := hR.trans hRL
  have hL₁' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b₁ T + 2 < L := hL₁.trans_le (le_max_left _ _)
  have hL₂' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b₂ T + 2 < L := hL₂.trans_le (le_max_right _ _)
  have hleft := continuous_obstacle_stabilized_origin_same_bottom hn p R L₁ L a b₁ t₁ t₂ T
    hR hb₁ ht₁t₂ ht₂ hT hL₁ hL₁' ψ hψc hψb hψs
  have hright := continuous_obstacle_stabilized_origin_same_bottom hn p R L₂ L a b₂ t₁ t₂ T
    hR hb₂ ht₁t₂ ht₂ hT hL₂ hL₂' ψ hψc hψb hψs
  have hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) (max b₁ b₂) 1 := by
    intro z hz
    have h := hψs hz
    exact ⟨h.1.trans hRL,max_lt (hb₁.trans_le h.2.1) (hb₂.trans_le h.2.1),by linarith [h.2.2]⟩
  have hz : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ PParabolic.Analysis.Comparison.continuationCylinder L (max b₁ b₂) := by
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < L
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hL
    · exact max_lt hb₁0 hb₂0
  have hred : PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₁) ψ (0,0) =
      PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₂) ψ (0,0) := by
    rcases le_total b₁ b₂ with hle | hle
    · have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₂ 1 := by
        simpa only [max_eq_right hle] using hs
      have hz' : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ PParabolic.Analysis.Comparison.continuationCylinder L b₂ := by
        simpa only [max_eq_right hle] using hz
      exact continuous_obstacle_reduction_cross_start hn p.val (Or.inr p.property) L b₁ b₂ 1 a
        hL hle (by linarith) ha ψ hψc hcψ hs' hψb (0,0) hz'
    · have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₁ 1 := by
        simpa only [max_eq_left hle] using hs
      have hz' : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ PParabolic.Analysis.Comparison.continuationCylinder L b₁ := by
        simpa only [max_eq_left hle] using hz
      exact (continuous_obstacle_reduction_cross_start hn p.val (Or.inr p.property) L b₂ b₁ 1 a
        hL hle (by linarith) ha ψ hψc hcψ hs' hψb (0,0) hz').symm
  exact hleft.trans ((congrArg EReal.toReal hred).trans hright.symm)
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Sufficiency Wiener.Comparison Wiener.Capacity Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- Stabilized origin values agree for independently chosen source cylinders. -/
private theorem continuous_obstacle_stabilized_origin_independent_cylinders {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R₁ R₂ L₁ L₂ a b₁ b₂ t₁ t₂ s₁ s₂ T₁ T₂ : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hb₁ : b₁ < t₁) (hb₂ : b₂ < s₁)
    (htt : t₁ ≤ t₂) (hss : s₁ ≤ s₂) (ht₂ : t₂ < 0) (hs₂ : s₂ < 0)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hL₁ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b₁ T₁ + 2 < L₁)
    (hL₂ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b₂ T₂ + 2 < L₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs₁ : tsupport ψ ⊆ PParabolic.euclideanBall R₁ ×ˢ Icc t₁ t₂)
    (hψs₂ : tsupport ψ ⊆ PParabolic.euclideanBall R₂ ×ˢ Icc s₁ s₂) :
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b₁) ψ (0,0)).toReal =
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂) ψ (0,0)).toReal := by
  classical
  let L := max L₁ L₂
  have hb₁0 : b₁ < 0 := (hb₁.trans_le htt).trans ht₂
  have hb₂0 : b₂ < 0 := (hb₂.trans_le hss).trans hs₂
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R₁ a b₁ T₁ ha (hb₁0.trans hT₁).le
  have hRL : R₁ < L := by dsimp [L]; linarith [le_max_left L₁ L₂]
  have hL : 0 < L := hR₁.trans hRL
  have hL₁' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b₁ T₁ + 2 < L := hL₁.trans_le (le_max_left _ _)
  have hL₂' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b₂ T₂ + 2 < L := hL₂.trans_le (le_max_right _ _)
  have hleft := continuous_obstacle_stabilized_origin_same_bottom hn p R₁ L₁ L a b₁ t₁ t₂ T₁
    hR₁ hb₁ htt ht₂ hT₁ hL₁ hL₁' ψ hψc hψb hψs₁
  have hright := continuous_obstacle_stabilized_origin_same_bottom hn p R₂ L₂ L a b₂ s₁ s₂ T₂
    hR₂ hb₂ hss hs₂ hT₂ hL₂ hL₂' ψ hψc hψb hψs₂
  have hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) (max b₁ b₂) 1 := by
    intro z hz
    have h₁ := hψs₁ hz
    have h₂ := hψs₂ hz
    exact ⟨h₁.1.trans hRL,max_lt (hb₁.trans_le h₁.2.1) (hb₂.trans_le h₂.2.1),by linarith [h₁.2.2]⟩
  have hz : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ PParabolic.Analysis.Comparison.continuationCylinder L (max b₁ b₂) := by
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < L
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hL
    · exact max_lt hb₁0 hb₂0
  have hred : PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₁) ψ (0,0) =
      PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₂) ψ (0,0) := by
    rcases le_total b₁ b₂ with hle | hle
    · have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₂ 1 := by
        simpa only [max_eq_right hle] using hs
      have hz' : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ PParabolic.Analysis.Comparison.continuationCylinder L b₂ := by
        simpa only [max_eq_right hle] using hz
      exact continuous_obstacle_reduction_cross_start hn p.val (Or.inr p.property) L b₁ b₂ 1 a
        hL hle (by linarith) ha ψ hψc hcψ hs' hψb (0,0) hz'
    · have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₁ 1 := by
        simpa only [max_eq_left hle] using hs
      have hz' : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ PParabolic.Analysis.Comparison.continuationCylinder L b₁ := by
        simpa only [max_eq_left hle] using hz
      exact (continuous_obstacle_reduction_cross_start hn p.val (Or.inr p.property) L b₂ b₁ 1 a
        hL hle (by linarith) ha ψ hψc hcψ hs' hψb (0,0) hz').symm
  exact hleft.trans ((congrArg EReal.toReal hred).trans hright.symm)
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Sufficiency Wiener.Comparison Wiener.Capacity Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- Assuming `U` agrees with the finite-ball reductions (`hpin`), its value at
the origin equals the second stabilized cylinder reduction. -/
private theorem source_pinned_origin_eq_common_balayage {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R₁ R₂ a b₁ b₂ t₁ t₂ s₁ s₂ : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hb₁ : b₁ < t₁) (hb₂ : b₂ < s₁)
    (htt : t₁ ≤ t₂) (hss : s₁ ≤ s₂) (ht₂ : t₂ < 0) (hs₂ : s₂ < 0)
    (ψ U : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs₁ : tsupport ψ ⊆ PParabolic.euclideanBall R₁ ×ˢ Icc t₁ t₂)
    (hψs₂ : tsupport ψ ⊆ PParabolic.euclideanBall R₂ ×ˢ Icc s₁ s₂)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b₁ (max H t₂+1)+3
      ∀ z, z.2 ≤ H → U z = if z.2 ≤ b₁ then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₁) ψ (x,z.2)).toReal) z.1) :
    let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b₂ 1+3
    U (0,0) = (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂) ψ a (0,0)).toReal := by
  classical
  let L₁ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b₁ 1+3
  let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b₂ 1+3
  have hb₁0 : b₁ < 0 := (hb₁.trans_le htt).trans ht₂
  have hb₂0 : b₂ < 0 := (hb₂.trans_le hss).trans hs₂
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbase₁ := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R₁ a b₁ 1 ha (by linarith : b₁ ≤ 1)
  have hbase₂ := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R₂ a b₂ 1 ha (by linarith : b₂ ≤ 1)
  have hRL₁ : R₁ < L₁ := by dsimp [L₁]; linarith
  have hRL₂ : R₂ < L₂ := by dsimp [L₂]; linarith
  have hL₁ : 0 < L₁ := hR₁.trans hRL₁
  have hL₂ : 0 < L₂ := hR₂.trans hRL₂
  have hzero₁ : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L₁ := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < L₁
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using hL₁
  have hzero₂ : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L₂ := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < L₂
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using hL₂
  have hscont : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂ := by
    intro z hz
    have hs := hψs₂ hz
    exact ⟨hs.1.trans hRL₂,hb₂.trans_le hs.2.1⟩
  have hz₂ : ((0 : PParabolic.Space n),(0 : ℝ)) ∈ PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂ := ⟨hzero₂,hb₂0⟩
  have hbal := continuous_obstacle_continuation_reduction_identity hn p.val (Or.inr p.property)
    L₂ b₂ a hL₂ ha ψ hψc hcψ hscont hψb (0,0) hz₂
  have hL₁bound : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b₁ 1+2 < L₁ := by dsimp [L₁]; linarith
  have hL₂bound : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b₂ 1+2 < L₂ := by dsimp [L₂]; linarith
  have hcmp := continuous_obstacle_stabilized_origin_independent_cylinders hn p
    R₁ R₂ L₁ L₂ a b₁ b₂ t₁ t₂ s₁ s₂ 1 1 hR₁ hR₂ hb₁ hb₂ htt hss ht₂ hs₂
    (by norm_num) (by norm_num) hL₁bound hL₂bound ψ hψc hcψ hψb hψs₁ hψs₂
  have hU : U (0,0) = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b₁) ψ (0,0)).toReal := by
    have h := hpin 0 (0,0) (by norm_num)
    simp only [show max (0:ℝ) t₂ = 0 from max_eq_left ht₂.le, zero_add] at h
    rw [if_neg (not_le_of_gt hb₁0)] at h
    change U (0,0) = (PParabolic.euclideanBall L₁).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b₁) ψ (x,0)).toReal) 0 at h
    rw [Set.indicator_of_mem hzero₁] at h
    exact h
  calc
    U (0,0) = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b₁) ψ (0,0)).toReal := hU
    _ = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂) ψ (0,0)).toReal := hcmp
    _ = (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂) ψ a (0,0)).toReal := congrArg EReal.toReal hbal.symm
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Sufficiency Wiener.Comparison Wiener.Capacity Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- A source finite potential agrees at the origin with the potential on the
common continuation cylinder. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.source_finite_potential_eq_step2_at_origin {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R₁ R₂ a b₁ b₂ t₁ t₂ s₁ s₂ : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hb₁ : b₁ < t₁) (hb₂ : b₂ < s₁)
    (htt : t₁ ≤ t₂) (hss : s₁ ≤ s₂) (ht₂ : t₂ < 0) (hs₂ : s₂ < 0)
    (ψ U W : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs₁ : tsupport ψ ⊆ PParabolic.euclideanBall R₁ ×ˢ Icc t₁ t₂)
    (hψs₂ : tsupport ψ ⊆ PParabolic.euclideanBall R₂ ×ˢ Icc s₁ s₂)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b₁ (max H t₂+1)+3
      ∀ z, z.2 ≤ H → U z = if z.2 ≤ b₁ then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₁) ψ (x,z.2)).toReal) z.1)
    (hlocal : let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b₂ 1+3
      ∀ z ∈ PParabolic.euclideanBall L₂ ×ˢ Iio (1:ℝ), W z = if z.2 ≤ b₂ then 0 else
        (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b₂) ψ a z).toReal) :
    U (0,0) = W (0,0) := by
  classical
  have hb₂0 : b₂ < 0 := (hb₂.trans_le hss).trans hs₂
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R₂ a b₂ 1 ha (by linarith : b₂ ≤ 1)
  let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b₂ 1+3
  have hL₂ : 0 < L₂ := by dsimp [L₂]; linarith
  have hz : ((0 : PParabolic.Space n),(0 : ℝ)) ∈ PParabolic.euclideanBall L₂ ×ˢ Iio (1:ℝ) := by
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < L₂
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hL₂
    · norm_num
  have hW := hlocal (0,0) hz
  rw [if_neg (not_le_of_gt hb₂0)] at hW
  have hU := Wiener.Necessity.source_pinned_origin_eq_common_balayage hn p R₁ R₂ a b₁ b₂ t₁ t₂ s₁ s₂
    hR₁ hR₂ hb₁ hb₂ htt hss ht₂ hs₂ ψ U hψc hcψ hψb hψs₁ hψs₂ hpin
  exact hU.trans hW.symm
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

private theorem finite_sup_prime_continuous_source {α X : Type*} [TopologicalSpace X]
    [DecidableEq α] (s : Finset α) :
    ∀ (hs : s.Nonempty) (f : α → X → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (s.sup' hs f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      rcases hs with ⟨i, hi⟩
      simp at hi
  | @insert a s ha ih =>
      intro hs f hf
      by_cases hsn : s.Nonempty
      · rw [Finset.sup'_insert hsn]
        exact (hf a (Finset.mem_insert_self ..)).sup
          (ih hsn f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
        subst s
        simpa [insert_empty_eq, Finset.sup'_singleton] using hf a (by simp)

private theorem finite_sup_prime_compact_support_source {α X : Type*} [TopologicalSpace X]
    [DecidableEq α] (s : Finset α) :
    ∀ (hs : s.Nonempty) (f : α → X → ℝ),
      (∀ i ∈ s, HasCompactSupport (f i)) → HasCompactSupport (s.sup' hs f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      rcases hs with ⟨i, hi⟩
      simp at hi
  | @insert a s ha ih =>
      intro hs f hf
      by_cases hsn : s.Nonempty
      · rw [Finset.sup'_insert hsn]
        exact (hf a (Finset.mem_insert_self ..)).sup
          (ih hsn f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
        subst s
        simpa [insert_empty_eq, Finset.sup'_singleton] using hf a (by simp)

private theorem finite_sup_prime_support_subset_source {α X : Type*} [TopologicalSpace X]
    [DecidableEq α] (s : Finset α) :
    ∀ (hs : s.Nonempty) (f : α → X → ℝ),
      Function.support (s.sup' hs f) ⊆ ⋃ i : {i // i ∈ s}, tsupport (f i.val) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      rcases hs with ⟨i, hi⟩
      simp at hi
  | @insert a s ha ih =>
      intro hs f
      by_cases hsn : s.Nonempty
      · rw [Finset.sup'_insert hsn]
        intro z hz
        have hsup : Function.support (f a ⊔ s.sup' hsn f) ⊆
            Function.support (f a) ∪ Function.support (s.sup' hsn f) :=
          Function.support_sup (f a) (s.sup' hsn f)
        rcases hsup hz with hfa | hrest
        · exact Set.mem_iUnion.2 ⟨⟨a, Finset.mem_insert_self a s⟩,
            subset_tsupport (f := f a) hfa⟩
        · rcases Set.mem_iUnion.1 (ih hsn f hrest) with ⟨i, hzi⟩
          exact Set.mem_iUnion.2 ⟨⟨i.val, Finset.mem_insert_of_mem i.property⟩, hzi⟩
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
        subst s
        simpa [insert_empty_eq, Finset.sup'_singleton] using
          (subset_tsupport (f := f a))

private theorem finite_max_actual_obstacle_data {n N : ℕ} (R a t₁ : ℝ)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, N ≤ i →
      Continuous (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0) :
    ∀ j : ℕ,
      let ψmax : PParabolic.Space n × ℝ → ℝ :=
        (Finset.Icc N (N + j)).sup'
          ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
          (fun i => ψ i)
      Continuous ψmax ∧ HasCompactSupport ψmax ∧
        (∀ z, 0 ≤ ψmax z ∧ ψmax z ≤ a) ∧
        tsupport ψmax ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
  classical
  intro j
  let I : Finset ℕ := Finset.Icc N (N + j)
  let hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
  let ψmaxF : PParabolic.Space n × ℝ → ℝ := I.sup' hI (fun i => ψ i)
  have hcontF : Continuous ψmaxF := by
    change Continuous (I.sup' hI (fun i => ψ i))
    apply finite_sup_prime_continuous_source I hI (fun i => ψ i)
    intro i hi
    exact (hψ i (Finset.mem_Icc.mp hi).1).1
  have hcompactF : HasCompactSupport ψmaxF := by
    change HasCompactSupport (I.sup' hI (fun i => ψ i))
    apply finite_sup_prime_compact_support_source I hI (fun i => ψ i)
    intro i hi
    exact (hψ i (Finset.mem_Icc.mp hi).1).2.1
  have hboundsF : ∀ z, 0 ≤ ψmaxF z ∧ ψmaxF z ≤ a := by
    intro z
    have hN : N ∈ I := Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩
    change 0 ≤ (I.sup' hI (fun i => ψ i)) z ∧
      (I.sup' hI (fun i => ψ i)) z ≤ a
    rw [Finset.sup'_apply]
    constructor
    · exact ((hψ N (Nat.le_refl N)).2.2.1 z).1.trans
        (Finset.le_sup' (fun i => ψ i z) hN)
    · exact (Finset.sup'_le_iff hI (fun i => ψ i z)).2 fun i hi =>
        ((hψ i (Finset.mem_Icc.mp hi).1).2.2.1 z).2
  have hsupportFunction : Function.support ψmaxF ⊆
      ⋃ i : {i // i ∈ I}, tsupport (ψ i.val) := by
    change Function.support (I.sup' hI (fun i => ψ i)) ⊆ _
    exact finite_sup_prime_support_subset_source I hI (fun i => ψ i)
  have hcompactUnion : IsCompact (⋃ i : {i // i ∈ I}, tsupport (ψ i.val)) :=
    isCompact_iUnion fun i => (hψ i.val (Finset.mem_Icc.mp i.property).1).2.1
  have hclosed : IsClosed (⋃ i : {i // i ∈ I}, tsupport (ψ i.val)) :=
    hcompactUnion.isClosed
  have hsupportF : tsupport ψmaxF ⊆
      ⋃ i : {i // i ∈ I}, tsupport (ψ i.val) := by
    change closure (Function.support ψmaxF) ⊆ _
    exact closure_minimal hsupportFunction hclosed
  have hballtimeF : tsupport ψmaxF ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
    intro z hz
    rcases Set.mem_iUnion.mp (hsupportF hz) with ⟨i, hzi⟩
    exact (hψ i.val (Finset.mem_Icc.mp i.property).1).2.2.2 hzi
  have hEq : ψmaxF = (Finset.Icc N (N + j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
      (fun i => ψ i) := by
    rfl
  rw [hEq] at hcontF hcompactF hboundsF hballtimeF
  exact ⟨hcontF, hcompactF, hboundsF, hballtimeF⟩

theorem _root_.PParabolic.Boundary.Internal.Necessity.bounded_obstacle_local_height {n : ℕ} (p : PParabolic.Exponent)
    (Ω V : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (a : ℝ) (ha : 0 ≤ a) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ z ∈ Ω, 0 ≤ f z ∧ f z ≤ a)
    (hcontact : ∀ z ∈ V, f z = a) (z : PParabolic.Space n × ℝ) (hzΩ : z ∈ Ω) (hzV : z ∈ V) :
    PParabolic.boundedBalayage p Ω f a z = (a : EReal) := by
  classical
  have hconst := (PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p Ω hΩ a ha f hf).1
  have hrawupper (y : PParabolic.Space n × ℝ) : PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω f a y ≤ (a : EReal) := by
    unfold PParabolic.Obstacle.Comparison.boundedPointwiseReduction
    exact iInf_le_of_le ⟨fun _ => (a : EReal), hconst⟩ le_rfl
  have hrawlower (y : PParabolic.Space n × ℝ) (hyΩ : y ∈ Ω) (hyV : y ∈ V) :
      (a : EReal) ≤ PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω f a y := by
    unfold PParabolic.Obstacle.Comparison.boundedPointwiseReduction
    apply le_iInf
    intro v
    have h := (v.property.1.2 y hyΩ).2
    rw [hcontact y hyV] at h
    exact h
  have hnb : Ω ∩ V ∈ 𝓝 z := inter_mem (hΩ.mem_nhds hzΩ) (hV.mem_nhds hzV)
  obtain ⟨K,hK,hKclosed,hKsub⟩ := exists_mem_nhds_isClosed_subset hnb
  obtain ⟨r,hr,hrK⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z hK
  have hrΩ : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ⊆ Ω :=
    (closure_minimal hrK hKclosed).trans (fun y hy => (hKsub hy).1)
  have hrV : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ V := fun y hy => (hKsub (hrK hy)).2
  apply le_antisymm
  · unfold PParabolic.boundedBalayage PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
    apply iSup_le
    intro ρ
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    exact (iInf_le (fun y : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ.val => PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω f a y.val)
      ⟨z,PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z ρ.property.1⟩).trans (hrawupper z)
  · unfold PParabolic.boundedBalayage PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
    apply le_iSup_of_le ⟨r,hr,hrΩ⟩
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    apply le_iInf
    intro y
    exact hrawlower y.val (hrΩ (subset_closure y.property)) (hrV y.property)
theorem _root_.PParabolic.Boundary.Internal.Necessity.finite_max_potential_local_height {n : ℕ} (p : PParabolic.Exponent)
    (Ω V : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (a : ℝ) (ha : 0 ≤ a) (χ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hχ : ∀ i z, 0 ≤ χ i z ∧ χ i z ≤ a) (j : ℕ)
    (hcontact : ∀ z ∈ V, χ j z = a) (z : PParabolic.Space n × ℝ) (hzΩ : z ∈ Ω) (hzV : z ∈ V) :
    PParabolic.boundedBalayage p Ω
      ((Finset.Icc 0 j).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le j⟩⟩
        (fun i => χ i)) a z = (a : EReal) := by
  classical
  let I := Finset.Icc 0 j
  let hI : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le j⟩⟩
  let f : PParabolic.Space n × ℝ → ℝ := I.sup' hI (fun i => χ i)
  have hj : j ∈ I := Finset.mem_Icc.mpr ⟨Nat.zero_le j,le_rfl⟩
  have hf : ∀ y ∈ Ω, 0 ≤ f y ∧ f y ≤ a := by
    intro y _
    change 0 ≤ (I.sup' hI (fun i => χ i)) y ∧ (I.sup' hI (fun i => χ i)) y ≤ a
    rw [Finset.sup'_apply]
    constructor
    · exact (hχ j y).1.trans (Finset.le_sup' (fun i => χ i y) hj)
    · apply Finset.sup'_le
      intro i _
      exact (hχ i y).2
  have hfv : ∀ y ∈ V, f y = a := by
    intro y hy
    apply le_antisymm
    · change (I.sup' hI (fun i => χ i)) y ≤ a
      rw [Finset.sup'_apply]
      apply Finset.sup'_le
      intro i _
      exact (hχ i y).2
    · change a ≤ (I.sup' hI (fun i => χ i)) y
      rw [Finset.sup'_apply, ← hcontact y hy]
      exact Finset.le_sup' (fun i => χ i y) hj
  exact PParabolic.Boundary.Internal.Necessity.bounded_obstacle_local_height p Ω V hΩ hV a ha f hf hfv z hzΩ hzV
private theorem past_canonical_point_below {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (s : Set (PParabolic.Space n × ℝ)) (hs : IsOpen s) (hz : z ∈ s)
    (c : ℝ)
    (hcan : (u z : EReal) = PParabolic.pastEssLiminf Set.univ u
      ⟨z, Set.mem_univ _⟩) (hlt : u z < c) :
    ∃ y ∈ s, y.2 < z.2 ∧ u y < c := by
  classical
  by_contra hnone
  push Not at hnone
  let S := s ∩ {y : PParabolic.Space n × ℝ | y.2 < z.2}
  have hS : IsOpen S := hs.inter (isOpen_lt continuous_snd continuous_const)
  have hfloor : ∀ᵐ y ∂((volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ))).restrict S),
      (c : EReal) ≤ (u y : EReal) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
    exact EReal.coe_le_coe_iff.mpr (hnone y hy.1 hy.2)
  have hi : (c : EReal) ≤ essInf (fun y => (u y : EReal))
      ((volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ))).restrict S) :=
    le_essInf_of_ae_le _ hfloor
  have hle : essInf (fun y => (u y : EReal))
      ((volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ))).restrict S) ≤
      PParabolic.pastEssLiminf Set.univ u ⟨z, Set.mem_univ _⟩ := by
    unfold PParabolic.pastEssLiminf
    exact le_iSup_of_le s (le_iSup_of_le (hs.mem_nhds hz) le_rfl)
  have : (c : EReal) ≤ (u z : EReal) := (hi.trans hle).trans_eq hcan.symm
  exact (not_le_of_gt hlt) (EReal.coe_le_coe_iff.mp this)
/-- A past canonical bound and complementary contact yield interior points approaching the base point. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.past_canonical_interior_sequence {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (Theta V : Set (PParabolic.Space n × ℝ))
    (hV : IsOpen V) (hzV : z ∈ V) (h : ℝ) (hh : 0 < h)
    (hcan : (u z : EReal) = PParabolic.pastEssLiminf Set.univ u
      ⟨z, Set.mem_univ _⟩) (hsmall : u z ≤ h/4)
    (hcontact : ∀ y ∈ V, y.2 < z.2 → y ∉ Theta → u y = h) :
    ∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 z) ∧
      ∀ k, x k ∈ Theta ∧ (x k).2 < z.2 ∧ u (x k) < h/2 := by
  classical
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hex (k : ℕ) : ∃ y ∈ Metric.ball z (δ k) ∩ V,
      y.2 < z.2 ∧ u y < h/2 := by
    apply Wiener.Necessity.past_canonical_point_below u z _ (Metric.isOpen_ball.inter hV)
      ⟨Metric.mem_ball_self (hδ k), hzV⟩ (h/2) hcan
    linarith
  choose x hx using hex
  refine ⟨x, ?_, ?_⟩
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 ((tendsto_order.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto δ atTop (𝓝 0))).2 ε hε)
    refine ⟨K, ?_⟩
    intro k hk
    exact (Metric.mem_ball.mp (hx k).1.1).trans (hK k hk)
  · intro k
    have hk := hx k
    refine ⟨?_,hk.2.1,hk.2.2⟩
    by_contra hnot
    have he := hcontact (x k) hk.1.2 hk.2.1 hnot
    linarith [hk.2.2]

/-- If `u z` equals the past essential lower limit of `u` over the open set `Q` and `u z < c`, then every open
neighbourhood of `z` contains a point of `Q` at an earlier time where `u < c`. This is the point step of Step 3
in the proof of `prop:necessity` on a bounded reference set. -/
private theorem past_canonical_point_below_on {n : ℕ} (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (u : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (hzQ : z ∈ Q) (s : Set (PParabolic.Space n × ℝ)) (hs : IsOpen s) (hz : z ∈ s)
    (c : ℝ)
    (hcan : (u z : EReal) = PParabolic.pastEssLiminf Q u ⟨z, hzQ⟩) (hlt : u z < c) :
    ∃ y ∈ s ∩ Q, y.2 < z.2 ∧ u y < c := by
  classical
  by_contra hnone
  push Not at hnone
  let S := s ∩ {y : PParabolic.Space n × ℝ | y.2 < z.2}
  have hS : IsOpen S := hs.inter (isOpen_lt continuous_snd continuous_const)
  have hfloor : ∀ᵐ y ∂((volume.restrict Q).restrict S),
      (c : EReal) ≤ (u y : EReal) := by
    rw [Measure.restrict_restrict hS.measurableSet]
    filter_upwards [ae_restrict_mem (hS.measurableSet.inter hQ.measurableSet)] with y hy
    exact EReal.coe_le_coe_iff.mpr (hnone y ⟨hy.1.1, hy.2⟩ hy.1.2)
  have hi : (c : EReal) ≤ essInf (fun y => (u y : EReal)) ((volume.restrict Q).restrict S) :=
    le_essInf_of_ae_le _ hfloor
  have hle : essInf (fun y => (u y : EReal)) ((volume.restrict Q).restrict S) ≤
      PParabolic.pastEssLiminf Q u ⟨z, hzQ⟩ := by
    unfold PParabolic.pastEssLiminf
    exact le_iSup_of_le s (le_iSup_of_le (hs.mem_nhds hz) le_rfl)
  have : (c : EReal) ≤ (u z : EReal) := (hi.trans hle).trans_eq hcan.symm
  exact (not_le_of_gt hlt) (EReal.coe_le_coe_iff.mp this)

/-- If `u z` equals the past essential lower limit of `u` over the open set `Q`, `u z ≤ h / 4`,
and `u = h` at the earlier points of `V ∩ Q` outside `Theta`, then a sequence of points of
`Theta ∩ Q` at earlier times converges to `z` with `u < h / 2` along it. Step 3 of the proof of
`prop:necessity` on a bounded reference set. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.past_canonical_interior_sequence_on {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (u : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (hzQ : z ∈ Q) (Theta V : Set (PParabolic.Space n × ℝ))
    (hV : IsOpen V) (hzV : z ∈ V) (h : ℝ) (hh : 0 < h)
    (hcan : (u z : EReal) = PParabolic.pastEssLiminf Q u ⟨z, hzQ⟩) (hsmall : u z ≤ h/4)
    (hcontact : ∀ y ∈ V ∩ Q, y.2 < z.2 → y ∉ Theta → u y = h) :
    ∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 z) ∧
      ∀ k, x k ∈ Theta ∧ x k ∈ Q ∧ (x k).2 < z.2 ∧ u (x k) < h/2 := by
  classical
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by
    dsimp [δ]
    positivity
  have hbelow : u z < h / 2 := by linarith only [hsmall, hh]
  have hex (k : ℕ) : ∃ y ∈ (Metric.ball z (δ k) ∩ V) ∩ Q,
      y.2 < z.2 ∧ u y < h / 2 :=
    past_canonical_point_below_on Q hQ u z hzQ _ (Metric.isOpen_ball.inter hV)
      ⟨Metric.mem_ball_self (hδ k), hzV⟩ (h / 2) hcan hbelow
  choose x hx using hex
  refine ⟨x, ?_, ?_⟩
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ((tendsto_order.mp hδzero).2 ε hε)
    refine ⟨K, ?_⟩
    intro k hk
    exact (Metric.mem_ball.mp (hx k).1.1.1).trans (hK k hk)
  · intro k
    obtain ⟨⟨⟨_, hxV⟩, hxQ⟩, hxt, hxu⟩ := hx k
    refine ⟨?_, hxQ, hxt, hxu⟩
    by_contra hxTheta
    have hxeq := hcontact (x k) ⟨hxV, hxQ⟩ hxt hxTheta
    linarith only [hxeq, hxu, hh]

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- The finite maximum of the source obstacles reaches height on the local complement. -/
private theorem actual_step2_local_complement {n : ℕ} (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (Theta : Set (PParabolic.Space n × ℝ)) (R0 R b : ℝ) (hR : 0 < R)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (χ U : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hχbound : ∀ i, N ≤ i → ∀ z, 0 ≤ χ i z ∧ χ i z ≤ h)
    (hcover : ∀ i, N ≤ i → ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      Thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ⊆ V ∧
      ∀ z ∈ V, χ i z = h)
    (hupper : ∀ j z, U j z ≤ h)
    (hlocal : let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
      (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
      let H : ℕ → ℝ := fun i => (i:ℝ)+1
      let Lref : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b (H i)+3+(i:ℝ)
      ∀ i j z, z ∈ PParabolic.euclideanBall (Lref i) ×ˢ Iio (H i) →
        U j z = if z.2 ≤ b then 0 else
          (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (Lref i) b) (f j) h z).toReal)
    (z : PParabolic.Space n × ℝ) (hz : z ∉ Theta) (hx : PParabolic.spatialLength z.1 ≤ R0)
    (ht : -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2) (htb : b < z.2) (ht0 : z.2 < 0) :
    (⨆ j : ℕ, (U j z : EReal)) = (h : EReal) := by
  classical
  let H : ℕ → ℝ := fun i => (i:ℝ)+1
  let Lref : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b (H i)+3+(i:ℝ)
  obtain ⟨i,hi,hE⟩ := PParabolic.Boundary.Internal.Necessity.necessity_complement_dyadic_tail_cover Theta R0 N z hz hx ht ht0
  let j := i-N
  have hidx : N+j = i := Nat.add_sub_of_le hi
  obtain ⟨V,hV,hEV,hχV⟩ := hcover i hi
  have hzV : z ∈ V := hEV hE
  obtain ⟨k,hk⟩ := exists_nat_gt (max (PParabolic.spatialLength z.1) z.2)
  have hH : b < H k := by dsimp [H]; have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R h b (H k) hh.le hH.le
  have hxL : z.1 ∈ PParabolic.euclideanBall (Lref k) := by
    change PParabolic.spatialLength z.1 < Lref k
    have hkx := (le_max_left (PParabolic.spatialLength z.1) z.2).trans_lt hk
    dsimp [Lref]
    linarith
  have htH : z.2 < H k := by
    have hkt := (le_max_right (PParabolic.spatialLength z.1) z.2).trans_lt hk
    dsimp [H]
    linarith
  have hzQ : z ∈ PParabolic.euclideanBall (Lref k) ×ˢ Iio (H k) := ⟨hxL,htH⟩
  have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (Lref k) b := ⟨hxL,htb⟩
  have hΩ : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) (Lref k) b) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) (Lref k)).prod isOpen_Ioi
  let χshift : ℕ → PParabolic.Space n × ℝ → ℝ := fun k => χ (N+k)
  have hshift : ∀ k z, 0 ≤ χshift k z ∧ χshift k z ≤ h :=
    fun k z => hχbound (N+k) (Nat.le_add_right N k) z
  have hχV' : ∀ y ∈ V, χshift j y = h := by simpa only [χshift,hidx] using hχV
  have hbal := PParabolic.Boundary.Internal.Necessity.finite_max_potential_local_height p (PParabolic.Analysis.Comparison.continuationCylinder (Lref k) b) V hΩ hV h hh.le χshift hshift j hχV' z hzΩ hzV
  have hf : (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i) =
      (Finset.Icc 0 j).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le j⟩⟩ (fun i => χshift i) :=
    PParabolic.Boundary.Internal.Necessity.finite_max_tail_shift N j χ
  have hU : U j z = h := by
    rw [hlocal k j z hzQ, if_neg (not_le_of_gt htb)]
    dsimp only
    rw [hf, hbal]
    exact EReal.toReal_coe h
  apply le_antisymm
  · exact iSup_le fun j => EReal.coe_le_coe_iff.mpr (hupper j z)
  · apply le_iSup_of_le j
    exact EReal.coe_le_coe_iff.mpr hU.ge
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_intro_regular_small_interior_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ m : ℕ, N ≤ m → Outcome G O ψ θ m) ∧
      ∃ (Usrc : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
        (∀ m, Usrc m (0,0) < h/4) ∧
        (∀ m, let I := Finset.Icc N m.val
          let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
          let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
          ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
            tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂+1)+3
              ∀ z, z.2 ≤ H → Usrc m z =
                (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
        ∃ (R : ℝ) (Ustep : ℕ → PParabolic.Space n × ℝ → ℝ),
          0 < R ∧
          (∀ i, N ≤ i → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
            tsupport (θ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             Ustep j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) ∧
          (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             U' j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) → U' = Ustep) ∧
          (∀ j z, 0 ≤ Ustep j z ∧ Ustep j z ≤ h) ∧
          (∀ j z, Ustep j z ≤ Ustep (j+1) z) ∧
          (∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0)) ∧
          let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
          let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
          PParabolic.IsSuperparabolic p.val Set.univ W ∧ (∀ z, (u z : EReal) = W z) ∧ W (0,0) ≤ (h/4 : ℝ) ∧
          W (0,0) = PParabolic.pastEssLiminf Set.univ u ⟨(0,0),Set.mem_univ _⟩ ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ R₀ → -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2 → -6 < z.2 → z.2 < 0 → z ∉ T.theta → W z = (h:EReal)) ∧
          ∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            ∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ u (x k) < h/2 := by
  classical
  dsimp only
  obtain ⟨A,hA,C,hC,hmain⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_small_tail_fixed_family hn p
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout⟩ :=
    hmain T hTL hTC a R₀ ha hR₀ hω
  have hex (m : {m : ℕ // N ≤ m}) : ∃ u : PParabolic.Space n × ℝ → ℝ,
      u (0,0) < (a/A)/4 ∧ u (0,0) ≤ C * ∑ j ∈ Finset.Icc N m.val, q j ∧
      let I := Finset.Icc N m.val
      let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
      let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
      ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
        tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂+1)+3
          ∀ z, z.2 ≤ H → u z =
            (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
              (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
    obtain ⟨R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,V,u,hV,hzero,hpin,hupper,heq,hpower,hmax,hsmall⟩ := hout m.val m.property
    exact ⟨u,hsmall,hupper.trans_eq heq,R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,fun H z hz => (hpin H z hz).2⟩
  choose Usrc hU using hex
  have hcover : ∀ j, N ≤ j →
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
      (∀ z, 0 ≤ max (ψ j z) (θ j z) ∧ max (ψ j z) (θ j z) ≤ a/A) ∧
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) ⊆ V ∧
        ∀ z ∈ V, max (ψ j z) (θ j z) = a/A := by
    intro j hj
    have hs := hsite j hj
    dsimp only at hs
    obtain ⟨hgeo,hψ,hθ,_⟩ := hs
    obtain ⟨_hψc,_hψk,_hψs,hψb,Vψ,hVψ,hF,hψv⟩ := hψ
    obtain ⟨_hθc,_hθk,_hθs,hθb,Vθ,hVθ,hK,hθv⟩ := hθ
    refine ⟨_hψc,_hψk,_hθc,_hθk,?_,Vψ ∪ Vθ,hVψ.union hVθ,?_,?_⟩
    · intro z
      exact ⟨le_max_of_le_left (hψb z).1, max_le (hψb z).2 (hθb z).2⟩
    · intro z hz
      by_cases hzcore : PParabolic.spatialLength z.1 ≤ PParabolic.intrinsicRadius p.val j (q j) (hq j)
      · exact Or.inr (hK ⟨hz,hzcore⟩)
      · exact Or.inl (hF ⟨hz,le_of_not_ge hzcore⟩)
    · intro z hz
      rcases hz with hz | hz
      · have hp : ψ j z = a/A := hψv hz
        rw [hp, max_eq_left (hθb z).2]
      · have ht : θ j z = a/A := hθv hz
        rw [ht, max_eq_right (hψb z).2]
  have hsmall : ∀ m, Usrc m (0,0) < (a/A)/4 := fun m => (hU m).1
  have hpin : ∀ m, let I := Finset.Icc N m.val
      let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
      let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
      ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
        tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂+1)+3
          ∀ z, z.2 ≤ H → Usrc m z =
            (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
              (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := fun m => (hU m).2.2
  let h : ℝ := a/A
  have hh : 0 < h := div_pos ha (by linarith)
  obtain ⟨R,hR,hband⟩ := hsupport
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
  have hχbound : ∀ i, N ≤ i → ∀ z, 0 ≤ χ i z ∧ χ i z ≤ h := by
    intro i hi z
    exact (hcover i hi).2.2.2.2.1 z
  have hχdata : ∀ i, N ≤ i → Continuous (χ i) ∧ HasCompactSupport (χ i) ∧
      (∀ z, 0 ≤ χ i z ∧ χ i z ≤ h) ∧
      tsupport (χ i) ⊆ PParabolic.euclideanBall R ×ˢ Icc (-5) 0 := by
    intro i hi
    have hd := hcover i hi
    have hs := hband i hi
    have hcs : HasCompactSupport (χ i) := hd.2.1.sup hd.2.2.2.1
    have hsup : tsupport (χ i) ⊆ tsupport (ψ i) ∪ tsupport (θ i) := by
      change closure (Function.support (fun z => max (ψ i z) (θ i z))) ⊆ _
      simpa only [tsupport, closure_union, Pi.sup_apply] using closure_mono (Function.support_sup (ψ i) (θ i))
    refine ⟨hd.1.continuous.max hd.2.2.1.continuous,hcs,hχbound i hi,?_⟩
    intro z hz
    rcases hsup hz with hz | hz
    · have hz' := hs.1 hz
      exact ⟨hz'.1,hz'.2.1.le,hz'.2.2.le⟩
    · have hz' := hs.2 hz
      exact ⟨hz'.1,hz'.2.1.le,hz'.2.2.le⟩
  have h2 := (PParabolic.Boundary.Internal.Necessity.necessity_intro_step2_same_obstacles_source hn p.val (Or.inr p.property) N h hh.le χ hχbound).1
    p.property R (-6) (-5) hR (by norm_num) (by norm_num)
    (fun i hi => ⟨(hχdata i hi).1,(hχdata i hi).2.1,(hχdata i hi).2.2.2⟩)
  dsimp only at h2
  obtain ⟨Ustep,hlocal,hunique,hbound,hmono,hsuper,hlow,hupp,hreal,hindex,hindexreal⟩ := h2
  have hfiniteData := Wiener.Necessity.finite_max_actual_obstacle_data R h (-5) χ hχdata
  have heqOrigin : ∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0) := by
    intro j
    let m : {m : ℕ // N ≤ m} := ⟨N+j,Nat.le_add_right N j⟩
    let I := Finset.Icc N m.val
    have hI : I.Nonempty := ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,m.property⟩⟩
    let f : PParabolic.Space n × ℝ → ℝ := I.sup' hI ψ
    let g : PParabolic.Space n × ℝ → ℝ := I.sup' hI θ
    let F : PParabolic.Space n × ℝ → ℝ := I.sup' hI χ
    have hfg : max f g = F := PParabolic.Boundary.Internal.Necessity.restoration_paired_max_identity I hI ψ θ
    have hfd := hfiniteData j
    dsimp only at hfd
    have hFcont : Continuous F := hfd.1
    have hFcompact : HasCompactSupport F := hfd.2.1
    have hFbound : ∀ z, 0 ≤ F z ∧ F z ≤ h := hfd.2.2.1
    have hFuniform : tsupport F ⊆ PParabolic.euclideanBall R ×ˢ Icc (-5) 0 := hfd.2.2.2
    obtain ⟨Rm,b,t₁,t₂,hRm,hbt,htt,htneg,hf,hg,hsource⟩ := hpin m
    change tsupport (if hI' : I.Nonempty then I.sup' hI' ψ else 0) ⊆ _ at hf
    change tsupport (if hI' : I.Nonempty then I.sup' hI' θ else 0) ⊆ _ at hg
    rw [dif_pos hI] at hf hg
    change tsupport f ⊆ _ at hf
    change tsupport g ⊆ _ at hg
    have hR1 : 0 < 3*Rm := by linarith
    have hband1 : tsupport F ⊆ PParabolic.euclideanBall (3*Rm) ×ˢ Icc t₁ t₂ := by
      rw [← hfg]
      have hs : tsupport (max f g) ⊆ tsupport f ∪ tsupport g := by
        change closure (Function.support (fun z => max (f z) (g z))) ⊆ _
        simpa only [tsupport, closure_union, Pi.sup_apply] using closure_mono (Function.support_sup f g)
      exact hs.trans (union_subset hf hg)
    have hband2 : tsupport F ⊆ PParabolic.euclideanBall R ×ˢ Icc (-5) (max t₂ (-4)) := by
      intro z hz
      have h₁ := hband1 hz
      have h₂ := hFuniform hz
      exact ⟨h₂.1,h₂.2.1,h₁.2.2.trans (le_max_left _ _)⟩
    have htupper : max t₂ (-4) < 0 := max_lt htneg (by norm_num)
    have hss : (-5:ℝ) ≤ max t₂ (-4) := (by norm_num : (-5:ℝ) ≤ -4).trans (le_max_right _ _)
    have hsource' : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*Rm) h b (max H t₂+1)+3
      ∀ z, z.2 ≤ H → Usrc m z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) F (x,z.2)).toReal) z.1 := by
      have hs' := hsource
      change ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*Rm) h b (max H t₂+1)+3
        ∀ z, z.2 ≤ H → Usrc m z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (if hI' : I.Nonempty then I.sup' hI' ψ else 0)
              (if hI' : I.Nonempty then I.sup' hI' θ else 0)) (x,z.2)).toReal) z.1 at hs'
      simp only [dif_pos hI] at hs'
      change ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*Rm) h b (max H t₂+1)+3
        ∀ z, z.2 ≤ H → Usrc m z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1 at hs'
      simpa only [hfg] using hs' 
    let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) 1+3
    have hlocal' : ∀ z ∈ PParabolic.euclideanBall L₂ ×ˢ Iio (1:ℝ), Ustep j z =
        if z.2 ≤ (-6:ℝ) then 0 else (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ (-6)) F h z).toReal := by
      intro z hz
      have hlocal0 := hlocal 0 j
      simp only [Nat.cast_zero,zero_add,add_zero] at hlocal0
      simpa only [L₂,m,I,F] using hlocal0 z hz 
    have hcmp := PParabolic.Boundary.Internal.Necessity.source_finite_potential_eq_step2_at_origin hn p (3*Rm) R h b (-6) t₁ t₂ (-5) (max t₂ (-4))
      hR1 hR hbt (by norm_num) htt hss htneg htupper F (Usrc m) (Ustep j) hFcont hFcompact hFbound hband1 hband2 hsource' hlocal'
    exact hcmp.symm
  let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
  let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
  have hcoe (z : PParabolic.Space n × ℝ) : (u z : EReal) = W z :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top h) (hupp z))
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hlow z)))
  have hsuperu : PParabolic.IsSuperparabolic p.val Set.univ (fun z => (u z : EReal)) := by
    have heq : (fun z => (u z : EReal)) = W := funext hcoe
    rw [heq]
    exact hsuper
  have hbounded : ∃ M : ℝ, ∀ z ∈ (Set.univ : Set (PParabolic.Space n × ℝ)), |u z| ≤ M := by
    refine ⟨h,?_⟩
    intro z _
    have hlo : 0 ≤ u z := EReal.coe_le_coe_iff.mp (by rw [hcoe]; exact hlow z)
    have hhi : u z ≤ h := EReal.coe_le_coe_iff.mp (by rw [hcoe]; exact hupp z)
    simpa only [abs_of_nonneg hlo] using hhi
  have hcan := PParabolic.Boundary.Internal.Necessity.bounded_superparabolic_past_representative_display hn p.val (Or.inr p.property)
    Set.univ isOpen_univ u hsuperu hbounded ((0 : PParabolic.Space n), (0 : ℝ)) (Set.mem_univ _)
  have hsmallE : W (0,0) ≤ (h/4 : ℝ) := by
    apply iSup_le
    intro j
    apply EReal.coe_le_coe_iff.mpr
    rw [heqOrigin]
    exact (hsmall ⟨N+j,Nat.le_add_right N j⟩).le
  have hsmallU : u (0,0) ≤ h/4 := EReal.coe_le_coe_iff.mp (by rw [hcoe]; exact hsmallE)
  have hcover' : ∀ i, N ≤ i → ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ⊆ V ∧ ∀ z ∈ V, χ i z = h := by
    intro i hi
    obtain ⟨V,hV,hE,hχV⟩ := (hcover i hi).2.2.2.2.2
    refine ⟨V,hV,?_,hχV⟩
    intro z hz
    apply hE
    have hx : z.1 ∈ closure (PParabolic.euclideanBall R₀) := by
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀]
      exact hz.2.1
    exact ⟨hz.1,hx,by simpa [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime] using hz.2.2⟩
  have hcontact (z : PParabolic.Space n × ℝ) (hx : PParabolic.spatialLength z.1 ≤ R₀)
      (ht : -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2) (htb : -6 < z.2) (ht0 : z.2 < 0)
      (hout : z ∉ T.theta) : W z = (h : EReal) :=
    Wiener.Necessity.actual_step2_local_complement p.val p.property T.theta R₀ R (-6) hR N h hh χ Ustep
      hχbound hcover' (fun j z => (hbound j z).2) hlocal z hout hx ht htb ht0
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R₀ ×ˢ Ioi (max (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)))
  have hV : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall R₀).prod isOpen_Ioi
  have hzV : ((0 : PParabolic.Space n),(0 : ℝ)) ∈ V := by
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R₀
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR₀
    · have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
      change max (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) < (0:ℝ)
      exact max_lt (by norm_num) (by linarith)
  have hcontactReal (z : PParabolic.Space n × ℝ) (hz : z ∈ V) (ht : z.2 < 0) (hout : z ∉ T.theta) : u z = h := by
    apply EReal.coe_injective
    have ht1 := (le_max_right (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))).trans_lt hz.2
    have ht2 := (le_max_left (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))).trans_lt hz.2
    rw [hcoe, hcontact z (le_of_lt hz.1) ht1 ht2 ht hout]
  have hseq := PParabolic.Boundary.Internal.Necessity.past_canonical_interior_sequence u ((0 : PParabolic.Space n), (0 : ℝ)) T.theta V hV hzV h hh
    hcan hsmallU hcontactReal
  refine ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,⟨R,hR,hband⟩,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,hsuper,hcoe,hsmallE,(hcoe _).symm.trans hcan,?_,hseq⟩
  intro z hx ht htb ht0 houtside
  exact hcontact z hx ht htb ht0 houtside
end Wiener.Necessity
