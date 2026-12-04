/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.UpperMainCompactComparison
public import PParabolic.Boundary.Necessity.RemainderWaitingFinal
public import PParabolic.Boundary.Necessity.UpperMainRestoreCores
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
/-- A finite family of strict upper bounds admits a positive total excess
as small as prescribed. -/
private theorem finite_strict_increment_sum (I : Finset ℕ) (w : ℕ → ℝ) (a ε : ℝ)
    (hε : 0 < ε) (hw : ∀ j ∈ I, 0 ≤ w j ∧ w j < a) :
    ∃ b : ℕ → ℝ, (∀ j ∈ I, 0 < b j ∧ w j < b j ∧ b j < a) ∧
      ∑ j ∈ I, b j ≤ (∑ j ∈ I, w j) + ε := by
  classical
  let δ : ℝ := ε / ((I.card : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b : ℕ → ℝ := fun j => w j + min δ ((a - w j) / 2)
  refine ⟨b, ?_, ?_⟩
  · intro j hj
    have hgap : 0 < (a - w j) / 2 := by linarith [(hw j hj).2]
    have hmin : 0 < min δ ((a - w j) / 2) := lt_min hδ hgap
    have hbound := min_le_right δ ((a - w j) / 2)
    dsimp [b]
    constructor
    · linarith [(hw j hj).1]
    constructor <;> linarith [(hw j hj).2]
  · have hpoint : ∀ j ∈ I, b j ≤ w j + δ := by
      intro j _
      dsimp [b]
      linarith [min_le_left δ ((a - w j) / 2)]
    calc
      ∑ j ∈ I, b j ≤ ∑ j ∈ I, (w j + δ) := Finset.sum_le_sum hpoint
      _ = (∑ j ∈ I, w j) + (I.card : ℝ) * δ := by simp [Finset.sum_add_distrib]
      _ ≤ (∑ j ∈ I, w j) + ε := by
        have hd : 0 < (I.card : ℝ) + 1 := by positivity
        have hc : 0 ≤ (I.card : ℝ) := by positivity
        have h : (I.card : ℝ) * δ ≤ ε := by
          dsimp [δ]
          rw [← mul_div_assoc, div_le_iff₀ hd]
          nlinarith
        linarith
/-- Selection of the increments in the nonsaturated finite tail. -/
private theorem upper_main_select_increments {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (I : Finset ℕ) (hsmall : ∀ j ∈ I,
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ → ℝ, (∀ j ∈ I, 0 < b j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < b j ∧ b j < a) ∧
      ∑ j ∈ I, b j ≤ (∑ j ∈ I,
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j) + ε := by
  apply finite_strict_increment_sum I _ a ε hε
  intro j hj
  constructor
  · let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j
    have hbounded : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      intro x hx
      rcases hx with hx | hx
      · exact hx.2.2.1
      · have : x = 0 := Set.mem_singleton_iff.mp hx
        linarith
    change 0 ≤ sSup (S ∪ {0})
    exact le_csSup hbounded (Or.inr (Set.mem_singleton 0))
  · exact hsmall j hj
/-- Finite restoration estimates, for the original finite source data. -/
private theorem upper_main_finite_restoration_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    (∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a) →
    ∀ η : ℝ, 0 < η →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (R b t₁ t₂ : ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (if hI : I.Nonempty then I.sup' hI ψ else 0)
              (if hI : I.Nonempty then I.sup' hI θ else 0)) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + C*η ∧
      ∀ (hK : IsCompact (⋃ j ∈ I, E j))
        (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
          (div_pos ha (lt_trans zero_lt_one hA))),
        F.potential 0 (0,0) ≤ U (0,0) ∧
        ∀ z ∈ ⋃ j ∈ I, E j, ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
          EqOn U (fun _ => a/A) W := by
  classical
  let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
  have hrest := PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_source hn p hW
  dsimp only at hrest
  obtain ⟨A,hA,C,hC,hmain⟩ := hrest
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ N m hN hm hsmall η hη
  dsimp only
  let I := Finset.Icc N m
  have hI : I.Nonempty := ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  have hj (j : ℕ) (hj : j ∈ I) : 1 ≤ j := hN.trans (Finset.mem_Icc.mp hj).1
  obtain ⟨q,hq,hsum⟩ := upper_main_select_increments hn p.val p.property T a ha I hsmall η hη
  have hresult := hmain T hTL hTC a R₀ ha hR₀ I hj q
    (fun j hj => (hq j hj).1) (fun j hj => (hq j hj).2.2) (fun j hj => (hq j hj).2.1)
  obtain ⟨G,O,ψ,θ,hG,hO,hsite,R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpow,hmax⟩ := hresult
  have hI' : (Finset.Icc N m).Nonempty := hI
  simp only [dif_pos hI] at hfs hgs hpin
  refine ⟨ψ,θ,R,b,t₁,t₂,U,hR,hbt,htt,ht0,?_,?_,?_⟩
  · intro H z hz
    simpa only [dif_pos hI'] using (hpin H z hz).2
  · rw [hsumeq] at hbound
    have hb := hbound.trans (mul_le_mul_of_nonneg_left hsum hC.le)
    simpa only [mul_add] using hb
  · intro hK F
    have hboundψ : ∀ j ∈ I, ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a/A := by
      intro j hj'
      exact (hsite j hj').2.1.2.2.2.1
    have hboundθ : ∀ j ∈ I, ∀ z, 0 ≤ θ j z ∧ θ j z ≤ a/A := by
      intro j hj'
      exact (hsite j hj').2.2.1.2.2.2.1
    have hnear : ∀ j ∈ I, ∀ z ∈ T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)),
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
        (EqOn (ψ j) (fun _ => a/A) V ∨ EqOn (θ j) (fun _ => a/A) V) := by
      intro j hj' z hz
      have hs := hsite j hj'
      obtain ⟨V,hV,hFV,hψV⟩ := hs.2.1.2.2.2.2
      obtain ⟨W,hW,hKW,hθW⟩ := hs.2.2.1.2.2.2.2.1
      by_cases hv : z ∈ V
      · exact ⟨V,hV,hv,Or.inl hψV⟩
      · have hw : z ∈ W := by
          apply hKW
          refine ⟨hz, ?_⟩
          change PParabolic.spatialLength z.1 ≤ _
          by_contra hlt
          apply hv
          apply hFV
          refine ⟨hz, ?_⟩
          change _ ≤ PParabolic.spatialLength z.1
          exact le_of_not_ge hlt
        exact ⟨W,hW,hw,Or.inr hθW⟩
    have hKend : ∀ z ∈ ⋃ j ∈ I, T.thetaᶜ ∩
        (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)), z.2 < 0 := by
      intro z hz
      simp only [mem_iUnion] at hz
      obtain ⟨j,hj',hz⟩ := hz
      have ht : 0 < PParabolic.intrinsicTime j := by dsimp [PParabolic.intrinsicTime]; positivity
      linarith [hz.2.2.2]
    have hpinU : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (I.sup' hI ψ) (I.sup' hI θ)) (x,z.2)).toReal) z.1) := by
      intro H
      dsimp only
      intro z hz
      exact (hpin H z hz).2
    have hh : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
    have hc := PParabolic.Boundary.Internal.Necessity.paired_obstacle_majorant_comparison hn p I hI (a/A) hh
      (fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)))
      hK F hKend R b t₁ t₂ (hR₀.trans hR) hbt htt ht0 ψ θ U hboundψ hboundθ hnear hfs hgs hpinU
    exact hc
/-- Degenerate cumulative upper estimate for every finite source window. -/
theorem _root_.PParabolic.wholeSpacePotential_le_cumulative {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ hK : IsCompact (⋃ j ∈ I, E j),
      Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
        (div_pos ha (lt_trans zero_lt_one hA))) ∧
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
        (div_pos ha (lt_trans zero_lt_one hA)),
      F.potential 0 (0,0) ≤ min (a/A)
        (C * ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) := by
  classical
  have hfinite := Wiener.Necessity.upper_main_finite_restoration_source hn p
  dsimp only at hfinite
  obtain ⟨A,hA,C,hC,hmain⟩ := hfinite
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left C 1)
  refine ⟨A,hA,C',hC',?_⟩
  intro T hTL hTC a R₀ ha hR₀ N m hN hm
  dsimp only
  let I := Finset.Icc N m
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
    (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
  have hcompact (j : ℕ) : IsCompact (E j) := by
    have hbox : IsCompact (closure (PParabolic.euclideanBall (n := n) R₀) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) :=
      (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n R₀).prod isCompact_Icc
    have hclosed : IsClosed (E j) := T.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)
    exact hbox.of_isClosed_subset hclosed inter_subset_right
  have hK : IsCompact (⋃ j ∈ I, E j) := I.isCompact_biUnion (fun j _ => hcompact j)
  have hh : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
  refine ⟨hK,PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn p _ _ hK hh,?_⟩
  intro F
  let w : ℕ → ℝ := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha
  have hw (j : ℕ) : 0 ≤ w j ∧ w j ≤ a := by
    let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p.val (Or.inr p.property) T a ha j
    have hB : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · have : x = 0 := Set.mem_singleton_iff.mp hx
        linarith
    constructor
    · change 0 ≤ sSup (S ∪ {0})
      exact le_csSup hB (Or.inr (Set.mem_singleton 0))
    · change sSup (S ∪ {0}) ≤ a
      apply csSup_le (s := S ∪ {0}) ⟨0,Or.inr (Set.mem_singleton 0)⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · have : x = 0 := Set.mem_singleton_iff.mp hx
        linarith
  have hsum0 : 0 ≤ ∑ j ∈ I, w j := Finset.sum_nonneg (fun j _ => (hw j).1)
  have hCbig : 1 ≤ C' := le_max_right C 1
  have hCC : C ≤ C' := le_max_left C 1
  have hheight := (F.potential_bounds 0 (0,0)).2
  apply le_min hheight
  by_cases hsat : ∃ j ∈ I, w j = a
  · obtain ⟨j,hj,hja⟩ := hsat
    have hsum : a ≤ ∑ i ∈ I, w i := by
      rw [← hja]
      exact Finset.single_le_sum (fun i _ => (hw i).1) hj
    have hheighta : a/A ≤ a := by
      apply (div_le_iff₀ (lt_trans zero_lt_one hA)).2
      nlinarith
    have hmul : (∑ i ∈ I, w i) ≤ C' * (∑ i ∈ I, w i) := by nlinarith
    exact hheight.trans (hheighta.trans (hsum.trans hmul))
  · have hsmall : ∀ j ∈ I, w j < a := by
      intro j hj
      have hne : w j ≠ a := by intro he; exact hsat ⟨j,hj,he⟩
      exact lt_of_le_of_ne (hw j).2 hne
    have hseries : F.potential 0 (0,0) ≤ C * ∑ j ∈ I, w j := by
      apply PParabolic.Boundary.Internal.Necessity.le_of_all_positive_linear_errors _ _ C hC.le
      intro η hη
      have hres := hmain T hTL hTC a R₀ ha hR₀ N m hN hm hsmall η hη
      obtain ⟨ψ,θ,R,b,t₁,t₂,U,hR,hbt,htt,ht0,hpin,hU,hcompare⟩ := hres
      exact ((hcompare hK F).1).trans hU
    have hmul : C * (∑ j ∈ I, w j) ≤ C' * (∑ j ∈ I, w j) :=
      mul_le_mul_of_nonneg_right hCC hsum0
    exact hseries.trans hmul
/-- Fixed source obstacle families satisfy the restoration estimate. -/
private theorem upper_main_fixed_family_majorant_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW →
      T.threshold = PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ N : ℕ, 1 ≤ N → ∀ (q : ℕ → ℝ) (_hq : ∀ j, 0 < q j),
    (∀ j, N ≤ j → q j < a) →
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ),
    ∀ m : ℕ, N ≤ m →
    let I := Finset.Icc N m
    ∃ (R b t₁ t₂ : ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (if hI : I.Nonempty then I.sup' hI ψ else 0)
              (if hI : I.Nonempty then I.sup' hI θ else 0)) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I, q j ∧
      (∀ η : ℝ, (∑ j ∈ I, q j) ≤ (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η →
        U (0,0) ≤ C * (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + C*η) ∧
      ∀ (hK : IsCompact (⋃ j ∈ I, E j))
        (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
          (div_pos ha (lt_trans zero_lt_one hA))),
        F.potential 0 (0,0) ≤ U (0,0) ∧
        ∀ z ∈ ⋃ j ∈ I, E j, ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
          EqOn U (fun _ => a/A) W := by
  classical
  let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
  have hRestore := PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_fixed_family hn p
  dsimp only at hRestore
  obtain ⟨A,hA,C,hC,hrest⟩ := hRestore
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ N hN q hq hqa hω
  dsimp only
  have hresult := hrest T hTL hTC a R₀ ha hR₀ N hN q hq hqa hω
  obtain ⟨⟨G,O,ψ,θ,hG,hO,hsite⟩,hfinal⟩ := hresult
  refine ⟨ψ,θ,?_⟩
  intro m hm
  let I := Finset.Icc N m
  have hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  have hj (j : ℕ) (hj : j ∈ I) : N ≤ j := (Finset.mem_Icc.mp hj).1
  have hresult := hfinal G O ψ θ hG hO hsite m hm
  obtain ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpow,hmax⟩ := hresult
  have hI' : (Finset.Icc N m).Nonempty := hI
  simp only [dif_pos hI'] at hfs hgs hpin
  refine ⟨R,b,t₁,t₂,U,hR,hbt,htt,ht0,?_,?_,?_,?_⟩
  · intro H z hz
    simpa only [dif_pos hI'] using (hpin H z hz).2
  · rw [hsumeq] at hbound
    exact hbound
  · intro η hsum
    rw [hsumeq] at hbound
    have hh := hbound.trans (mul_le_mul_of_nonneg_left hsum hC.le)
    simpa only [mul_add] using hh
  · intro hK F
    have hboundψ : ∀ j ∈ I, ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a/A := by
      intro j hj'
      exact (hsite j (hj j hj')).2.1.2.2.2.1
    have hboundθ : ∀ j ∈ I, ∀ z, 0 ≤ θ j z ∧ θ j z ≤ a/A := by
      intro j hj'
      exact (hsite j (hj j hj')).2.2.1.2.2.2.1
    have hnear : ∀ j ∈ I, ∀ z ∈ T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)),
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
        (EqOn (ψ j) (fun _ => a/A) V ∨ EqOn (θ j) (fun _ => a/A) V) := by
      intro j hj' z hz
      have hs := hsite j (hj j hj')
      obtain ⟨V,hV,hFV,hψV⟩ := hs.2.1.2.2.2.2
      obtain ⟨W,hW,hKW,hθW⟩ := hs.2.2.1.2.2.2.2
      by_cases hv : z ∈ V
      · exact ⟨V,hV,hv,Or.inl hψV⟩
      · have hw : z ∈ W := by
          apply hKW
          refine ⟨hz, ?_⟩
          change PParabolic.spatialLength z.1 ≤ _
          by_contra hlt
          apply hv
          apply hFV
          refine ⟨hz, ?_⟩
          change _ ≤ PParabolic.spatialLength z.1
          exact le_of_not_ge hlt
        exact ⟨W,hW,hw,Or.inr hθW⟩
    have hKend : ∀ z ∈ ⋃ j ∈ I, T.thetaᶜ ∩
        (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)), z.2 < 0 := by
      intro z hz
      simp only [mem_iUnion] at hz
      obtain ⟨j,hj',hz⟩ := hz
      have ht : 0 < PParabolic.intrinsicTime j := by dsimp [PParabolic.intrinsicTime]; positivity
      linarith [hz.2.2.2]
    have hpinU : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (I.sup' hI ψ) (I.sup' hI θ)) (x,z.2)).toReal) z.1) := by
      intro H
      dsimp only
      intro z hz
      exact (hpin H z hz).2
    have hh : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
    have hc := PParabolic.Boundary.Internal.Necessity.paired_obstacle_majorant_comparison hn p I hI (a/A) hh
      (fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)))
      hK F hKend R b t₁ t₂ (hR₀.trans hR) hbt htt ht0 ψ θ U hboundψ hboundθ hnear hfs hgs hpinU
    exact hc
/-- Extend finite increments over a nonsaturated tail without changing their
finite sum. -/
private theorem extend_finite_increments (I : Finset ℕ) (N : ℕ) (w : ℕ → ℝ)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hw0 : ∀ j, 0 ≤ w j) (hw : ∀ j, N ≤ j → w j < a)
    (hI : ∀ j ∈ I, N ≤ j) :
    ∃ q : ℕ → ℝ, (∀ j, 0 < q j) ∧
      (∀ j, N ≤ j → w j < q j ∧ q j < a) ∧
      (∑ j ∈ I, q j) ≤ (∑ j ∈ I, w j) + ε := by
  classical
  obtain ⟨v,hv,hsum⟩ := finite_strict_increment_sum I w a ε hε
    (fun j hj => ⟨hw0 j, hw j (hI j hj)⟩)
  let q : ℕ → ℝ := fun j => if j ∈ I then v j else (w j + a)/2
  have heq (j : ℕ) (hj : j ∈ I) : q j = v j := by simp [q,hj]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ I
    · rw [heq j hj]
      exact (hv j hj).1
    · simp only [q,if_neg hj]
      linarith [hw0 j]
  · intro j hjN
    by_cases hj : j ∈ I
    · rw [heq j hj]
      exact (hv j hj).2
    · simp only [q,if_neg hj]
      constructor <;> linarith [hw j hjN]
  · have hqsum : (∑ j ∈ I, q j) = ∑ j ∈ I, v j := Finset.sum_congr rfl heq
    simpa only [hqsum] using hsum
/-- If a finite family contains a saturated increment, the obstacle height
alone gives its cumulative upper bound. -/
private theorem saturated_increment_height_bound {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (a A : ℝ) (ha : 0 < a) (hA : 1 < A)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K (a/A) hK
      (div_pos ha (lt_trans zero_lt_one hA)))
    (I : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ j ∈ I, 0 ≤ w j)
    (hsat : ∃ j ∈ I, w j = a) :
    F.potential 0 (0,0) ≤ min (a/A) (∑ j ∈ I, w j) := by
  obtain ⟨j,hj,hja⟩ := hsat
  have hsum : a ≤ ∑ i ∈ I, w i := by
    rw [← hja]
    exact Finset.single_le_sum (fun i hi => hw i hi) hj
  have hheight : a/A ≤ a := by
    apply (div_le_iff₀ (lt_trans zero_lt_one hA)).2
    nlinarith
  have hF := (F.potential_bounds 0 (0,0)).2
  exact le_min hF (hF.trans (hheight.trans hsum))
end Wiener.Necessity
end
