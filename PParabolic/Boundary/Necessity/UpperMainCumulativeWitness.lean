/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.UpperMainCumulative
public import PParabolic.Boundary.Necessity.UpperMainAdmissibleFixedFamily
public import PParabolic.Boundary.Necessity.RemainderWaitingWitness
public import PParabolic.Boundary.Necessity.UpperMainRestoreCoresWitness
public import PParabolic.Boundary.Necessity.UpperMainFixedSourceSetupWitness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology

private theorem upper_main_finite_excess_majorant_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = w.L →
      T.threshold = w.Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ, 0 < η →
    ∃ (q : ℕ → ℝ) (_hq : ∀ j, 0 < q j),
    (∀ I : Finset ℕ, (∑ j ∈ I, q j) ≤
      (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η) ∧
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ),
    ∀ m : ℕ, N ≤ m →
    (∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a) →
    let I := Finset.Icc N m
    ∃ (R b t₁ t₂ : ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/w.A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (if hI : I.Nonempty then I.sup' hI ψ else 0)
              (if hI : I.Nonempty then I.sup' hI θ else 0)) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I, q j ∧
      U (0,0) ≤ C * (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + C*η ∧
      ∀ (hK : IsCompact (⋃ j ∈ I, E j))
        (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
          (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1))),
        F.potential 0 (0,0) ≤ U (0,0) ∧
        ∀ z ∈ ⋃ j ∈ I, E j, ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
          EqOn U (fun _ => a/w.A) W := by
  classical
  have hRestore := PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_fixed_prefix_of_witness hn p w
  dsimp only at hRestore
  obtain ⟨C,hC,hCshape,hrest⟩ := hRestore
  have hA : 1 < w.A := w.body.2.2.2.2.2.1
  refine ⟨C,hC,hCshape,?_⟩
  intro T hTL hTC a R₀ ha hR₀ N hN η hη
  obtain ⟨q,hqspec,hsum⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_allow_saturation hn p.val p.property T a ha η hη
  have hq : ∀ j, 0 < q j := fun j => (hqspec j).1
  refine ⟨q,hq,hsum,?_⟩
  dsimp only
  have hresult := hrest T hTL hTC a R₀ ha hR₀ N hN q hq
  obtain ⟨⟨G,O,ψ,θ,hG,hO,_hsite,hprefix⟩,_hfinal⟩ := hresult
  refine ⟨ψ,θ,?_⟩
  intro m hm hnon
  have hadm : ∀ j ∈ Finset.Icc N m, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j := by
    intro j hj
    have h := (hqspec j).2.2.2 (hnon j hj)
    exact ⟨h.2,h.1⟩
  let I := Finset.Icc N m
  have hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  have hj (j : ℕ) (hj : j ∈ I) : N ≤ j := (Finset.mem_Icc.mp hj).1
  have hresult := hprefix m hm hadm
  obtain ⟨hsites,hresult⟩ := hresult
  obtain ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpow,hmax⟩ := hresult
  have hI' : (Finset.Icc N m).Nonempty := hI
  simp only [dif_pos hI'] at hfs hgs hpin
  refine ⟨R,b,t₁,t₂,U,hR,hbt,htt,ht0,?_,?_,?_,?_⟩
  · intro H z hz
    simpa only [dif_pos hI'] using (hpin H z hz).2
  · rw [hsumeq] at hbound
    exact hbound
  · rw [hsumeq] at hbound
    have hh := hbound.trans (mul_le_mul_of_nonneg_left (hsum I) hC.le)
    simpa only [mul_add] using hh
  · intro hK F
    have hboundψ : ∀ j ∈ I, ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a/w.A := by
      intro j hj'
      exact (hsites j hj').2.1.2.2.2.1
    have hboundθ : ∀ j ∈ I, ∀ z, 0 ≤ θ j z ∧ θ j z ≤ a/w.A := by
      intro j hj'
      exact (hsites j hj').2.2.1.2.2.2.1
    have hnear : ∀ j ∈ I, ∀ z ∈ T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)),
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
        (EqOn (ψ j) (fun _ => a/w.A) V ∨ EqOn (θ j) (fun _ => a/w.A) V) := by
      intro j hj' z hz
      have hs := hsites j hj'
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
    have hpinU : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/w.A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (I.sup' hI ψ) (I.sup' hI θ)) (x,z.2)).toReal) z.1) := by
      intro H
      dsimp only
      intro z hz
      exact (hpin H z hz).2
    have hh : 0 < a/w.A := div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1)
    have hc := PParabolic.Boundary.Internal.Necessity.paired_obstacle_majorant_comparison hn p I hI (a/w.A) hh
      (fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)))
      hK F hKend R b t₁ t₂ (hR₀.trans hR) hbt htt ht0 ψ θ U hboundψ hboundθ hnear hfs hgs hpinU
    exact hc


theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_cumulative_source_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = max (C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) 1) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ hK : IsCompact (⋃ j ∈ I, E j),
      Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1))) ∧
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1)),
      F.potential 0 (0,0) ≤ min (a/w.A)
        (C * ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) := by
  classical
  have hfinite := Wiener.Necessity.upper_main_finite_excess_majorant_of_witness hn p w
  dsimp only at hfinite
  obtain ⟨C,hC,⟨C₀,hC₀,hCshape⟩,hmain⟩ := hfinite
  have hA : 1 < w.A := w.body.2.2.2.2.2.1
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left C 1)
  refine ⟨C',hC',⟨C₀,hC₀,?_⟩,?_⟩
  · dsimp [C']; rw [hCshape]
  ·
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
    have hh : 0 < a/w.A := div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1)
    refine ⟨hK,PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn p _ _ hK hh,?_⟩
    intro F
    let omega : ℕ → ℝ := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha
    have hw (j : ℕ) : 0 ≤ omega j ∧ omega j ≤ a := by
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
    have hsum0 : 0 ≤ ∑ j ∈ I, omega j := Finset.sum_nonneg (fun j _ => (hw j).1)
    have hCbig : 1 ≤ C' := le_max_right C 1
    have hCC : C ≤ C' := le_max_left C 1
    have hheight := (F.potential_bounds 0 (0,0)).2
    apply le_min hheight
    by_cases hsat : ∃ j ∈ I, omega j = a
    · obtain ⟨j,hj,hja⟩ := hsat
      have hsum : a ≤ ∑ i ∈ I, omega i := by
        rw [← hja]
        exact Finset.single_le_sum (fun i _ => (hw i).1) hj
      have hheighta : a/w.A ≤ a := by
        apply (div_le_iff₀ (lt_trans zero_lt_one w.body.2.2.2.2.2.1)).2
        nlinarith
      have hmul : (∑ i ∈ I, omega i) ≤ C' * (∑ i ∈ I, omega i) := by nlinarith
      exact hheight.trans (hheighta.trans (hsum.trans hmul))
    · have hsmall : ∀ j ∈ I, omega j < a := by
        intro j hj
        have hne : omega j ≠ a := by intro he; exact hsat ⟨j,hj,he⟩
        exact lt_of_le_of_ne (hw j).2 hne
      have hseries : F.potential 0 (0,0) ≤ C * ∑ j ∈ I, omega j := by
        apply PParabolic.Boundary.Internal.Necessity.le_of_all_positive_linear_errors _ _ C hC.le
        intro η hη
        have hres := hmain T hTL hTC a R₀ ha hR₀ N hN η hη
        obtain ⟨q,hq,hqsum,ψ,θ,hprefix⟩ := hres
        obtain ⟨R,b,t₁,t₂,U,hR,hbt,htt,ht0,hpin,hqbound,hU,hcompare⟩ := hprefix m hm hsmall
        exact ((hcompare hK F).1).trans hU
      have hmul : C * (∑ j ∈ I, omega j) ≤ C' * (∑ j ∈ I, omega j) :=
        mul_le_mul_of_nonneg_right hCC hsum0
      exact hseries.trans hmul

/-- The constants and height in the parametric estimate are those of its witness. -/
private theorem upper_main_cumulative_witness_identities {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let c₀ := w.c₀
    let η := w.η
    let B₀ := w.B₀
    let C := w.C
    let A := w.A
    let B := C * B₀
    L = w.L ∧ Cstar = w.Cstar ∧ c₀ = w.c₀ ∧ η = w.η ∧
    B₀ = w.B₀ ∧ C = w.C ∧ A = w.A ∧ B = w.C * w.B₀ ∧
    0 < Cstar ∧ 0 < B₀ ∧ 0 < C ∧ 1 < A ∧ ∀ a : ℝ, a / A = a / w.A :=
  PParabolic.Boundary.Internal.Necessity.upper_main_witness_constant_identities hn p w

end Wiener.Necessity
