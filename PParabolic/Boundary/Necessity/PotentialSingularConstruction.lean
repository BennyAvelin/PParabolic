/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularTailStructuralWindow
public import PParabolic.Capacity.Limits.FiniteMaxPotentialConvergence
public import PParabolic.Boundary.Necessity.PotentialDomainOrder
public import PParabolic.Boundary.Necessity.IntrinsicCapacityChoices
public import PParabolic.Boundary.Necessity.SequenceRegularizationComposition
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency
open scoped BigOperators

private theorem finite_positive_increment_choice (M : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ d : ℕ → ℝ, (∀ i, 0 ≤ d i) ∧
      (∀ i, M < i → d i = 0) ∧
      (∀ i, i ≤ M → w i < d i) ∧
      Summable d ∧ (∃ i, 0 < d i) ∧
      (∑' i, d i) ≤ (∑ i ∈ Finset.range (M+1), w i) + ξ := by
  classical
  let δ : ℝ := ξ / ((M : ℝ) + 2)
  have hden : 0 < (M : ℝ) + 2 := by positivity
  have hδ : 0 < δ := div_pos hξ hden
  let d : ℕ → ℝ := fun i => if i ≤ M then w i + δ else 0
  have hout : ∀ i ∉ Finset.range (M+1), d i = 0 := by
    intro i hi
    have hi' : ¬ i ≤ M := by simp only [Finset.mem_range] at hi; omega
    simp [d, hi']
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    by_cases hi : i ≤ M
    · simp only [d, if_pos hi]; linarith [hw i]
    · simp [d, hi]
  refine ⟨d, hd, ?_, ?_, summable_of_ne_finset_zero hout, ?_, ?_⟩
  · intro i hi
    simp [d, show ¬ i ≤ M by omega]
  · intro i hi
    simp only [d, if_pos hi]
    linarith
  · refine ⟨0, ?_⟩
    simp only [d, Nat.zero_le, if_true]
    linarith [hw 0]
  · rw [tsum_eq_sum hout]
    have heq : (∑ i ∈ Finset.range (M+1), d i) =
        (∑ i ∈ Finset.range (M+1), w i) + ((M : ℝ)+1)*δ := by
      calc
        (∑ i ∈ Finset.range (M+1), d i) =
            ∑ i ∈ Finset.range (M+1), (w i + δ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ≤ M := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
          simp only [d, if_pos hi']
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [heq]
    have hx : ((M : ℝ)+1)*δ ≤ ξ := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_iff₀ hden]
      nlinarith
    linarith

/-- For a prescribed finite singular-range source interval, choose a single
zero-extended family of strict increments.  The regularized wider scales and
failed intrinsic capacity tests belong to that same family. -/
private theorem potential_singular_finite_choices {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    let γ := PParabolic.Capacity.Necessity.regularizationGamma p.val
    let K := 2 / (α * γ)
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
      ∀ (a : ℝ) (ha : 0 < a) (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ ξ : ℝ, 0 < ξ →
      (∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i) + ξ < ε*a →
      ∃ d : ℕ → ℝ,
        (∀ i, 0 ≤ d i) ∧ (∀ i, m-N < i → d i = 0) ∧
        (∀ i, i ≤ m-N → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (N+i) < d i) ∧
        Summable d ∧ (∃ i, 0 < d i) ∧
        (∑' i, d i) ≤ (∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha i) + ξ ∧
        (∑' i, d i) < ε*a ∧
        let base : ℤ := (N : ℤ)-1
        let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
        (∀ i, 0 < b i ∧ α*b i ≤ b (i+1) ∧ b (i+1) ≤ α⁻¹*b i) ∧
        Summable b ∧ (∑' i, b i) ≤ K*((1+α)/(1-α))*(∑' i, d i) ∧
        (∀ i, b i ≤ K * ∑' j, d j) ∧
        ∀ i, i ≤ m-N →
          let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
          let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
          ∃ hq : 0 < q, q = γ*b i ∧ 2*d i ≤ q ∧
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (N+i) < q ∧ q < a ∧
            ρ = 2 * PParabolic.Capacity.Necessity.intrinsicRadius p.val (b i) (base+i) ∧
            ρ = PParabolic.Capacity.Necessity.intrinsicRadius p.val q ((N+i : ℕ) : ℤ) ∧
            PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha (N+i) q hq ≤ T.threshold*q*ρ^n := by
  classical
  dsimp only
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let γ := PParabolic.Capacity.Necessity.regularizationGamma p.val
  let K := 2 / (α*γ)
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hγ : 0 < γ := by dsimp [γ, PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let ε : ℝ := 1 / (γ*K + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  intro T _hscale _hthreshold a ha N m hN hm ξ hξ hsmall
  have hW : (∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i) =
      ∑ i ∈ Finset.range (m-N+1), PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha (N+i) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have he : m + 1 - N = m - N + 1 := by omega
    change (∑ i ∈ Finset.range (m+1-N), PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha (N+i)) = _
    rw [he]
  rw [hW] at hsmall ⊢
  let ω : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha (N+i)
  have hω (i : ℕ) : 0 ≤ ω i := by
    let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl ⟨hpc,hp2⟩) T a ha (N+i)
    have hB : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    change 0 ≤ sSup (S ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  obtain ⟨d, hd, hout, hmajor, hs, hne, hsum⟩ :=
    finite_positive_increment_choice (m-N) ω hω ξ hξ
  have hsumsmall : (∑' i, d i) < ε*a := lt_of_le_of_lt hsum hsmall
  have hfactor : γ*K*ε < 1 := by
    dsimp [ε]
    have hden : 0 < γ*K+1 := by positivity
    rw [mul_one_div, div_lt_one hden]
    linarith
  have hqsmall : γ*K*(∑' i, d i) < a := by
    have hmul := mul_lt_mul_of_pos_left hsumsmall (mul_pos hγ hK)
    have hf := mul_lt_mul_of_pos_right hfactor ha
    nlinarith
  have hreg := PParabolic.Boundary.Internal.Necessity.sequence_regularization_source ((N:ℤ)-1) p.val K p.one_lt hp2 hK d hd hs hne
  refine ⟨d, hd, hout, hmajor, hs, hne, hsum, hsumsmall, ?_, hreg.2.2.1,
    hreg.2.2.2.1, ?_, ?_⟩
  · intro i
    exact ⟨hreg.1 i, (hreg.2.1 i).1, (hreg.2.1 i).2⟩
  · intro i
    exact PParabolic.Boundary.Internal.Necessity.regularized_sequence_le_tsum hα hα1 hK d hd hs i
  · intro i hi
    have hdi : 0 < d i := lt_of_le_of_lt (hω i) (hmajor i hi)
    have hj : 1 ≤ N+i := by omega
    have hidx : (N:ℤ)-1+(i+1) = ((N+i:ℕ):ℤ) := by push_cast; omega
    have hc := PParabolic.Boundary.Internal.Necessity.singular_source_choice_facts hn p hpc hp2 T a ha ((N:ℤ)-1) K hK
      (le_refl _) d hd hs hne i (N+i) hj hidx hdi (hmajor i hi) hqsmall
    obtain ⟨hq, heq, hdom, _hb, _hqsum, hωq, hqa, hr1, hr2, hcap⟩ := hc
    refine ⟨hq, heq, hdom, hωq, hqa, hr1, hr2, ?_⟩
    rw [hr2]
    exact hcap

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency Wiener.Capacity
open scoped BigOperators ENNReal

/-- The finite singular source cores have their source capacities and compact
inner neighborhoods, for the same regularized increment family. -/
private theorem potential_singular_core_neighborhood {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
      ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 → ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ ξ : ℝ, 0 < ξ → (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j) + ξ < ε*a →
      ∃ d : ℕ → ℝ,
        (∀ i, 0 ≤ d i) ∧ (∀ i, m-N < i → d i = 0) ∧
        (∀ i, i ≤ m-N → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (N+i) < d i) ∧
        Summable d ∧ (∃ i, 0 < d i) ∧
        (∑' i, d i) ≤ (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j)+ξ ∧
        (∑' i, d i) < ε*a ∧
        ∀ i, i ≤ m-N →
          let j := N+i
          let base : ℤ := (N:ℤ)-1
          let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
          let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
          let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
          ∃ hq : 0 < q,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q ∧ q < a ∧
            ρ = PParabolic.intrinsicRadius p j q hq ∧
            IsCompact E ∧ IsCompact (PParabolic.Capacity.Internal.Necessity.innerCore E ρ) ∧ IsCompact (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ) ∧
            PParabolic.Capacity.Internal.Necessity.innerCore E ρ ∪ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = E ∧
            PParabolic.Capacity.Internal.Necessity.innerCore E ρ ∩ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = E ∩ {z | PParabolic.spatialLength z.1 = ρ} ∧
            (let dK := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
             ∃ dC : PParabolic.CapacityDatum n, dC.radius = dK.radius ∧ dC.bottom = dK.bottom ∧
                dC.top = dK.top ∧ dC.height = a ∧ dC.compactSet = PParabolic.Capacity.Internal.Necessity.innerCore E ρ ∧
                (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dC).toReal ≤ T.threshold*q*ρ^n) ∧
            (∃ L : Set (PParabolic.Space n × ℝ), IsCompact L ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior L ∧
              L ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L = ∅)) ∧
            let dK := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
            ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder dK),
              PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior O ∧ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O = ∅) ∧
              O ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
              let dO : PParabolic.CapacityDatum n := { dK with compactSet := O, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O)).toReal ≤
                2*T.threshold*q*ρ^n := by
  classical
  dsimp only
  obtain ⟨ε, hε, hchoice⟩ := potential_singular_finite_choices hn p hpc hp2
  refine ⟨ε,hε,?_⟩
  intro T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  obtain ⟨d,hd,hzero,hω,hs,hne,hbudget,hsmallD,_hratio,_hbsum,_hbound,_hpoint,hqfacts⟩ :=
    hchoice T hL hC a ha N m hN hm ξ hξ hsmall
  refine ⟨d,hd,hzero,hω,hs,hne,hbudget,hsmallD,?_⟩
  intro i hi
  let j := N+i
  let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val
    (2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)) d i
  let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val
    (2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)) d i
  let E : Set (PParabolic.Space n × ℝ) := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
    Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
  obtain ⟨hq,_heq,_hdom,hωq,hqa,_hr1,hr2,_hcap⟩ := hqfacts i hi
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hρ : ρ = PParabolic.intrinsicRadius p j q hq := by
    have hh := (PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p (Or.inl ⟨hpc,hp2⟩)
      T a ha j hj q hq hqa.le hωq).2
    exact hr2.trans hh.symm
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hball : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} := by
    rw [← PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R0 hR0]
    exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n R0
  have hclosed : IsClosed E := T.isOpen.isClosed_compl.inter
    ((isClosed_le hlen continuous_const).prod isClosed_Icc)
  have hE : IsCompact E := (hball.prod isCompact_Icc).of_isClosed_subset hclosed (fun _ hz => hz.2)
  have hcore : IsCompact (PParabolic.Capacity.Internal.Necessity.innerCore E ρ) := hE.of_isClosed_subset
    (hclosed.inter (isClosed_le (hlen.comp continuous_fst) continuous_const)) (fun _ hz => hz.1)
  have houter : IsCompact (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ) := hE.of_isClosed_subset
    (hclosed.inter (isClosed_le continuous_const (hlen.comp continuous_fst))) (fun _ hz => hz.1)
  have hc := PParabolic.Boundary.Internal.Necessity.necessity_source_core_capacity hn p (Or.inl ⟨hpc,hp2⟩) T a R0 ha j hj q hq hqa.le hωq
  have ho := PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source hn p (Or.inl ⟨hpc,hp2⟩)
    T a ha j hj q hq hqa.le hωq R0
  refine ⟨hq,hωq,hqa,hρ,hE,hcore,houter,(PParabolic.Capacity.Internal.Necessity.core_remainder_decomposition E ρ).1,
    (PParabolic.Capacity.Internal.Necessity.core_remainder_decomposition E ρ).2,?_,?_,?_⟩
  · simpa only [← hρ] using hc
  · have hρpos : 0 < ρ := by
      rw [hρ]
      exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hspos : 0 < PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j:ℤ)
    have hloc : ∀ z ∈ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ, 2*(ρ/2) ≤ PParabolic.spatialLength z.1 := by
      intro z hz
      have hzρ : ρ ≤ PParabolic.spatialLength z.1 := hz.2
      linarith
    have htime : ∀ z ∈ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ, z.2 ∈ Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) := by
      intro z hz
      exact hz.1.2.2
    obtain ⟨L,hL,hinsideL,hgeomL,hemptyL⟩ := PParabolic.Capacity.Internal.Necessity.exists_outer_neighborhood
      (ρ/2) (PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (by linarith) hspos (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ) houter hloc htime
    refine ⟨L,hL,hinsideL,?_,hemptyL⟩
    intro z hz
    have h := hgeomL hz
    refine ⟨?_,h.2⟩
    linarith [h.1]
  · rcases ho with ⟨O,hO,hOQ,_hstrong,hinside,hempty,hgeom,hfin,hbound⟩
    refine ⟨O,hO,hOQ,?_,?_,?_,hfin,?_⟩
    · change PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior O
      rw [hρ]
      exact hinside
    · change PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O = ∅
      rw [hρ]
      exact hempty
    · change O ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)
      rw [hρ]
      exact hgeom
    · change _ ≤ 2*T.threshold*q*ρ^n
      rw [hρ]
      exact hbound
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener
open scoped Topology

/-- Smooth obstacles for one fixed finite family of compact source slices. -/
private theorem finite_fixed_smooth_obstacles {n : ℕ} (M : ℕ)
    (E O L : ℕ → Set (PParabolic.Space n × ℝ)) (a R0 : ℝ) (ha : 0 < a) (hR0 : 0 < R0)
    (hE : ∀ i, i ≤ M → IsCompact (E i)) (hO : ∀ i, i ≤ M → IsCompact (O i))
    (hL : ∀ i, i ≤ M → IsCompact (L i))
    (hcover : ∀ i, i ≤ M → E i ⊆ interior (O i) ∪ interior (L i))
    (hgeometry : ∀ i, i ≤ M → E i ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ (univ : Set ℝ)) :
    ∃ R : ℝ, R0 < R ∧ ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ i, i ≤ M →
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
  classical
  let E' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if i ≤ M then E i else ∅
  let O' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if i ≤ M then O i else ∅
  let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if i ≤ M then L i else ∅
  have hE' : ∀ i, 0 ≤ i → IsCompact (E' i) := by
    intro i _
    by_cases hi : i ≤ M
    · simpa [E',hi] using hE i hi
    · simp [E',hi]
  have hO' : ∀ i, 0 ≤ i → IsCompact (O' i) := by
    intro i _
    by_cases hi : i ≤ M
    · simpa [O',hi] using hO i hi
    · simp [O',hi]
  have hL' : ∀ i, 0 ≤ i → IsCompact (L' i) := by
    intro i _
    by_cases hi : i ≤ M
    · simpa [L',hi] using hL i hi
    · simp [L',hi]
  have hcover' : ∀ i, 0 ≤ i → E' i ⊆ interior (O' i) ∪ interior (L' i) := by
    intro i _
    by_cases hi : i ≤ M
    · simpa [E',O',L',hi] using hcover i hi
    · simp [E',hi]
  have hgeometry' : ∀ i, 0 ≤ i → E' i ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ (univ : Set ℝ) := by
    intro i _
    by_cases hi : i ≤ M
    · simpa [E',hi] using hgeometry i hi
    · simp [E',hi]
  obtain ⟨R,hR,ψ,hψ⟩ := PParabolic.Capacity.Internal.Necessity.exists_fixed_tail_smooth_obstacles 0 E' O' L' a R0 ha hR0
    hE' hO' hL' hcover' hgeometry'
  refine ⟨R,hR,ψ,?_⟩
  intro i hi
  simpa [E',O',L',hi] using hψ i (Nat.zero_le i)
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency Wiener.Capacity
open scoped Topology BigOperators

/-- Fixed inner and outer neighborhoods and smooth obstacles for the prescribed
finite singular source interval. -/
private theorem potential_singular_outer_obstacles {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
      ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 → ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ ξ : ℝ, 0 < ξ → (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j) + ξ < ε*a →
      ∃ (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
        (R : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ i, 0 ≤ d i) ∧ (∀ i, m-N < i → d i = 0) ∧
        (∀ i, i ≤ m-N → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (N+i) < d i) ∧
        Summable d ∧ (∃ i, 0 < d i) ∧
        (∑' i, d i) ≤ (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j)+ξ ∧
        (∑' i, d i) < ε*a ∧ R0 < R ∧
        ∀ i, i ≤ m-N →
          let j := N+i
          let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
          let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
          IsCompact (O i) ∧ IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
          E ⊆ interior (O i) ∪ interior (L i) ∧
          L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
            z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
          (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L i = ∅) ∧
          O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) ∧
          let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
          ∃ (hq : 0 < q) (hOc : IsCompact (O i))
            (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)),
            let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq with
              compactSet := O i, isCompact := hOc, subset := hOQ }
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
            ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i)).toReal ≤
              2*T.threshold*q*ρ^n := by
  classical
  dsimp only
  obtain ⟨ε,hε,hcore⟩ := potential_singular_core_neighborhood hn p hpc hp2
  refine ⟨ε,hε,?_⟩
  intro T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  obtain ⟨d,hd,hzero,hω,hs,hne,hbudget,hsmallD,hdata⟩ :=
    hcore T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  let M := m-N
  let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)))
  let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
  have hpairs : ∀ i : {i : ℕ // i ≤ M}, ∃ O L : Set (PParabolic.Space n × ℝ),
      IsCompact (E i) ∧ IsCompact O ∧ IsCompact L ∧
      PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i) ⊆ interior O ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i) ⊆ interior L ∧
      E i ⊆ interior O ∪ interior L ∧
      L ⊆ {z | 3*ρ i/4 < PParabolic.spatialLength z.1 ∧
        z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i) = ∅ → L = ∅) ∧
      O ⊆ PParabolic.euclideanBall (2*ρ i) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) ∧
      let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
      ∃ (hq : 0 < q) (hOc : IsCompact O)
        (hOQ : O ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq)),
        let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq with
          compactSet := O, isCompact := hOc, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc,hp2⟩) dO) (Subtype.val ⁻¹' O) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc,hp2⟩) dO) (Subtype.val ⁻¹' O)).toReal ≤
          2*T.threshold*q*ρ i^n := by
    intro i
    obtain ⟨hq,_hωq,_hqa,_hρ,hEc,_hCc,_hFc,hunion,_hinter,_hcap,
      ⟨L,hLc,hLi,hLg,hLe⟩, ⟨O,hOc,hOQ,hOi,_hOe,hOg,hfin,hbound⟩⟩ := hdata i i.property
    refine ⟨O,L,hEc,hOc,hLc,hOi,hLi,?_,hLg,hLe,hOg,hq,hOc,hOQ,hfin,hbound⟩
    intro z hz
    have hz' : z ∈ PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i) ∪ PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i) := by
      rw [hunion]
      exact hz
    rcases hz' with hzC | hzF
    · exact Or.inl (hOi hzC)
    · exact Or.inr (hLi hzF)
  choose O₀ L₀ hprops using hpairs
  let O : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if hi : i ≤ M then O₀ ⟨i,hi⟩ else ∅
  let L : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if hi : i ≤ M then L₀ ⟨i,hi⟩ else ∅
  have hp (i : ℕ) (hi : i ≤ M) := hprops ⟨i,hi⟩
  have hE : ∀ i, i ≤ M → IsCompact (E i) := fun i hi => (hp i hi).1
  have hO : ∀ i, i ≤ M → IsCompact (O i) := by
    intro i hi
    simpa [O,hi] using (hp i hi).2.1
  have hL' : ∀ i, i ≤ M → IsCompact (L i) := by
    intro i hi
    simpa [L,hi] using (hp i hi).2.2.1
  have hcover : ∀ i, i ≤ M → E i ⊆ interior (O i) ∪ interior (L i) := by
    intro i hi
    simpa [O,L,hi] using (hp i hi).2.2.2.2.2.1
  have hgeom : ∀ i, i ≤ M → E i ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ (univ : Set ℝ) := by
    intro i _ z hz
    exact ⟨hz.2.1,mem_univ _⟩
  obtain ⟨R,hR,ψ,hψ⟩ := finite_fixed_smooth_obstacles M E O L a R0 ha hR0 hE hO hL' hcover hgeom
  refine ⟨d,O,L,R,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hR,?_⟩
  intro i hi
  have hiM : i ≤ M := hi
  have hh := hp i hiM
  have hf := hψ i hiM
  refine ⟨hO i hi,hL' i hi,?_,?_,hcover i hi,?_,?_,?_,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2,?_⟩
  · change PParabolic.Capacity.Internal.Necessity.innerCore (E i) (ρ i) ⊆ interior (O i)
    simpa [O,hiM] using hh.2.2.2.1
  · change PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i) ⊆ interior (L i)
    simpa [L,hiM] using hh.2.2.2.2.1
  · change L i ⊆ {z | 3*ρ i/4 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)}
    simpa [L,hiM] using hh.2.2.2.2.2.2.1
  · change PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (ρ i) = ∅ → L i = ∅
    simpa [L,hiM] using hh.2.2.2.2.2.2.2.1
  · change O i ⊆ PParabolic.euclideanBall (2*ρ i) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
    simpa [O,hiM] using hh.2.2.2.2.2.2.2.2.1
  · change ∃ (hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i)
        (hOc : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i)
          (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i) hq)),
        let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i)
          (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i) hq with
          compactSet := O i, isCompact := hOc, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc,hp2⟩) dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc,hp2⟩) dO) (Subtype.val ⁻¹' O i)).toReal ≤
          2*T.threshold*PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i*ρ i^n
    have hOeq : O i = O₀ ⟨i,hiM⟩ := by simp [O,hiM]
    rw [hOeq]
    exact hh.2.2.2.2.2.2.2.2.2
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener
open scoped BigOperators

/-- A finite family of compact neighborhoods and positive radii admits one
spatial reference threshold, with strict room at the threshold itself. -/
private theorem finite_neighborhood_spatial_threshold {n : ℕ} (M : ℕ)
    (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ρ : ℕ → ℝ)
    (hO : ∀ i, i ≤ M → IsCompact (O i))
    (hL : ∀ i, i ≤ M → IsCompact (L i))
    (hρ : ∀ i, i ≤ M → 0 < ρ i) :
    ∃ Rmin : ℝ, 0 < Rmin ∧ ∀ R : ℝ, Rmin ≤ R →
      (∀ i, i ≤ M → O i ∪ L i ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) ∧
      ∀ i, i ≤ M → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ⊆ PParabolic.euclideanBall R := by
  classical
  let I := Finset.range (M+1)
  let U : Set (PParabolic.Space n × ℝ) := ⋃ i ∈ I, O i ∪ L i
  have hU : IsCompact U := by
    apply Finset.isCompact_biUnion
    intro i hi
    have hi' : i ≤ M := by simpa [I, Finset.mem_range, Nat.lt_succ_iff] using hi
    exact (hO i hi').union (hL i hi')
  have hlen : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  obtain ⟨B,hB,hbound⟩ := (hU.image hlen).isBounded.exists_pos_norm_le
  let S : ℝ := ∑ i ∈ I, |64*ρ i|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let Rmin := B+S+1
  refine ⟨Rmin,by dsimp [Rmin]; linarith,?_⟩
  intro R hR
  constructor
  · intro i hi z hz
    have hiI : i ∈ I := by simp only [I,Finset.mem_range, Nat.lt_succ_iff]; exact hi
    have hzU : z ∈ U := mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hiI,hz⟩⟩
    have h := hbound (PParabolic.spatialLength z.1) ⟨z,hzU,rfl⟩
    have hlt : PParabolic.spatialLength z.1 < R := by
      have habs : PParabolic.spatialLength z.1 ≤ |PParabolic.spatialLength z.1| := le_abs_self _
      simp only [Real.norm_eq_abs] at h
      dsimp [Rmin] at hR
      linarith
    exact ⟨hlt,mem_univ _⟩
  · intro i hi x hx
    have hiI : i ∈ I := by simp only [I,Finset.mem_range, Nat.lt_succ_iff]; exact hi
    have hsize : |64*ρ i| ≤ S := by
      dsimp [S]
      exact Finset.single_le_sum (f := fun j => |64*ρ j|) (fun _ _ => abs_nonneg _) hiI
    have hρi : 0 < ρ i := hρ i hi
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source _ (by positivity)] at hx
    change PParabolic.spatialLength x ≤ 64*ρ i at hx
    change PParabolic.spatialLength x < R
    have hle : 64*ρ i ≤ |64*ρ i| := le_abs_self _
    dsimp [Rmin] at hR
    linarith
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener
open scoped Topology

/-- A single early-time threshold and terminal endpoint contain all source
bands and iteration time intervals, for every earlier reference start. -/
private theorem singular_source_uniform_time_window (N : ℕ) :
    ∃ bmax c : ℝ, bmax < 0 ∧ 0 < c ∧ bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
      ∀ b : ℝ, b ≤ bmax → b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
        (∀ i t, t ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
          (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) → t ∈ Ioo b c) ∧
        (∀ i, b < -5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) ∧ PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) < c) ∧
        (∀ (k : ℕ) t, t ∈ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k))
          (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) → t ∈ Ioo b c) := by
  let s := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)
  let b0 := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)-1
  let c := s+1
  let bmax := min b0 (-10*s-1)
  have hs : 0 < s := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
  have hb0 : bmax ≤ b0 := min_le_left _ _
  have hb10 : bmax < -10*s := by
    have h := min_le_right b0 (-10*s-1)
    linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_common_time_reference N
  refine ⟨bmax,c,by linarith, hc, hb10, ?_⟩
  intro b hb
  have hb0' : b ≤ b0 := hb.trans hb0
  refine ⟨lt_of_le_of_lt hb hb10, by linarith, ?_, ?_, ?_⟩
  · intro i t ht
    have h := hw.2.2.2.2.1 i t ht
    exact ⟨lt_of_le_of_lt hb0' h.1,h.2⟩
  · intro i
    have h := hw.2.2.2.1 i
    have hm : PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) ≤ s := by
      dsimp [s,PParabolic.Capacity.Necessity.dyadicTime]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact_mod_cast (show -((N+i:ℕ):ℤ) ≤ -(N:ℤ) by omega)
    have hm' : PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)+(i:ℤ)) ≤ s := by simpa only [Nat.cast_add] using hm
    exact ⟨lt_of_le_of_lt hb0' h.1, by dsimp [c]; linarith⟩
  · intro k t ht
    have h := hw.2.2.2.2.2 k t ht
    exact ⟨lt_of_le_of_lt hb0' h.1,h.2⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener
open scoped Topology

/-- A fixed finite compact family and its regularized scales have a common
reference window for every sufficiently large ball and every earlier start. -/
private theorem singular_family_uniform_reference {n : ℕ} (Θ : Set (PParabolic.Space n × ℝ))
    (hΘ : Bornology.IsBounded Θ) (N M : ℕ) (p K : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (hne : ∃ i, 0 < d i)
    (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hO : ∀ i, i ≤ M → IsCompact (O i))
    (hL : ∀ i, i ≤ M → IsCompact (L i))
    (htime : ∀ i, i ≤ M → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)) :
    let base : ℤ := (N:ℤ)-1
    let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i) (base+i)
    ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
      bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
      ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
        b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
        Θ ⊆ PParabolic.euclideanBall R ×ˢ Ioi b ∧
        (∀ i, i ≤ M → O i ∪ L i ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ M → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
          Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
          Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c) := by
  classical
  dsimp only
  let base : ℤ := (N:ℤ)-1
  let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p
    (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i) (base+i)
  have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_wider_radii_uniform_bound base p K hp hp2 hK d hd hs hne
  have hr0 : 0 < r 0 := hw.1
  have hρ (i : ℕ) : 0 < ρ i ∧ ρ i ≤ 2*r 0 := hw.2 i
  obtain ⟨R1,hR1,hspatial⟩ := finite_neighborhood_spatial_threshold M O L ρ hO hL
    (fun i _ => (hρ i).1)
  obtain ⟨b1,c,hb1,hc,hb10,ht⟩ := singular_source_uniform_time_window N
  have hlen : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  obtain ⟨B,hB,hbound⟩ := (hΘ.isCompact_closure.image hlen).isBounded.exists_pos_norm_le
  obtain ⟨D,hD,htbound⟩ := (hΘ.isCompact_closure.image continuous_snd).isBounded.exists_pos_norm_le
  let Rmin : ℝ := R1+B+129*r 0+1
  let bmax : ℝ := min b1 (-D-1)
  have hRm : 0 < Rmin := by dsimp [Rmin]; linarith
  have hbm : bmax < 0 := lt_of_le_of_lt (min_le_left _ _) hb1
  have hbm10 : bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := lt_of_le_of_lt (min_le_left _ _) hb10
  refine ⟨Rmin,bmax,c,hRm,hbm,hc,hbm10,?_⟩
  intro R b hR hb
  have hR1' : R1 ≤ R := by dsimp [Rmin] at hR; linarith
  have hb1' : b ≤ b1 := hb.trans (min_le_left _ _)
  have htime' := ht b hb1'
  refine ⟨lt_of_le_of_lt hb hbm10,htime'.2.1,?_,?_,?_,?_⟩
  · intro z hz
    have hzcl : z ∈ closure Θ := subset_closure hz
    have hx := hbound (PParabolic.spatialLength z.1) ⟨z,hzcl,rfl⟩
    have ht' := htbound z.2 ⟨z,hzcl,rfl⟩
    simp only [Real.norm_eq_abs] at hx ht'
    have hsp : PParabolic.spatialLength z.1 < R := by
      have := le_abs_self (PParabolic.spatialLength z.1)
      dsimp [Rmin] at hR
      linarith
    have htb : b < z.2 := by
      have hl := neg_abs_le z.2
      have hmax := min_le_right b1 (-D-1)
      dsimp [bmax] at hb
      linarith
    exact ⟨hsp,htb⟩
  · intro i hi z hz
    have hsp := (hspatial R hR1').1 i hi hz
    exact ⟨hsp.1,htime'.2.2.1 i z.2 (htime i hi z hz)⟩
  · intro i hi z hz
    have hsp := (hspatial R hR1').2 i hi hz.1
    have ht' := htime'.2.2.2.1 i
    exact ⟨hsp,lt_trans ht'.1 hz.2.1,lt_trans hz.2.2 ht'.2⟩
  · intro k z hz
    have hρpos := (hρ k).1
    have hrpos : 0 < r k := by
      change 0 < 2*r k at hρpos
      linarith
    have hball : PParabolic.spatialLength z.1 ≤ r k := by
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source _ hrpos] at hz
      exact hz.1
    have hrle : r k ≤ r 0 := by
      have h := (hρ k).2
      change 2*r k ≤ 2*r 0 at h
      linarith
    have hsp : PParabolic.spatialLength z.1 < R := by dsimp [Rmin] at hR; linarith
    exact ⟨hsp,htime'.2.2.2.2 k z.2 hz.2⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency
open scoped Topology

private theorem regularized_source_wider_radius_identity (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (a : ℤ) (K : ℝ) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (hne : ∃ i, 0 < d i)
    (i j : ℕ) (hidx : a + (i+1) = (j:ℤ))
    (hqpos : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) :
    PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i =
      PParabolic.intrinsicRadius p j (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) hqpos := by
  have hrho : 0 < PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i :=
    ((PParabolic.Boundary.Internal.Necessity.singular_tail_wider_radii_uniform_bound a p.val K p.pos hp2 hK d hd hs hne).2 i).1
  have htimepos : 0 < PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _
  have hrhopowpos : 0 < PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val :=
    Real.rpow_pos_of_pos hrho _
  have hbase : 0 < PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) /
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val := by
    exact div_pos htimepos hrhopowpos
  have hqpow : (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) ^ (2 - p.val) =
      PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) / PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val := by
    dsimp only [PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ]
    rw [← Real.rpow_mul hbase.le]
    rw [show (1 / (2 - p.val)) * (2 - p.val) = 1 by
      field_simp [ne_of_gt (by linarith : 0 < 2 - p.val)]]
    rw [Real.rpow_one]
  have hqinverse : (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) ^ (p.val - 2) =
      (PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) /
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val)⁻¹ := by
    rw [show p.val - 2 = -(2 - p.val) by ring,
      Real.rpow_neg hqpos.le, hqpow]
  have hrhopow : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val =
      (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) ^ (p.val - 2) *
        PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) := by
    rw [hqinverse]
    field_simp [ne_of_gt htimepos, ne_of_gt hrhopowpos]
  have hsourcepow := PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val
    (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) (a + (i + 1)) p.pos hqpos
  have hradpos := PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val
    (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) (a + (i + 1)) hqpos
  have hpow : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val =
      PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
        (a + (i + 1)) ^ p.val := by
    rw [hrhopow, hsourcepow]
  have hinjRadius : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i =
      PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
        (a + (i + 1)) := by
    have hrecover (x : ℝ) (hx : 0 < x) : (x ^ p.val) ^ (1 / p.val) = x := by
      rw [← Real.rpow_mul hx.le]
      rw [show p.val * (1 / p.val) = 1 by field_simp [p.pos.ne']]
      rw [Real.rpow_one]
    calc
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i =
          (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p.val K d i ^ p.val) ^ (1 / p.val) :=
        (hrecover _ hrho).symm
      _ = (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
          (a + (i + 1)) ^ p.val) ^ (1 / p.val) := congrArg (fun x : ℝ => x ^ (1 / p.val)) hpow
      _ = PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
          (a + (i + 1)) := hrecover _ hradpos
  have hintrinsicTime : PParabolic.intrinsicTime j =
      PParabolic.Capacity.Necessity.dyadicTime (a + (i + 1)) := by
    rw [hidx]
    simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have hsourceeq : PParabolic.intrinsicRadius p j
      (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i) hqpos =
      PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p.val K d i)
        (a + (i + 1)) := by
    unfold PParabolic.intrinsicRadius PParabolic.Capacity.Necessity.intrinsicRadius
    rw [hintrinsicTime]
  exact hinjRadius.trans hsourceeq.symm
end Wiener.Necessity
end


public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency Wiener.Capacity Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty Wiener.PotentialTheory MeasureTheory
open scoped Topology BigOperators ENNReal

/-- Reference thresholds for the previously chosen source family. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_singular_reference_thresholds_for_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p)
    (_hscale : T.scale = Classical.choose
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    (_hthreshold : T.threshold = Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))))
    (N m : ℕ)
    (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (hne : ∃ i, 0 < d i)
    (hO : ∀ i, i ≤ m-N → IsCompact (O i))
    (hL : ∀ i, i ≤ m-N → IsCompact (L i))
    (htime : ∀ i, i ≤ m-N → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2))
    (hsupport : ∀ i, i ≤ m-N → tsupport (ψ i) ⊆ O i ∪ L i)
    (hq : ∀ i, i ≤ m-N → 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val
      (2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)) d i) :
    let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let base : ℤ := (N:ℤ)-1
    let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
    ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
      bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
      (∀ i, i ≤ m-N → ∃ hqi : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
        ρ i = PParabolic.intrinsicRadius p (N+i)
          (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hqi) ∧
      ∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
        b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
        T.theta ⊆ PParabolic.euclideanBall Rref ×ˢ Ioi b ∧
        (∀ i, i ≤ m-N → O i ∪ L i ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
          Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
            PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
        (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
          Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
            PParabolic.euclideanBall Rref ×ˢ Ioo b c) := by
  let K : ℝ := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  have hK : 0 < K := by dsimp [K,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  obtain ⟨Rmin,bmax,c,hRm,hbm,hc,hbm10,href⟩ := Wiener.Necessity.singular_family_uniform_reference
    T.theta T.isBounded N (m-N) p.val K p.pos hp2 hK d hd hs hne O L hO hL htime
  refine ⟨Rmin,bmax,c,hRm,hbm,hc,hbm10,?_,?_⟩
  · intro i hi
    have hiq := hq i hi
    have hidx : (N:ℤ)-1+(i+1) = ((N+i:ℕ):ℤ) := by push_cast; omega
    exact ⟨hiq, Wiener.Necessity.regularized_source_wider_radius_identity p hp2 ((N:ℤ)-1) K hK d hd hs hne i (N+i) hidx hiq⟩
  · intro Rref b hRref hb
    obtain ⟨hb10,hbc,hΘ,hsets,hcyl,hiter⟩ := href Rref b hRref hb
    exact ⟨hb10,hbc,hΘ,hsets,fun i hi => (hsupport i hi).trans (hsets i hi),hcyl,hiter⟩

/-- Penalization for the same fixed obstacle family and its already fixed
reference thresholds. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_singular_ambient_penalty_for_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p)
    (_hscale : T.scale = Classical.choose
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    (_hthreshold : T.threshold = Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))))
    (a : ℝ) (ha : 0 < a) (N m : ℕ) (d : ℕ → ℝ)
    (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hfamily : ∀ i, i ≤ m-N → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
      HasCompactSupport (ψ i) ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a)
    (Rmin bmax c : ℝ) (hRmin : 0 < Rmin) (hbmax : bmax < 0) (hc : 0 < c)
    (hwindow : let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
      let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
        (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
      ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
        b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧ T.theta ⊆ PParabolic.euclideanBall R ×ˢ Ioi b ∧
        (∀ i, i ≤ m-N → O i ∪ L i ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
          Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
          Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c)) :
    ∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
      ∀ c' : ℝ, 0 < c' →
        (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c') →
        let I := Finset.range (m-N+1)
        let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
        let ψmax := I.sup' hI ψ
        ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b,
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          (∀ j t (ht : b < t), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            (PParabolic.Analysis.isOpen_euclideanBall Rref) (PParabolic.Analysis.isBounded_euclideanBall Rref) hpE ht 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j t ht)) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
          (∀ j t (ht : b < t), ContinuousOn (u j) (closure (PParabolic.euclideanBall Rref) ×ˢ Icc b t) ∧
            (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t, (fun x => u j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j t ht) s : PParabolic.Space n → ℝ))) ∧
          (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder Rref b → 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1)) (u j) (G j)) ∧
          ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1)),
            (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1),
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
            ∫ z, ((j+1:ℕ):ℝ) * max (ψmax z-u j z) 0 * φ.val z
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1)) := by
  classical
  intro Rref b hRref hb c' hc' hsupport'
  let I := Finset.range (m-N+1)
  let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let V : ℕ → Set (PParabolic.Space n × ℝ) := fun i => tsupport (ψ i)
  have _hb_fixed := (hwindow Rref b hRref hb).2.1
  have _hc_fixed := hc
  have hbneg : b < 0 := lt_of_le_of_lt hb hbmax
  have hbcp : b < c' := lt_trans hbneg hc'
  have hRpos : 0 < Rref := lt_of_lt_of_le hRmin hRref
  have hψdata : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ V i ∪ ∅ ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i hi
    have hi' : i ≤ m-N := by simpa [I,Finset.mem_range,Nat.lt_succ_iff] using hi
    obtain ⟨hsm,hcompact,hbound⟩ := hfamily i hi'
    exact ⟨hsm,hcompact,by simp [V],hbound⟩
  have href' : ∀ i ∈ I, V i ∪ ∅ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b c' := by
    intro i hi
    have hi' : i ≤ m-N := by simpa [I,Finset.mem_range,Nat.lt_succ_iff] using hi
    simpa only [V,union_empty,PParabolic.spaceTimeCylinder] using hsupport' i hi'
  obtain ⟨_hψ,_hcψ,_hsψ,_hψbounds,hpE,paths,u,_f,_U,G,_H,_μ,ν,_B,_C,h⟩ :=
    PParabolic.Capacity.Internal.Necessity.necessity_finite_max_potentials_use_source hn p (Or.inl ⟨hpc,hp2⟩)
      Rref hRpos b c' a hbcp ha.le I hI ψ V (fun _ => ∅) hψdata href'
  have hmain := h.1
  have hevol := hmain.1
  have hcont := hmain.2.2.1
  have hrep := hmain.2.2.2.1
  have hbounds := hmain.2.2.2.2.1
  have hpenalty := hmain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hpE,paths,u,G,hevol,hcont,hrep,hbounds,?_,?_⟩
  · intro j
    exact (hpenalty j).1
  intro j φ
  have hh := hpenalty j
  exact (hh.2.1 φ).trans (hh.2.2 φ).symm

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency Wiener.Capacity Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty Wiener.PotentialTheory MeasureTheory
open scoped Topology BigOperators ENNReal

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_singular_reference_thresholds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
      ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 → ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ ξ : ℝ, 0 < ξ → (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j) + ξ < ε*a →
      ∃ (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
        (R : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ i, 0 ≤ d i) ∧ (∀ i, m-N < i → d i = 0) ∧
        (∀ i, i ≤ m-N → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (N+i) < d i) ∧
        Summable d ∧ (∃ i, 0 < d i) ∧
        (∑' i, d i) ≤ (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j)+ξ ∧
        (∑' i, d i) < ε*a ∧ R0 < R ∧
        (∀ i, i ≤ m-N →
          let j := N+i
          let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
          let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
          IsCompact (O i) ∧ IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
          E ⊆ interior (O i) ∪ interior (L i) ∧
          L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
            z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
          (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L i = ∅) ∧
          O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) ∧
          let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
          ∃ (hq : 0 < q) (hOc : IsCompact (O i))
            (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)),
            let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq with
              compactSet := O i, isCompact := hOc, subset := hOQ }
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
            ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i)).toReal ≤
              2*T.threshold*q*ρ^n ) ∧
        let base : ℤ := (N:ℤ)-1
        let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
        let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
          (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
        ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
          bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
          (∀ i, i ≤ m-N →
            ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
              ρ i = PParabolic.intrinsicRadius p (N+i)
                (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq) ∧
          ∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
            b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
            T.theta ⊆ PParabolic.euclideanBall Rref ×ˢ Ioi b ∧
            (∀ i, i ≤ m-N → O i ∪ L i ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
            (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
            (∀ i, i ≤ m-N → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
              Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
                PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
            (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
              Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
                PParabolic.euclideanBall Rref ×ˢ Ioo b c) := by
  classical
  dsimp only
  obtain ⟨ε,hε,hsource⟩ := Wiener.Necessity.potential_singular_outer_obstacles hn p hpc hp2
  refine ⟨ε,hε,?_⟩
  intro T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  obtain ⟨d,O,L,R,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hR,hfamily⟩ :=
    hsource T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  refine ⟨d,O,L,R,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hR,hfamily,?_⟩
  have hO : ∀ i, i ≤ m-N → IsCompact (O i) := fun i hi => (hfamily i hi).1
  have hL' : ∀ i, i ≤ m-N → IsCompact (L i) := fun i hi => (hfamily i hi).2.1
  have htime : ∀ i, i ≤ m-N → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) := by
    intro i hi z hz
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,hband,_hempty,hgeom,_hrest⟩ := hfamily i hi
    rcases hz with hzO | hzL
    · have h := (hgeom hzO).2
      exact ⟨h.1.le,h.2.le⟩
    · exact (hband hzL).2
  have hsupp : ∀ i, i ≤ m-N → tsupport (ψ i) ⊆ O i ∪ L i := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,_hsm,_hcompact,
      _hbound,_hnear,hsupport,_hspatial,_hcap⟩ := hfamily i hi
    exact hsupport
  have hq : ∀ i, i ≤ m-N → 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val
      (2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)) d i := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,_hsm,_hcompact,
      _hbound,_hnear,_hsupport,_hspatial,hcap⟩ := hfamily i hi
    exact hcap.choose
  exact PParabolic.Boundary.Internal.Necessity.potential_singular_reference_thresholds_for_family hn p hpc hp2 T hL hC N m d O L ψ
    hd hs hne hO hL' htime hsupp hq

private theorem potential_singular_ambient_penalty {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
      ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 → ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ ξ : ℝ, 0 < ξ → (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j) + ξ < ε*a →
      ∃ (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
        (R : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ i, 0 ≤ d i) ∧ (∀ i, m-N < i → d i = 0) ∧
        (∀ i, i ≤ m-N → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (N+i) < d i) ∧
        Summable d ∧ (∃ i, 0 < d i) ∧
        (∑' i, d i) ≤ (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j)+ξ ∧
        (∑' i, d i) < ε*a ∧ R0 < R ∧
        (∀ i, i ≤ m-N →
          let j := N+i
          let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
          let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
          IsCompact (O i) ∧ IsCompact (L i) ∧
          PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
          E ⊆ interior (O i) ∪ interior (L i) ∧
          L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
            z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
          (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L i = ∅) ∧
          O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) ∧
          let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
          ∃ (hq : 0 < q) (hOc : IsCompact (O i))
            (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)),
            let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq with
              compactSet := O i, isCompact := hOc, subset := hOQ }
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
            ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i)).toReal ≤
              2*T.threshold*q*ρ^n ) ∧
        let base : ℤ := (N:ℤ)-1
        let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
        let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
          (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
        ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
          bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
          (∀ i, i ≤ m-N →
            ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
              ρ i = PParabolic.intrinsicRadius p (N+i)
                (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq) ∧
          ∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
            b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
            T.theta ⊆ PParabolic.euclideanBall Rref ×ˢ Ioi b ∧
            (∀ i, i ≤ m-N → O i ∪ L i ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
            (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
            (∀ i, i ≤ m-N → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
              Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
                PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
            (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
              Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
                PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
            ∀ c' : ℝ, 0 < c' →
              (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c') →
              let I := Finset.range (m-N+1)
              let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
              let ψmax := I.sup' hI ψ
              ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
              ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b,
              ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
              ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                (∀ j t (ht : b < t), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
                  (PParabolic.Analysis.isOpen_euclideanBall Rref) (PParabolic.Analysis.isBounded_euclideanBall Rref) hpE ht 0
                  (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j t ht)) ∧
                (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
                (∀ j t (ht : b < t),
                  ContinuousOn (u j) (closure (PParabolic.euclideanBall Rref) ×ˢ Icc b t) ∧
                  (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
                    (fun x => u j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)]
                      (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j t ht) s : PParabolic.Space n → ℝ))) ∧
                (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder Rref b → 0 ≤ u j z ∧ u j z ≤ a) ∧
                (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1)) (u j) (G j)) ∧
                (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
                    (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1)),
                  (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1),
                    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
                  ∫ z, ((j+1:ℕ):ℝ) * max (ψmax z-u j z) 0 * φ.val z
                    ∂MeasureTheory.volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c'+1))) := by
  classical
  dsimp only
  obtain ⟨ε,hε,hsource⟩ := PParabolic.Boundary.Internal.Necessity.potential_singular_reference_thresholds hn p hpc hp2
  refine ⟨ε,hε,?_⟩
  intro T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  obtain ⟨d,O,L,R,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hR,hfamily,
    Rmin,bmax,c,hRm,hbm,hc,hbm10,hradius,href⟩ :=
    hsource T hL hC a R0 ha hR0 N m hN hm ξ hξ hsmall
  refine ⟨d,O,L,R,ψ,hd,hzero,hω,hs,hne,hbudget,hsmallD,hR,hfamily,
    Rmin,bmax,c,hRm,hbm,hc,hbm10,hradius,?_⟩
  have hψ : ∀ i, i ≤ m-N → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
      HasCompactSupport (ψ i) ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,hsm,hcompact,
      hbound,_hnear,_hsupport,_hspatial,_hcap⟩ := hfamily i hi
    exact ⟨hsm,hcompact,hbound⟩
  have hpenalty := PParabolic.Boundary.Internal.Necessity.potential_singular_ambient_penalty_for_family hn p hpc hp2
    T hL hC a ha N m d O L ψ hψ Rmin bmax c hRm hbm hc href
  intro Rref b hRref hb
  obtain ⟨hb10,hbc,hΘ,hsets,hsupport,hcyl,hiter⟩ := href Rref b hRref hb
  exact ⟨hb10,hbc,hΘ,hsets,hsupport,hcyl,hiter,hpenalty Rref b hRref hb⟩
end Wiener.Necessity
end
