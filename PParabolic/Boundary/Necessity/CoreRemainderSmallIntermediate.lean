/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IntrinsicCapacityChoices
public import PParabolic.Boundary.Necessity.TracesAndIntrinsicTerms
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacityEmpty
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- The intermediate-radius increment is the inverse of the source intrinsic radius. -/
private theorem necessity_intermediate_intrinsic_inverse
    (n : ℕ) (p a b R : ℝ) (j : ℤ) (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hlow : PParabolic.Capacity.Necessity.intrinsicRadius p b j ≤ R)
    (hupp : R ≤ a^((p-2)/p)*(PParabolic.Capacity.Necessity.dyadicTime j)^(1/p)) :
    let s := PParabolic.Capacity.Necessity.dyadicTime j
    let q := (R^p/s)^(1/(p-2))
    0 < q ∧ b ≤ q ∧ q ≤ a ∧ PParabolic.Capacity.Necessity.intrinsicRadius p q j = R ∧
    q*R^n = R^((n:ℝ)+p/(p-2))*s^(-1/(p-2)) := by
  dsimp only
  let s := PParabolic.Capacity.Necessity.dyadicTime j
  let q := (R^p/s)^(1/(p-2))
  have hs : 0 < s := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p-2 := by linarith
  have hq : 0 < q := Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hR _) hs) _
  have hqpow : q^(p-2) = R^p/s := by
    dsimp [q]
    rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hR.le _) hs.le)]
    rw [show (1/(p-2))*(p-2)=1 by field_simp]
    exact Real.rpow_one _
  have hrqpow : PParabolic.Capacity.Necessity.intrinsicRadius p q j ^ p = R^p := by
    rw [PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p q j hp0 hq]
    change q^(p-2)*s = R^p
    rw [hqpow]
    field_simp
  have hrq : PParabolic.Capacity.Necessity.intrinsicRadius p q j = R :=
    (Real.rpow_left_inj (PParabolic.Capacity.Necessity.intrinsicRadius_pos p q j hq).le hR.le hp0.ne').mp hrqpow
  have hbq : b ≤ q := by
    apply (Real.rpow_le_rpow_iff hb.le hq.le hpm).mp
    have hl := Real.rpow_le_rpow (PParabolic.Capacity.Necessity.intrinsicRadius_pos p b j hb).le hlow hp0.le
    rw [PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p b j hp0 hb,← hrqpow,
      PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p q j hp0 hq] at hl
    exact le_of_mul_le_mul_right hl hs
  have hupper_eq : a^((p-2)/p)*s^(1/p) = PParabolic.Capacity.Necessity.intrinsicRadius p a j := by
    unfold PParabolic.Capacity.Necessity.intrinsicRadius
    change a^((p-2)/p)*s^(1/p) = (a^(p-2)*s)^(1/p)
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hs.le,← Real.rpow_mul ha.le]
    congr 1
    ring
  have hqa : q ≤ a := by
    have hu : R ≤ PParabolic.Capacity.Necessity.intrinsicRadius p a j := by rw [← hupper_eq]; exact hupp
    have hpowers := Real.rpow_le_rpow hR.le hu hp0.le
    rw [← hrqpow,PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p q j hp0 hq,
      PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p a j hp0 ha] at hpowers
    apply (Real.rpow_le_rpow_iff hq.le ha.le hpm).mp
    exact le_of_mul_le_mul_right hpowers hs
  refine ⟨hq,hbq,hqa,hrq,?_⟩
  change (R^p/s)^(1/(p-2))*R^n = R^((n:ℝ)+p/(p-2))*s^(-1/(p-2))
  rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hs.le, ← Real.rpow_mul hR.le,
    show (-1:ℝ)/(p-2) = -(1/(p-2)) by ring, Real.rpow_neg hs.le,
    ← Real.rpow_natCast]
  have he : p*(1/(p-2))+(n:ℝ) = (n:ℝ)+p/(p-2) := by ring
  rw [← he, Real.rpow_add hR]
  ring

/-- In the intermediate-radius range the source supremum gives the failed test
at the inverse intrinsic increment, including the exact power identity. -/
private theorem necessity_intermediate_failed_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a b R : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j)
    (hωb : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < b)
    (_hba : b < a) (hR : 0 < R)
    (hlow : PParabolic.Capacity.Necessity.intrinsicRadius p.val b (j : ℤ) ≤ R)
    (hupp : R ≤ a^((p.val-2)/p.val)*(PParabolic.Capacity.Necessity.dyadicTime (j : ℤ))^(1/p.val)) :
    let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
    let q := (R^p.val/s)^(1/(p.val-2))
    ∃ hq : 0 < q,
      b ≤ q ∧ q ≤ a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < q ∧
      PParabolic.intrinsicRadius p j q hq = R ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq ≤
        T.threshold * q * R^n ∧
      q*R^n = R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2)) := by
  classical
  have hω0 : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
    change 0 ≤ sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∪ {0})
    have hB : BddAbove
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
        exact hqa
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  have hb : 0 < b := hω0.trans_lt hωb
  obtain ⟨hq,hbq,hqa,hr,heq⟩ := necessity_intermediate_intrinsic_inverse n p.val a b R
    (j : ℤ) hp ha hb hR hlow hupp
  have hωq := hωb.trans_le hbq
  have hh := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p (Or.inr hp) T a ha j hj _ hq hqa hωq
  refine ⟨hq,hbq,hqa,hωq,hh.2.trans hr,?_,heq⟩
  rw [hh.2,hr] at hh
  exact hh.1

/-- The original truncated outer remainder in the intermediate range is
contained in the intrinsic compact used in the failed test. -/
private theorem necessity_intermediate_remainder_inclusion {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a b R R0 : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j)
    (hωb : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < b)
    (hba : b < a) (hR : 0 < R)
    (hlow : PParabolic.Capacity.Necessity.intrinsicRadius p.val b (j : ℤ) ≤ R)
    (hupp : R ≤ a^((p.val-2)/p.val)*(PParabolic.Capacity.Necessity.dyadicTime (j : ℤ))^(1/p.val)) :
    let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
    let q := (R^p.val/s)^(1/(p.val-2))
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Set.Icc (-4*s) (-2*s))
    let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E (PParabolic.Capacity.Necessity.intrinsicRadius p.val b (j : ℤ))
    ∃ hq : 0 < q,
      b ≤ q ∧ q ≤ a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < q ∧
      PParabolic.intrinsicRadius p j q hq = R ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq ≤ T.threshold*q*R^n ∧
      q*R^n = R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2)) ∧
      F ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (Set.univ : Set ℝ)) ⊆
        PParabolic.intrinsicTestSet T j q hq := by
  obtain ⟨hq,hbq,hqa,hωq,hr,hcap,heq⟩ :=
    necessity_intermediate_failed_test hn p hp T a b R ha j hj hωb hba hR hlow hupp
  refine ⟨hq,hbq,hqa,hωq,hr,hcap,heq,?_⟩
  have hsub := (PParabolic.Boundary.Internal.Necessity.source_innerCore_in_intrinsicCompact_and_failed_test
    hn p (Or.inr hp) T a ha j hj R0 _ hq hqa hωq).1
  intro z hz
  apply hsub
  refine ⟨hz.1.1,?_⟩
  rw [hr]
  exact hz.2.1

/-- Transfer the original failed-test bound to the same truncated remainder
in the whole-space reference. -/
private theorem necessity_intermediate_remainder_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a b R R0 : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j)
    (hωb : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < b)
    (hba : b < a) (hR : 0 < R)
    (hlow : PParabolic.Capacity.Necessity.intrinsicRadius p.val b (j : ℤ) ≤ R)
    (hupp : R ≤ a^((p.val-2)/p.val)*(PParabolic.Capacity.Necessity.dyadicTime (j : ℤ))^(1/p.val)) :
    let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
    let q := (R^p.val/s)^(1/(p.val-2))
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Set.Icc (-4*s) (-2*s))
    let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E (PParabolic.Capacity.Necessity.intrinsicRadius p.val b (j : ℤ))
    let H := F ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (Set.univ : Set ℝ))
    ∃ (hq : 0 < q) (hH : IsCompact H),
      b ≤ q ∧ q ≤ a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < q ∧
      PParabolic.intrinsicRadius p j q hq = R ∧
      H ⊆ PParabolic.intrinsicTestSet T j q hq ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq ≤ T.threshold*q*R^n ∧
      T.threshold*q*R^n = T.threshold*(R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2))) ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ H a hH ha).toReal ≤
        T.threshold*(R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2))) := by
  obtain ⟨hq,hbq,hqa,hωq,hr,hcap,heq,hsubset⟩ :=
    necessity_intermediate_remainder_inclusion hn p hp T a b R R0 ha j hj hωb hba hR hlow hupp
  let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
  let q := (R^p.val/s)^(1/(p.val-2))
  let E : Set (PParabolic.Space n × ℝ) := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Set.Icc (-4*s) (-2*s))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E (PParabolic.Capacity.Necessity.intrinsicRadius p.val b (j : ℤ))
  let H := F ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (Set.univ : Set ℝ))
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed (r : ℝ) : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} :=
    isClosed_le hlen continuous_const
  have hE : IsClosed E := T.isOpen.isClosed_compl.inter ((hclosed R0).prod isClosed_Icc)
  have hF : IsClosed F := hE.inter (isClosed_le continuous_const (hlen.comp continuous_fst))
  have hHclosed : IsClosed H := hF.inter ((hclosed R).prod isClosed_univ)
  have hsub : H ⊆ d.compactSet := hsubset
  have hH : IsCompact H := d.isCompact.of_isClosed_subset hHclosed hsub
  have hHQ : H ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) d.bottom d.top :=
    hsub.trans d.subset
  have hwhole := PParabolic.Boundary.Internal.Necessity.necessity_whole_space_domain_capacity_use_source hn p hp d.radius d.bottom d.top a
    d.radius_pos d.bottom_lt_top ha H hH hHQ
  have hmono := (PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p (Or.inr hp) d H hH hsub).1
  have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp) d).2.2.2.2.1
  have hreal := ENNReal.toReal_mono hfin.ne hmono
  have hcap' : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal ≤ T.threshold*q*R^n := by
    simpa only [d,q,s,PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity,PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a] using hcap
  have hbound := hwhole.2.trans (hreal.trans hcap')
  refine ⟨hq,hH,hbq,hqa,hωq,hr,hsubset,hcap,?_,?_⟩
  · rw [mul_assoc,heq]
  · exact hbound.trans_eq (by rw [mul_assoc,heq])



/-- Below the source splitting radius the remainder section is empty. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_small_remainder_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (E : Set (PParabolic.Space n × ℝ)) (ρ R : ℝ) (hR : R < ρ) :
    let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
    let H := F ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (Set.univ : Set ℝ))
    H = ∅ ∧ ∃ hH : IsCompact H,
      PParabolic.wholeSpaceCapacity hn p H a hH ha = 0 := by
  dsimp only
  have hempty : PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (Set.univ : Set ℝ)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hρ : ρ ≤ PParabolic.spatialLength z.1 := hz.1.2
    have hr : PParabolic.spatialLength z.1 ≤ R := hz.2.1
    exact (not_le_of_gt hR) (hρ.trans hr)
  refine ⟨hempty, ?_⟩
  rw [hempty]
  exact ⟨isCompact_empty, PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_empty hn p a ha⟩

/-- The small and intermediate radius ranges of the source remainder paragraph. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_remainder_small_and_intermediate {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a b R R0 : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j)
    (hωb : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < b)
    (hba : b < a) (hR : 0 < R) :
    let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
    let ρ := PParabolic.Capacity.Necessity.intrinsicRadius p.val b (j : ℤ)
    let q := (R^p.val/s)^(1/(p.val-2))
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Set.Icc (-4*s) (-2*s))
    let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
    let H := F ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (Set.univ : Set ℝ))
    (R < ρ → H = ∅ ∧ ∃ hH : IsCompact H,
      PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ H a hH ha = 0) ∧
    (ρ ≤ R → R ≤ a^((p.val-2)/p.val)*s^(1/p.val) →
      ∃ (hq : 0 < q) (hH : IsCompact H),
        b ≤ q ∧ q ≤ a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j < q ∧
        PParabolic.intrinsicRadius p j q hq = R ∧
        H ⊆ PParabolic.intrinsicTestSet T j q hq ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq ≤ T.threshold*q*R^n ∧
        T.threshold*q*R^n = T.threshold*(R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2))) ∧
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ H a hH ha).toReal ≤
          T.threshold*(R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2)))) := by
  constructor
  · intro hsmall
    exact PParabolic.Boundary.Internal.Necessity.necessity_small_remainder_capacity hn ⟨p,hp⟩ a ha _ _ R hsmall
  · intro hlow hupp
    exact Wiener.Necessity.necessity_intermediate_remainder_bound hn p hp T a b R R0 ha j hj hωb hba hR hlow hupp

end Wiener.Necessity
