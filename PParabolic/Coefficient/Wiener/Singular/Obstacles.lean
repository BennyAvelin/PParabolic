/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Singular.Definitions
import PParabolic.Boundary.Necessity.RegularizedNeighboringBounds
import PParabolic.Coefficient.Wiener.Singular.Scales
import PParabolic.Coefficient.Wiener.Singular.Trials
import PParabolic.Coefficient.Equation.SourceRestriction
import PParabolic.Coefficient.Penalty.Approximation
import PParabolic.Coefficient.Penalty.Basic

/-! Fixed compact neighborhoods and cutoffs for the singular local source bound. -/

public section

set_option autoImplicit false

open Set Filter
open scoped BigOperators Topology
open PParabolic.Capacity.Necessity (dyadicTime intrinsicRadius_pos regularizationAlpha
  regularizationGamma)
open PParabolic.Capacity.Internal.Necessity (regularizedWiderRadius regularizedIntrinsicQ)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The radius determined by the trial height is the prescribed wider radius. -/
private theorem trial_radius_eq (p : Exponent) (hp₂ : p.val < 2) (j : ℕ)
    (w q : ℝ) (hw : 0 < w) (hq : 0 < q)
    (htrial : q = (dyadicTime (j : ℤ) / w ^ p.val) ^ (1 / (2 - p.val))) :
    intrinsicRadius p j q hq = w := by
  have htime : intrinsicTime j = dyadicTime (j : ℤ) := by
    simp only [intrinsicTime, dyadicTime, inv_pow, Int.cast_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hs : 0 < intrinsicTime j := by unfold intrinsicTime; positivity
  have hqpow : q ^ (2 - p.val) = intrinsicTime j / w ^ p.val := by
    rw [htrial, ← htime, one_div]
    exact Real.rpow_inv_rpow (div_nonneg hs.le (Real.rpow_nonneg hw.le _))
      (sub_pos.mpr hp₂).ne'
  have hqneg : q ^ (p.val - 2) = (intrinsicTime j / w ^ p.val)⁻¹ := by
    rw [show p.val - 2 = -(2 - p.val) by ring, Real.rpow_neg hq.le, hqpow]
  rw [intrinsicRadius, hqneg, inv_div, div_mul_cancel₀ _ hs.ne', one_div,
    Real.rpow_rpow_inv hw.le p.pos.ne']

set_option linter.unusedVariables false in
/-- Fixed inner and outer neighborhoods, smooth height cutoffs and one trial reference
for the whole singular tail. -/
theorem singular_fixed_neighborhoods (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar
      hL hC a ha ⟨N+i, by omega⟩ < d i) (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a) :
    let b := regularizedTail p N K d;
    let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
    let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
    ∃ (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
      (ψ : ℕ → Space n × ℝ → ℝ),
      (∀ i ∈ I, (∃ (hqi : 0 < q i) (hqai : q i ≤ a),
        (inner i).toReferenceCylinder = (CapacityDatum.ofBall
          (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha
            ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i) ∧
      (∃ Rstar > (0 : ℝ), ∀ i ∈ I, (inner i).compactSet ∪ outer i ⊆
        (euclideanBall Rstar ×ˢ univ)) ∧
      ∃ Q : ReferenceCylinder n, Q.bottom < -10 * intrinsicTime N ∧
        (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) := by
  classical
  intro b w q
  let k (i : ℕ) : ℤ := (N : ℤ) - 1 + (i : ℤ)
  let r (i : ℕ) : ℝ := Capacity.Necessity.intrinsicRadius p.val (b (k i)) (k i)
  let s (i : ℕ) : ℝ := intrinsicTime (N + i)
  let j (i : ℕ) : {j : ℕ // 0 < j} := ⟨N + i, by omega⟩
  let E (i : ℕ) : Set (Space n × ℝ) := Θ.carrierᶜ ∩
    (closure (euclideanBall R₀) ×ˢ Icc (-4 * s i) (-2 * s i))
  let C (i : ℕ) := E i ∩ {z | spatialLength z.1 ≤ w i}
  let F (i : ℕ) := E i ∩ {z | w i ≤ spatialLength z.1}
  let J (i : ℕ) := Icc (-9 * s i / 2) (-3 * s i / 2)
  have hk (i : ℕ) : (N : ℤ) - 1 ≤ k i := by dsimp [k]; omega
  obtain ⟨hb, _, htrial, hdom⟩ := regularize_sequence hn p hp hp₂ N K hK d hd hds hdpos
  have hw (i : ℕ) : w i = 2 * r i := (htrial i).1
  have hr (i : ℕ) : 0 < r i := intrinsicRadius_pos p.val _ _ (hb _ (hk i)).1
  have hwpos (i : ℕ) : 0 < w i := by
    rw [hw]
    exact mul_pos (by norm_num) (hr i)
  have hs (i : ℕ) : 0 < s i := by dsimp [s, intrinsicTime]; positivity
  have hsbound (i : ℕ) : s i ≤ intrinsicTime N := by
    dsimp only [s, intrinsicTime]
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨hratio, hratio₁, _⟩ := iteration_radius_ratio hn p hp hp₂ N b
    (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2)
  have hranti : Antitone r := by
    apply antitone_nat_of_succ_le
    intro i
    have hnext : k (i + 1) = k i + 1 := by dsimp [k]; omega
    apply (div_le_one (hr i)).mp
    rw [show r (i + 1) / r i =
        Capacity.Necessity.intrinsicRadius p.val (b (k i + 1)) (k i + 1) /
          Capacity.Necessity.intrinsicRadius p.val (b (k i)) (k i) by simp only [r, hnext]]
    exact ((hratio (k i) (hk i)).2.trans hratio₁.le)
  have hwbound (i : ℕ) : w i ≤ w 0 := by
    rw [hw i, hw 0]
    exact mul_le_mul_of_nonneg_left (hranti (Nat.zero_le i)) (by norm_num)
  have hγ : 0 < regularizationGamma p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hα : 0 < regularizationAlpha p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hα₁ : regularizationAlpha p.val < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hp₂)))
  have hbupper (i : ℕ) : b (k i) ≤ K * ∑' l, d l := by
    change regularizedTail p N K d (k i) ≤ K * ∑' l, d l
    rw [regularized_tail_formula hn p hp hp₂ N K hK d hd hds hdpos _ (hk i)]
    let weight (l : ℕ) := regularizationAlpha p.val ^ (k i - ((N : ℤ) + (l : ℤ))).natAbs
    have hweight (l : ℕ) : weight l * d l ≤ d l :=
      mul_le_of_le_one_left (hd l) (pow_le_one₀ hα.le hα₁.le)
    have hrow : Summable (fun l : ℕ => weight l * d l) :=
      hds.of_nonneg_of_le (fun l => mul_nonneg (pow_nonneg hα.le _) (hd l)) hweight
    exact mul_le_mul_of_nonneg_left (hrow.tsum_le_tsum hweight hds) hK.le
  have hqeq (i : ℕ) : q i = regularizationGamma p.val * b (k i) := (htrial i).2.2
  have hqi (i : ℕ) : 0 < q i := hqeq i ▸ mul_pos hγ (hb _ (hk i)).1
  have hqa (i : ℕ) : q i < a := calc
    q i = regularizationGamma p.val * b (k i) := hqeq i
    _ ≤ regularizationGamma p.val * (K * ∑' l, d l) :=
      mul_le_mul_of_nonneg_left (hbupper i) hγ.le
    _ ≤ regularizationGamma p.val * (K * (ε * a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hK.le) hγ.le
    _ = (regularizationGamma p.val * K * ε) * a := by simp only [mul_assoc]
    _ < a := by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall ha
  have hrad (i : ℕ) : intrinsicRadius p (N+i) (q i) (hqi i) = w i := by
    apply trial_radius_eq p hp₂ (N+i) (w i) (q i) (hwpos i) (hqi i)
    simpa only [Int.natCast_add] using (htrial i).2.1
  let R : ℝ := max (8 * L * w 0) (R₀ + 1) + 1
  have hRL : 8 * L * w 0 < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hR₀R : R₀ + 1 < R := (le_max_right _ _).trans_lt (lt_add_one _)
  have hR : 0 < R := by linarith only [hR₀, hR₀R]
  have hsN : 0 < intrinsicTime N := by simpa only [s, Nat.add_zero] using hs 0
  let Q : ReferenceCylinder n :=
    ⟨ReferenceDomain.ofBall R hR, -11 * intrinsicTime N, 2 * intrinsicTime N,
      by linarith only [hsN]⟩
  have hE (i : ℕ) : IsCompact (E i) :=
    ((Analysis.isBounded_euclideanBall (n := n) R₀).isCompact_closure.prod
      isCompact_Icc).of_isClosed_subset
      (Θ.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)) inter_subset_right
  have hEball : closure (euclideanBall (n := n) R₀) ⊆ euclideanBall (R₀ + 1) := by
    have hclosed : closure (euclideanBall (n := n) R₀) ⊆ {x | spatialLength x ≤ R₀} :=
      closure_minimal (fun _ hx => (show spatialLength _ < R₀ from hx).le)
        (isClosed_le Analysis.continuous_spatialLength continuous_const)
    exact fun x hx => (show spatialLength x ≤ R₀ from hclosed hx).trans_lt (lt_add_one _)
  have hinner (i : ℕ) : ∃ D : CapacityDatum n, i ∈ I →
      D.toReferenceCylinder = (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier
        Θ.isOpen L hL a ha (j i) (q i) (hqi i) (hqa i).le)).toReferenceCylinder ∧
      D.height = a ∧ C i ⊆ interior D.compactSet ∧
      D.compactSet ⊆ euclideanBall (2 * w i) ×ˢ J i ∧
      (C i = ∅ → D.compactSet = ∅) ∧
      parabolicCapacity hn p hp ν Λ ν₁ A D ≤ 2 * Cstar * q i * (w i)^n := by
    by_cases hi : i ∈ I
    · have hfail : intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
          a ha (j i) < q i :=
        (habove i hi).trans_le ((le_add_of_nonneg_right (a := d i) (hd i)).trans
          (by simpa only [two_mul] using hdom hKlarge i))
      obtain ⟨D, hD⟩ := enlarge_inner_trial hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC
        Θ hzero a ha R₀ hR₀ (j i) (q i) (w i) (hqi i) (hqa i) (hrad i).symm hfail
      exact ⟨D, fun _ => hD⟩
    · exact ⟨⟨Q, a, ∅, ha, isCompact_empty, empty_subset _⟩, fun h => (hi h).elim⟩
  choose inner hinner using hinner
  have houter (i : ℕ) : ∃ D : Set (Space n × ℝ), IsCompact D ∧ F i ⊆ interior D ∧
      (F i = ∅ → D = ∅) ∧ D ⊆ {x | (3/2 : ℝ) * r i < spatialLength x} ×ˢ J i ∧
      D ⊆ {x | spatialLength x ≤ R₀ + 1} ×ˢ univ := by
    obtain ⟨D, hD, hcover, hloc, hempty⟩ :=
      enlarge_outer_piece hn p hp hp₂ Θ hzero R₀ hR₀ (j i) (r i) (hr i)
    rw [← hw i] at hcover hempty
    let B : Set (Space n × ℝ) := {x | spatialLength x ≤ R₀ + 1} ×ˢ univ
    have hB : IsClosed B :=
      (isClosed_le Analysis.continuous_spatialLength continuous_const).prod isClosed_univ
    have hF : F i ⊆ interior B := by
      apply (show F i ⊆ euclideanBall (R₀ + 1) ×ˢ univ from
        fun z hz => ⟨hEball hz.1.2.1, mem_univ z.2⟩).trans
      exact interior_maximal (fun z hz => ⟨(show spatialLength z.1 < R₀ + 1 from hz.1).le,
        hz.2⟩) ((Analysis.isOpen_euclideanBall _).prod isOpen_univ)
    refine ⟨D ∩ B, hD.inter_right hB, ?_, ?_, inter_subset_left.trans hloc, inter_subset_right⟩
    · rw [interior_inter]
      exact subset_inter hcover hF
    · intro he
      rw [hempty he, empty_inter]
  choose outer houter using houter
  have hψ (i : ℕ) : ∃ f : Space n × ℝ → ℝ, i ∈ I →
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, f z ∈ Icc 0 a) ∧
      E i ⊆ interior {z | f z = a} ∧ tsupport f ⊆ (inner i).compactSet ∪ outer i := by
    by_cases hi : i ∈ I
    · let U := interior (inner i).compactSet ∪ interior (outer i)
      have hU : IsOpen U := isOpen_interior.union isOpen_interior
      have hEU : E i ⊆ U := by
        intro z hz
        rcases le_total (spatialLength z.1) (w i) with h | h
        · exact Or.inl ((hinner i hi).2.2.1 ⟨hz, h⟩)
        · exact Or.inr ((houter i).2.1 ⟨hz, h⟩)
      obtain ⟨χ, hχ, _, hχU, hχ01, hnear⟩ :=
        Analysis.Internal.exists_smooth_compact_cutoff (hE i) hU hEU
      obtain ⟨V, hV, hEV, hVχ⟩ := eventually_nhdsSet_iff_exists.mp hnear
      refine ⟨fun z => a * χ z, fun _ => ⟨contDiff_const.mul hχ, ?_, ?_, ?_⟩⟩
      · intro z
        exact ⟨mul_nonneg ha.le (hχ01 z).1,
          (mul_le_mul_of_nonneg_left (hχ01 z).2 ha.le).trans_eq (mul_one _)⟩
      · refine hEV.trans (interior_maximal (fun z hz => ?_) hV)
        change a * χ z = a
        rw [hVχ z hz, mul_one]
      · exact (tsupport_mul_subset_right.trans hχU).trans
          (union_subset_union interior_subset interior_subset)
    · exact ⟨0, fun h => (hi h).elim⟩
  choose ψ hψ using hψ
  have hwide (i : ℕ) : 8 * L * w i < R :=
    (mul_le_mul_of_nonneg_left (hwbound i) (by linarith only [hL])).trans_lt hRL
  have hinnerR (i : ℕ) (hi : i ∈ I) :
      (inner i).compactSet ⊆ euclideanBall R ×ˢ (univ : Set ℝ) := by
    intro z hz
    have hx : spatialLength z.1 < 2 * w i := ((hinner i hi).2.2.2.1 hz).1
    have hscale : 2 * w i ≤ 8 * L * w i :=
      mul_le_mul_of_nonneg_right (by linarith only [hL]) (hwpos i).le
    exact ⟨hx.trans (hscale.trans_lt (hwide i)), mem_univ _⟩
  have houterR (i : ℕ) : outer i ⊆ euclideanBall R ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨((houter i).2.2.2.2 hz).1.trans_lt hR₀R, mem_univ _⟩
  refine ⟨inner, outer, ψ, ?_, ⟨R, hR, fun i hi => union_subset (hinnerR i hi) (houterR i)⟩,
    Q, ?_, ?_⟩
  · intro i hi
    obtain ⟨hQ, hh, hin, hloc, hempty, hcap⟩ := hinner i hi
    obtain ⟨hc, hout, hoempty, houterloc, _⟩ := houter i
    exact ⟨⟨hqi i, (hqa i).le, hQ⟩, hh, hloc, hcap, hin, hempty, hc, hout, hoempty,
      houterloc, hψ i hi⟩
  · change -11 * intrinsicTime N < -10 * intrinsicTime N
    linarith only [hsN]
  · intro i hi
    apply union_subset
    · rw [(hinner i hi).1]
      change closure (euclideanBall (8 * L * intrinsicRadius p (N+i) (q i) (hqi i)) ×ˢ
        Ioo (-5 * s i) (s i)) ⊆ cylinder Q
      rw [hrad i]
      have hclosed : IsClosed ({x : Space n | spatialLength x ≤ 8 * L * w i} ×ˢ
          Icc (-5 * s i) (s i)) :=
        (isClosed_le Analysis.continuous_spatialLength continuous_const).prod isClosed_Icc
      have hbox : closure (euclideanBall (n := n) (8 * L * w i) ×ˢ Ioo (-5 * s i) (s i)) ⊆
          {x | spatialLength x ≤ 8 * L * w i} ×ˢ Icc (-5 * s i) (s i) :=
        closure_minimal (fun z hz => ⟨(show spatialLength z.1 < 8 * L * w i from hz.1).le,
          Ioo_subset_Icc_self hz.2⟩) hclosed
      intro z hz
      have hx : spatialLength z.1 ≤ 8 * L * w i := (hbox hz).1
      have ht : z.2 ∈ Icc (-5 * s i) (s i) := (hbox hz).2
      change z ∈ euclideanBall R ×ˢ Ioo (-11 * intrinsicTime N) (2 * intrinsicTime N)
      exact ⟨hx.trans_lt (hwide i), by linarith only [ht.1, hs i, hsbound i],
        by linarith only [ht.2, hs i, hsbound i]⟩
    · intro z hz
      have ht : z.2 ∈ J i := ((houter i).2.2.2.1 hz).2
      change z ∈ euclideanBall R ×ˢ Ioo (-11 * intrinsicTime N) (2 * intrinsicTime N)
      exact ⟨(houterR i hz).1, by linarith only [ht.1, hs i, hsbound i],
        by linarith only [ht.2, hs i, hsbound i]⟩

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open Equation.LocalEnergy.Weak (HasEnergyOn)

/-- The finite maximum with zero is continuous and vanishes off the union of the supports. -/
private theorem finite_obstacle_properties (J : Finset ℕ)
    (ψ : ℕ → Space n × ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hcont : ∀ i ∈ J, Continuous (ψ i)) (hbound : ∀ i ∈ J, ∀ z, ψ i z ≤ a) :
    Continuous (finiteObstacle J ψ) ∧ (∀ z, finiteObstacle J ψ z ∈ Icc 0 a) ∧
      tsupport (finiteObstacle J ψ) ⊆ ⋃ i ∈ J, tsupport (ψ i) := by
  classical
  let values (F : Finset ℕ) (z : Space n × ℝ) : Set ℝ :=
    {v | ∃ i ∈ F, v = ψ i z} ∪ {0}
  have hz0 (F : Finset ℕ) (z : Space n × ℝ) : 0 ∈ values F z := Or.inr rfl
  have huv (F : Finset ℕ) (hF : F ⊆ J) (z : Space n × ℝ) :
      a ∈ upperBounds (values F z) := by
    rintro v (⟨i, hi, rfl⟩ | hv)
    · exact hbound i (hF hi) z
    · exact (mem_singleton_iff.mp hv).trans_le ha
  have hc (F : Finset ℕ) (hF : F ⊆ J) : Continuous (finiteObstacle F ψ) := by
    induction F using Finset.induction_on with
    | empty =>
      have he : finiteObstacle ∅ ψ = fun _ => 0 := by
        funext z
        simp [finiteObstacle]
      rw [he]
      exact continuous_const
    | @insert i F hi ih =>
      have hFJ : F ⊆ J := (Finset.subset_insert i F).trans hF
      have he (z : Space n × ℝ) : values (insert i F) z = insert (ψ i z) (values F z) := by
        ext v
        simp only [values, mem_union, mem_ofPred_eq, Finset.mem_insert, mem_singleton_iff]
        constructor
        · rintro (⟨j, rfl | hj, rfl⟩ | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | ⟨j, hj, rfl⟩ | rfl)
          · exact Or.inl ⟨i, Or.inl rfl, rfl⟩
          · exact Or.inl ⟨j, Or.inr hj, rfl⟩
          · exact Or.inr rfl
      have heq : finiteObstacle (insert i F) ψ = fun z => max (ψ i z) (finiteObstacle F ψ z) := by
        funext z
        change sSup (values (insert i F) z) = _
        rw [he, csSup_insert ⟨a, huv F hFJ z⟩ ⟨0, hz0 F z⟩]
        rfl
      rw [heq]
      exact (hcont i (hF (Finset.mem_insert_self i F))).max (ih hFJ)
  refine ⟨hc J Subset.rfl, fun z => ⟨le_csSup ⟨a, huv J Subset.rfl z⟩ (hz0 J z),
    csSup_le ⟨0, hz0 J z⟩ (huv J Subset.rfl z)⟩, ?_⟩
  apply closure_minimal
  · intro z hz
    by_contra hzU
    have hzψ (i : ℕ) (hi : i ∈ J) : ψ i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hzU (mem_iUnion₂.mpr ⟨i, hi, hs⟩))
    apply hz
    change sSup (values J z) = 0
    apply le_antisymm
    · apply csSup_le ⟨0, hz0 J z⟩
      rintro v (⟨i, hi, rfl⟩ | hv)
      · exact (hzψ i hi).le
      · exact (mem_singleton_iff.mp hv).le
    · exact le_csSup ⟨a, huv J Subset.rfl z⟩ (hz0 J z)
  · exact J.finite_toSet.isClosed_biUnion (fun i _ => isClosed_closure)

/-- The finite maximum with zero is continuous, lies in `[0, a]`, and is supported in the
union of the supports. -/
theorem _root_.PParabolic.Coefficient.Internal.finiteObstacle_properties (J : Finset ℕ)
    (ψ : ℕ → Space n × ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hcont : ∀ i ∈ J, Continuous (ψ i)) (hbound : ∀ i ∈ J, ∀ z, ψ i z ≤ a) :
    Continuous (finiteObstacle J ψ) ∧ (∀ z, finiteObstacle J ψ z ∈ Icc 0 a) ∧
      tsupport (finiteObstacle J ψ) ⊆ ⋃ i ∈ J, tsupport (ψ i) :=
  PParabolic.Coefficient.Internal.finite_obstacle_properties J ψ a ha hcont hbound

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, construct a continuous bounded
structural penalty approximant for a finite collection of smooth nonnegative cutoffs with the
prescribed supports and nonnegative trial increments. -/
theorem singular_penalty_approximant (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A
      Θ.carrier Θ.isOpen L Cstar hL hC a ha ⟨N+i, by omega⟩ < d i) (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a)
    (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hfamily :
      let b := regularizedTail p N K d;
      let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
      let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
      ∀ i ∈ I,
        (∃ (hqi : 0 < q i) (hqai : q i ≤ a), (inner i).toReferenceCylinder =
          (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen
            L hL a ha ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
        (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
    (Q : ReferenceCylinder n) (hQ :
      let b := regularizedTail p N K d;
      0 ∈ cylinder Q ∧
        Q.bottom < -10 * intrinsicTime N ∧
        (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
        (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q))
    (J : Finset ℕ) (hJ : (J : Set ℕ) ⊆ I) (k : ℕ) (hk : 0 < k) :
    ∃ (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      ContinuousOn u (cylinder Q) ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) u G f ∧
      HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G ∧
      (∀ z ∈ cylinder Q, u z ∈ Icc 0 a ∧
        f z = (k : ℝ)*max (finiteObstacle J ψ z-u z) 0 ∧
        f z ∈ Icc 0 ((k : ℝ)*a)) ∧
      HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) u G ∧
      (∃ P : HPath Q.domain.carrier Q.bottom Q.top, HasInitialTrace P Q.bottom_lt_top.le 0 ∧
        (∀ᵐ t ∂timeMeasure Q.bottom Q.top, (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
          (P.interior t : Space n → ℝ))) ∧
      (∀ z ∈ cylinder Q, z ∉ (⋃ i ∈ J, tsupport (ψ i)) → f z = 0) := by
  classical
  have hψi (i : ℕ) (hi : i ∈ J) :
      IsCompact (outer i) ∧ Continuous (ψ i) ∧ (∀ z, ψ i z ≤ a) ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i := by
    obtain ⟨_, _, _, _, _, _, hcompact, _, _, _, hsmooth, hheight, _, hsupport⟩ :=
      hfamily i (hJ hi)
    exact ⟨hcompact, hsmooth.continuous, fun z => (hheight z).2, hsupport⟩
  obtain ⟨hc, hbound, hsub⟩ := finite_obstacle_properties J ψ a ha.le
    (fun i hi => (hψi i hi).2.1) (fun i hi => (hψi i hi).2.2.1)
  have hKc : IsCompact (⋃ i ∈ J, (inner i).compactSet ∪ outer i) :=
    J.isCompact_biUnion fun i hi => (inner i).isCompact.union (hψi i hi).1
  have hKsub : tsupport (finiteObstacle J ψ) ⊆ ⋃ i ∈ J, (inner i).compactSet ∪ outer i := by
    intro z hz
    obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.mp (hsub hz)
    exact mem_iUnion₂.mpr ⟨i, hi, (hψi i hi).2.2.2 hz'⟩
  have hψQ : tsupport (finiteObstacle J ψ) ⊆ cylinder Q := by
    intro z hz
    obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.mp (hKsub hz)
    exact hQ.2.2.1 i (hJ hi)
      (union_subset_union ((inner i).subset.trans subset_closure) Subset.rfl hz')
  have hQray : cylinder Q ⊆ continuation Q.domain Q.bottom :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  let χ : ObstacleDatum Q.domain Q.bottom :=
    ⟨finiteObstacle J ψ, fun z => (hbound z).1,
      ⟨a, by rintro _ ⟨z, rfl⟩; exact (hbound z).2⟩,
      hKc.of_isClosed_subset isClosed_closure hKsub, hψQ.trans hQray⟩
  obtain ⟨u, G, hu, horder, hclosed, _⟩ :=
    Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q a ha.le χ hc (fun z => (hbound z).2) hψQ
  let index : Internal.PositiveIndex := ⟨k, hk⟩
  let f := Internal.penaltySource index χ.function (u index)
  have hcont : ContinuousOn (u index) (cylinder Q) :=
    (hclosed index Q.top Q.bottom_lt_top).1.mono (prod_mono subset_closure Ioo_subset_Icc_self)
  obtain ⟨hweak, hlateral, htrace⟩ := hu index Q.top Q.bottom_lt_top
  have henergy : HasEnergyOn p Q.domain.carrier Q.bottom Q.top (u index) (G index) := by
    obtain ⟨w, hw, hrep⟩ := hlateral
    let incl := ZeroTraceClass.toSobolev p Q.domain.isOpen
    have hm : Equation.LocalEnergy.Weak.cylinderMeasure Q.domain.carrier Q.bottom Q.top =
        volume.restrict (cylinder Q) := by
      rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    exact Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile
      Q.domain.isOpen Q.domain.isBounded (fun t => incl (w t))
      (incl.toContinuousLinearMap.comp_memLp' hw)
      (hm.symm ▸ hweak.1.rawEnergy.1) (hm.symm ▸ hweak.1.rawEnergy.2.1) hrep
  have hub (z : Space n × ℝ) (hz : z ∈ cylinder Q) : u index z ∈ Icc 0 a := by
    have h := horder index z (hQray hz)
    exact ⟨h.1, h.2.1.trans h.2.2⟩
  refine ⟨u index, f, G index, hcont, hweak, henergy, ?_, hlateral, htrace, ?_⟩
  · intro z hz
    refine ⟨hub z hz, rfl, mul_nonneg (Nat.cast_nonneg k) (le_max_right _ _), ?_⟩
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (hub z hz).1).trans (hbound z).2) ha.le) (Nat.cast_nonneg k)
  · intro z hz hzs
    change (k : ℝ) * max (finiteObstacle J ψ z - u index z) 0 = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hzs (hsub hs)),
      max_eq_right (sub_nonpos.mpr (hub z hz).1), mul_zero]


set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, the prescribed smooth nonnegative
cutoff family and bounded structural penalty equation confine a nonzero source on each
comparison slab to the neighboring inner compact sets. -/
theorem singular_source_localization (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A
      Θ.carrier Θ.isOpen L Cstar hL hC a ha ⟨N+i, by omega⟩ < d i) (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a)
    (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hfamily :
      let b := regularizedTail p N K d;
      let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
      let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
      ∀ i ∈ I,
        (∃ (hqi : 0 < q i) (hqai : q i ≤ a), (inner i).toReferenceCylinder =
          (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen
            L hL a ha ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
        (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
    (Q : ReferenceCylinder n) (hQ :
      let b := regularizedTail p N K d;
      0 ∈ cylinder Q ∧
        Q.bottom < -10 * intrinsicTime N ∧
        (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
        (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q))
    (J : Finset ℕ) (hJ : (J : Set ℕ) ⊆ I) (k : ℕ) (hk : 0 < k) (u f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hpen : ContinuousOn u (cylinder Q) ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) u G f ∧
      HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G ∧
      (∀ z ∈ cylinder Q, u z ∈ Icc 0 a ∧
        f z = (k : ℝ)*max (finiteObstacle J ψ z-u z) 0 ∧
        f z ∈ Icc 0 ((k : ℝ)*a)) ∧
      HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) u G ∧
      (∃ P : HPath Q.domain.carrier Q.bottom Q.top, HasInitialTrace P Q.bottom_lt_top.le 0 ∧
        (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
          (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
            (P.interior t : Space n → ℝ)))) :
    let b := regularizedTail p N K d;
    ∀ j : ℤ, (N : ℤ) - 1 ≤ j → ∀ z ∈ iterationSlab (n := n) p b j, f z ≠ 0 →
      z ∈ ⋃ i ∈ (J.filter (fun i : ℕ => (N : ℤ)+(i : ℤ)-1 ≤ j ∧ j ≤ (N : ℤ)+(i : ℤ)+1)),
        (inner i).compactSet := by
  classical
  intro b j hj z hz hf
  have hψ (i : ℕ) (hi : i ∈ J) : Continuous (ψ i) ∧ ∀ z, ψ i z ≤ a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hsmooth, hheight, _, _⟩ := hfamily i (hJ hi)
    exact ⟨hsmooth.continuous, fun z => (hheight z).2⟩
  have hsupport := (finite_obstacle_properties J ψ a ha.le
    (fun i hi => (hψ i hi).1) (fun i hi => (hψ i hi).2)).2.2
  have hzQ := hQ.2.2.2 j hj hz
  obtain ⟨hu, hreaction, _⟩ := hpen.2.2.2.1 z hzQ
  have hzψ : z ∈ tsupport (finiteObstacle J ψ) := by
    by_contra h
    rw [hreaction, image_eq_zero_of_notMem_tsupport h,
      max_eq_right (sub_nonpos.mpr hu.1), mul_zero] at hf
    exact hf rfl
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hsupport hzψ)
  obtain ⟨_, _, hinner, _, _, _, _, _, _, _, _, _, _, hcutoff⟩ := hfamily i (hJ hi)
  let base : ℤ := (N : ℤ) - 1
  have hclock (i : ℕ) : intrinsicTime (N+i) = dyadicTime (base + ((i : ℤ)+1)) := by
    rw [show base + ((i : ℤ)+1) = ((N+i : ℕ) : ℤ) by dsimp [base]; omega]
    simp only [intrinsicTime, dyadicTime, inv_pow, Int.cast_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have htimes := Boundary.Internal.Necessity.iteration_time_identities j
  have htime : z.2 ∈ Ioo (-4 * dyadicTime j) (-2 * dyadicTime j) := by
    have ht : z.2 ∈ Boundary.Internal.Necessity.iterationInterval j := hz.2
    simpa only [Boundary.Internal.Necessity.iterationInterval, htimes.1, htimes.2.1] using ht
  have hziInner : z ∈ (inner i).compactSet := by
    rcases hcutoff hzi with hzInner | hzOuter
    · exact hzInner
    · let activeOuter : ℕ → Set (Space n × ℝ) := fun l => if l ∈ J then outer l else ∅
      have houter (l : ℕ) (y : Space n × ℝ) (hy : y ∈ activeOuter l) :
          3 * regularizedWiderRadius base p.val K d l / 4 < spatialLength y.1 ∧
          y.2 ∈ Icc (-9 * dyadicTime (base + ((l : ℤ)+1)) / 2)
            (-3 * dyadicTime (base + ((l : ℤ)+1)) / 2) := by
        by_cases hl : l ∈ J
        · have hy' : y ∈ outer l := by simpa only [activeOuter, if_pos hl] using hy
          obtain ⟨_, _, _, _, _, _, _, _, _, hlocation, _, _, _, _⟩ := hfamily l (hJ hl)
          obtain ⟨hspace, ht⟩ := hlocation hy'
          constructor
          · change (3/2 : ℝ) * Capacity.Necessity.intrinsicRadius p.val
                (b (base + (l : ℤ))) (base + (l : ℤ)) < spatialLength y.1 at hspace
            simp only [b, regularizedTail, ← show (N : ℤ) - 1 = base from rfl,
              add_sub_cancel_left] at hspace
            unfold regularizedWiderRadius
            linarith only [hspace]
          · simpa only [← hclock l] using ht
        · simp only [activeOuter, if_neg hl, mem_empty_iff_false] at hy
      have hne : ∃ l, 0 < d l := by
        by_contra! h
        have hzero' : d = 0 := funext fun l => le_antisymm (h l) (hd l)
        simp [hzero'] at hdpos
      let m := (j - base).toNat
      have hm : (m : ℤ) = j - base := Int.toNat_of_nonneg (by dsimp [base]; omega)
      have hjm : base + (m : ℤ) = j := by omega
      have hb : b j = Capacity.Necessity.regularizedSequence
          (regularizationAlpha p.val) K d m := by
        change Capacity.Necessity.regularizedSequence (regularizationAlpha p.val) K d
          (j - base) = _
        rw [hm]
      have hsep := Boundary.Internal.Necessity.regularized_outer_remainders_avoid_iteration_cylinders_source
        base p.val K p.pos hp₂ hK d hd hds hne activeOuter
        (fun l y hy => (houter l y hy).1) (fun l y hy => (houter l y hy).2) i m
      have hzBall : z.1 ∈ euclideanBall (Capacity.Necessity.intrinsicRadius p.val (b j) j) := hz.1
      exact False.elim (Set.disjoint_left.mp hsep
        (by simpa only [activeOuter, if_pos hi] using hzOuter)
        ⟨by simpa only [← hb, hjm] using hzBall,
          by simpa only [hjm] using htime⟩)
  have hband := (hinner hziInner).2
  rw [hclock i] at hband
  obtain ⟨hlo, hhi⟩ := Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands
    (base + ((i : ℤ)+1)) j z.2 htime hband
  refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩, hziInner⟩ <;>
    dsimp [base] at hlo hhi <;> omega

set_option linter.unusedVariables false in
/-- One reference cylinder contains the fixed trials, outer neighborhoods, and comparison slabs. -/
theorem singular_reference_fit (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hp₂ : p.val < 2) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (L Cstar : ℝ)
    (hL : 4 < L)
    (hC : 0 < Cstar)
    (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ)
    (ha : 0 < a)
    (R₀ : ℝ)
    (hR₀ : 0 < R₀)
    (N : ℕ)
    (hN : 0 < N)
    (I : Set ℕ)
    (hI : I = univ ∨ ∃ m : ℕ, I = Iic m)
    (K : ℝ)
    (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ)
    (hε : 0 < ε)
    (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hds : Summable d)
    (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha ⟨N+i, by omega⟩ < d i)
    (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a)
    (inner : ℕ → CapacityDatum n)
    (outer : ℕ → Set (Space n × ℝ))
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hfamily :
      let b := regularizedTail p N K d;
      let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
      let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
      ∀ i ∈ I,
        (∃ (hqi : 0 < q i) (hqai : q i ≤ a),
          (inner i).toReferenceCylinder =
            (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha
              ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*
          (Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ)-1+(i : ℤ)))
            ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆ interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
    (hbound : ∃ Rstar > (0 : ℝ), ∀ i ∈ I,
      (inner i).compactSet ∪ outer i ⊆ (euclideanBall Rstar ×ˢ univ)) :
    let b := regularizedTail p N K d;
    ∃ Q : ReferenceCylinder n, 0 ∈ cylinder Q ∧ Q.bottom < -10 * intrinsicTime N ∧
      (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
      (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q) := by
  intro b
  let base : ℤ := (N : ℤ) - 1
  let r (j : ℤ) : ℝ := Capacity.Necessity.intrinsicRadius p.val (b j) j
  let w := regularizedWiderRadius base p.val K d
  let q := regularizedIntrinsicQ base p.val K d
  let k (i : ℕ) : ℤ := base + (i : ℤ)
  let s (i : ℕ) : ℝ := intrinsicTime (N + i)
  have hk (i : ℕ) : base ≤ k i := by dsimp [k]; omega
  obtain ⟨hb, _, htrial, _⟩ := regularize_sequence hn p hp hp₂ N K hK d hd hds hdpos
  obtain ⟨hratio, hratio₁, _⟩ := iteration_radius_ratio hn p hp hp₂ N b
    (fun j hj => (hb j hj).1) (fun j hj => (hb j hj).2)
  have hr (j : ℤ) (hj : base ≤ j) : 0 < r j := intrinsicRadius_pos p.val _ _ (hb j hj).1
  have hranti : AntitoneOn r (Ici base) := by
    refine antitoneOn_of_succ_le ordConnected_Ici ?_
    intro j _ hj _
    change r (j + 1) ≤ r j
    exact (div_le_one (hr j hj)).mp ((hratio j hj).2.trans hratio₁.le)
  have hrbound (j : ℤ) (hj : base ≤ j) : r j ≤ r base :=
    hranti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hj) hj
  have hw (i : ℕ) : w i = 2 * r (k i) := (htrial i).1
  have hwpos (i : ℕ) : 0 < w i := by
    rw [hw]
    exact mul_pos (by norm_num) (hr _ (hk i))
  have hwbound (i : ℕ) : w i ≤ 2 * r base := by
    rw [hw]
    exact mul_le_mul_of_nonneg_left (hrbound _ (hk i)) (by norm_num)
  have hs (i : ℕ) : 0 < s i := by dsimp [s, intrinsicTime]; positivity
  have hsN : 0 < intrinsicTime N := by simpa only [s, Nat.add_zero] using hs 0
  have hsbound (i : ℕ) : s i ≤ intrinsicTime N := by
    dsimp only [s, intrinsicTime]
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨Rstar, hRstar, hbound⟩ := hbound
  let R : ℝ := max (8 * L * (2 * r base)) Rstar + 1
  have hRL : 8 * L * (2 * r base) < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hRstarR : Rstar < R := (le_max_right _ _).trans_lt (lt_add_one _)
  have hR : 0 < R := hRstar.trans hRstarR
  let Q : ReferenceCylinder n :=
    ⟨ReferenceDomain.ofBall R hR, -11 * intrinsicTime N, 2 * intrinsicTime N,
      by linarith only [hsN]⟩
  have hL₀ : 0 ≤ 8 * L := by linarith only [hL]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · have hx : spatialLength (0 : Space n) < R := by
      change spatialLength (fun _ : Fin n => (0 : ℝ)) < R
      rwa [Analysis.spatialLength_eq_norm, HilbertVec.ofVec_zero, norm_zero]
    exact ⟨hx, by change -11 * intrinsicTime N < 0; linarith only [hsN],
      by change 0 < 2 * intrinsicTime N; linarith only [hsN]⟩
  · change -11 * intrinsicTime N < -10 * intrinsicTime N
    linarith only [hsN]
  · intro i hi
    obtain ⟨⟨hqi, hqai, hinner⟩, _, _, _, _, _, _, _, _, hloc, _, _, _, _⟩ := hfamily i hi
    apply union_subset
    · have hrad : intrinsicRadius p (N+i) (q i) hqi = w i := by
        apply trial_radius_eq p hp₂ (N+i) (w i) (q i) (hwpos i) hqi
        simpa only [Int.natCast_add] using (htrial i).2.1
      rw [hinner]
      change closure (euclideanBall (8 * L * intrinsicRadius p (N+i) (q i) hqi) ×ˢ
        Ioo (-5 * s i) (s i)) ⊆ cylinder Q
      rw [hrad]
      have hbox : closure (euclideanBall (n := n) (8 * L * w i) ×ˢ Ioo (-5 * s i) (s i)) ⊆
          {x | spatialLength x ≤ 8 * L * w i} ×ˢ Icc (-5 * s i) (s i) :=
        closure_minimal (fun z hz => ⟨(show spatialLength z.1 < 8 * L * w i from hz.1).le,
          Ioo_subset_Icc_self hz.2⟩)
          ((isClosed_le Analysis.continuous_spatialLength continuous_const).prod isClosed_Icc)
      intro z hz
      have ⟨hx, ht⟩ := hbox hz
      change z ∈ euclideanBall R ×ˢ Ioo (-11 * intrinsicTime N) (2 * intrinsicTime N)
      exact ⟨hx.trans_lt ((mul_le_mul_of_nonneg_left (hwbound i) hL₀).trans_lt hRL),
        by linarith only [ht.1, hs i, hsbound i], by linarith only [ht.2, hs i, hsbound i]⟩
    · intro z hz
      have hx : spatialLength z.1 < Rstar := (hbound i hi (Or.inr hz)).1
      have ht := (hloc hz).2
      change z ∈ euclideanBall R ×ˢ Ioo (-11 * intrinsicTime N) (2 * intrinsicTime N)
      exact ⟨hx.trans hRstarR, by linarith only [ht.1, hs i, hsbound i],
        by linarith only [ht.2, hs i, hsbound i]⟩
  · intro j hj z hz
    have htimes : z.2 ∈ Ioo (-4 * dyadicTime j) (-2 * dyadicTime j) := by
      have hjscale := iteration_scales hn p hp hp₂ N b (fun l hl => (hb l hl).1) j hj
      have ht : z.2 ∈ Boundary.Internal.Necessity.iterationInterval j := hz.2
      rwa [hjscale.2.2, hjscale.2.1, (Boundary.Internal.Necessity.iteration_time_identities j).1] at ht
    have hsbase : dyadicTime base = 2 * intrinsicTime N := by
      rw [show dyadicTime base = 2 * dyadicTime (N : ℤ) from
        (Boundary.Internal.Necessity.iteration_time_identities (N : ℤ)).2.2.2.symm]
      simp only [intrinsicTime, dyadicTime, inv_pow, Int.cast_natCast,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hclock : dyadicTime j ≤ 2 * intrinsicTime N := by
      rw [← hsbase]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast neg_le_neg hj)
    have hclock₀ : 0 < dyadicTime j := Capacity.Internal.Necessity.dyadicTime_pos j
    have hx : spatialLength z.1 < r j := hz.1
    have hrR : r base < R := by
      apply lt_of_le_of_lt ?_ hRL
      have hcoef : (1 : ℝ) ≤ 8 * L * 2 := by linarith only [hL]
      simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hcoef (hr _ le_rfl).le
    change z ∈ euclideanBall R ×ˢ Ioo (-11 * intrinsicTime N) (2 * intrinsicTime N)
    exact ⟨(hx.trans_le (hrbound j hj)).trans hrR,
      by linarith only [htimes.1, hclock, hsN], by linarith only [htimes.2, hclock₀, hsN]⟩

/-- Restrict the localized penalty source to the neighboring inner sets and sum their
capacity budgets. -/
theorem singular_restrict_and_sum (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ C₀ > (0 : ℝ), ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A
      Θ.carrier Θ.isOpen L Cstar hL hC a ha ⟨N+i, by omega⟩ < d i) (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a)
    (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hfamily :
      let b := regularizedTail p N K d;
      let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
      let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
      ∀ i ∈ I,
        (∃ (hqi : 0 < q i) (hqai : q i ≤ a), (inner i).toReferenceCylinder =
          (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen
            L hL a ha ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
        (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
    (Q : ReferenceCylinder n) (hQ :
      let b := regularizedTail p N K d;
      0 ∈ cylinder Q ∧
        Q.bottom < -10 * intrinsicTime N ∧
        (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
        (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q))
    (J : Finset ℕ) (hJ : (J : Set ℕ) ⊆ I) (k : ℕ) (hk : 0 < k) (u f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hpen : ContinuousOn u (cylinder Q) ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) u G f ∧
      HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G ∧
      (∀ z ∈ cylinder Q, u z ∈ Icc 0 a ∧
        f z = (k : ℝ)*max (finiteObstacle J ψ z-u z) 0 ∧
        f z ∈ Icc 0 ((k : ℝ)*a)) ∧
      HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) u G ∧
      (∃ P : HPath Q.domain.carrier Q.bottom Q.top, HasInitialTrace P Q.bottom_lt_top.le 0 ∧
        (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
          (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
            (P.interior t : Space n → ℝ)))),
    let b := regularizedTail p N K d;
    let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
    let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
    ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      (∫ z in iterationSlab (n := n) p b j, f z) ≤
        (∑ i ∈ (J.filter (fun i : ℕ => (N : ℤ)+(i : ℤ)-1 ≤ j ∧ j ≤ (N : ℤ)+(i : ℤ)+1)),
          parabolicCapacity hn p hp ν Λ ν₁ A (inner i)) ∧
      (∑ i ∈ (J.filter (fun i : ℕ => (N : ℤ)+(i : ℤ)-1 ≤ j ∧ j ≤ (N : ℤ)+(i : ℤ)+1)),
          parabolicCapacity hn p hp ν Λ ν₁ A (inner i)) ≤
        (2*Cstar*∑ i ∈ (J.filter (fun i : ℕ => (N : ℤ)+(i : ℤ)-1 ≤ j ∧ j ≤ (N : ℤ)+(i : ℤ)+1)),
          q i*(w i)^n) ∧
      (2*Cstar*∑ i ∈ (J.filter (fun i : ℕ => (N : ℤ)+(i : ℤ)-1 ≤ j ∧ j ≤ (N : ℤ)+(i : ℤ)+1)),
          q i*(w i)^n) ≤ C₀*b j*(Capacity.Necessity.intrinsicRadius p.val (b j) j)^n := by
  classical
  let C : ℝ := regularizationGamma p.val * (2 : ℝ)^n *
    ((regularizationAlpha p.val)⁻¹ + 1)^2 * ((((2 : ℝ)^(-3/(2*p.val)))⁻¹ + 1)^2)^n
  have hCpos : 0 < C := by dsimp [C, regularizationGamma, regularizationAlpha]; positivity
  refine ⟨2 * Cstar * (3 * C), by positivity, ?_⟩
  intro A hA Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall d hd hds
    hdpos habove hpad hsum inner outer ψ hfamily Q hQ J hJ k hk u f G hpen b w q j hj
  let F := J.filter (fun i : ℕ => (N : ℤ)+(i : ℤ)-1 ≤ j ∧ j ≤ (N : ℤ)+(i : ℤ)+1)
  let S := iterationSlab (n := n) p b j
  let U := cylinder Q
  have hSU : S ⊆ U := hQ.2.2.2 j hj
  have hiI (i : ℕ) (hi : i ∈ F) : i ∈ I := hJ (Finset.mem_filter.mp hi).1
  have hinnerU (i : ℕ) (hi : i ∈ F) :
      cylinder (inner i).toReferenceCylinder ⊆ U :=
    subset_closure.trans (subset_union_left.trans (hQ.2.2.1 i (hiI i hi)))
  have hloc := singular_source_localization hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC
    Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall d hd hds hdpos
    habove hpad hsum inner outer ψ hfamily Q hQ J hJ k hk u f G hpen j hj
  have hweak := hpen.2.1
  have hbounds := hpen.2.2.2.1
  have hUmeas : MeasurableSet U := Q.domain.isOpen.measurableSet.prod measurableSet_Ioo
  let μ : Measure (Space n × ℝ) := volume.restrict U
  have hUae : ∀ᵐ z ∂μ, z ∈ U := ae_restrict_mem hUmeas
  have hfae : ∀ᵐ z ∂μ, 0 ≤ f z := hUae.mono fun z hz => (hbounds z hz).2.2.1
  have hfInt : Integrable f μ := by
    have hUb : Bornology.IsBounded U := Q.domain.isBounded.prod (Metric.isBounded_Ioo Q.bottom Q.top)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
    exact hweak.1.source_memLp.integrable le_top
  have hSmeas : MeasurableSet S :=
    (Analysis.isOpen_euclideanBall _).measurableSet.prod measurableSet_Ioo
  have hKmeas (i : ℕ) : MeasurableSet (inner i).compactSet := (inner i).isCompact.measurableSet
  have hmass (V : Set (Space n × ℝ)) (hV : MeasurableSet V) (hVU : V ⊆ U) :
      (∫ z, V.indicator f z ∂μ) = ∫ z in V, f z := by
    rw [integral_indicator hV, show μ.restrict V = volume.restrict V from
      Measure.restrict_restrict_of_subset hVU]
  have hcover : (∫ z in S, f z) ≤ ∑ i ∈ F, ∫ z in (inner i).compactSet, f z := by
    have hterms (i : ℕ) (_ : i ∈ F) : Integrable ((inner i).compactSet.indicator f) μ :=
      hfInt.indicator (hKmeas i)
    have hdom : ∀ᵐ z ∂μ, S.indicator f z ≤ ∑ i ∈ F, (inner i).compactSet.indicator f z := by
      filter_upwards [hfae] with z hz0
      have hnonneg (i : ℕ) (_ : i ∈ F) : 0 ≤ (inner i).compactSet.indicator f z := by
        rw [indicator_apply]
        exact ite_nonneg hz0 le_rfl
      by_cases hzS : z ∈ S
      · rw [indicator_of_mem hzS]
        by_cases hfz : f z = 0
        · rw [hfz]
          exact Finset.sum_nonneg hnonneg
        · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hloc z hzS hfz)
          simpa only [indicator_of_mem hzi] using Finset.single_le_sum hnonneg hi
      · rw [indicator_of_notMem hzS]
        exact Finset.sum_nonneg hnonneg
    calc
      _ = ∫ z, S.indicator f z ∂μ := (hmass S hSmeas hSU).symm
      _ ≤ ∫ z, ∑ i ∈ F, (inner i).compactSet.indicator f z ∂μ :=
        integral_mono_ae (hfInt.indicator hSmeas) (integrable_finsetSum F hterms) hdom
      _ = ∑ i ∈ F, ∫ z, (inner i).compactSet.indicator f z ∂μ := integral_finsetSum F hterms
      _ = _ := Finset.sum_congr rfl fun i hi =>
        hmass _ (hKmeas i) ((inner i).subset.trans (hinnerU i hi))
  refine ⟨hcover.trans ?_, ?_, ?_⟩
  · apply Finset.sum_le_sum
    intro i hi
    exact bounded_source_restriction hn p hp ν Λ ν₁ A a ha Q u f G hweak
      (hUae.mono fun z hz => (hbounds z hz).1) hfae (inner i)
      (hfamily i (hiI i hi)).2.1 (hinnerU i hi) hpen.2.2.1
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_assoc] using (hfamily i (hiI i hi)).2.2.2.1
  · have hne : ∃ i, 0 < d i := by
      by_contra! h
      have hz : d = 0 := funext fun i => le_antisymm (h i) (hd i)
      simp [hz] at hdpos
    let base : ℤ := (N : ℤ) - 1
    let m := (j - base).toNat
    have hm : (m : ℤ) = j - base := Int.toNat_of_nonneg (sub_nonneg.mpr hj)
    have hjm : base + (m : ℤ) = j := by omega
    have hFin : F ⊆ Finset.Icc (m-2) m := by
      intro i hi
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
      dsimp only [base] at hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb : b j = Capacity.Necessity.regularizedSequence (regularizationAlpha p.val) K d m := by
      change Capacity.Necessity.regularizedSequence (regularizationAlpha p.val) K d
        (j - base) = _
      rw [← hm]
    have hneighbor := Boundary.Internal.Necessity.regularized_neighboring_capacity_sum_source
      n base p.val K p.pos hp₂ hK d hd hds hne
    have hsumQ : (∑ i ∈ F, q i * (w i)^n) ≤
        3 * C * b j * (Capacity.Necessity.intrinsicRadius p.val (b j) j)^n := by
      calc
        _ ≤ ∑ i ∈ Finset.Icc (m-2) m, q i * (w i)^n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hFin
          intro i _ _
          have hbi : 0 < Capacity.Necessity.regularizedSequence
              (regularizationAlpha p.val) K d i := by
            have hi := (regularized_tail_ratios hn p hp hp₂ N K hK d hd hds hdpos
              (base + (i : ℤ)) (le_add_of_nonneg_right (Int.natCast_nonneg i))).1
            simpa only [regularizedTail, ← show (N : ℤ) - 1 = base from rfl,
              add_sub_cancel_left] using hi
          have hri := intrinsicRadius_pos p.val _ (base + (i : ℤ)) hbi
          rw [hneighbor.2.1 i]
          unfold regularizationGamma
          positivity
        _ ≤ _ := by simpa only [← hb, hjm] using hneighbor.2.2 m
    calc
      _ ≤ 2 * Cstar * (3 * C * b j * (Capacity.Necessity.intrinsicRadius p.val (b j) j)^n) :=
        mul_le_mul_of_nonneg_left hsumQ (by positivity)
      _ = _ := by ring

set_option linter.unusedVariables false in
/-- The finite penalty sources start after the first iteration time and end before the
origin, where the actual approximants are parabolic. -/
theorem singular_initial_terminal_data (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A
      Θ.carrier Θ.isOpen L Cstar hL hC a ha ⟨N+i, by omega⟩ < d i) (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a)
    (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hfamily :
      let b := regularizedTail p N K d;
      let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
      let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
      ∀ i ∈ I,
        (∃ (hqi : 0 < q i) (hqai : q i ≤ a), (inner i).toReferenceCylinder =
          (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen
            L hL a ha ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
        (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
    (Q : ReferenceCylinder n) (hQ :
      let b := regularizedTail p N K d;
      0 ∈ cylinder Q ∧
        Q.bottom < -10 * intrinsicTime N ∧
        (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
        (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q))
    (J : Finset ℕ) (hJ : (J : Set ℕ) ⊆ I) :
    ∃ (τ : ℝ) (O : Set (Space n × ℝ)), τ < 0 ∧ IsOpen O ∧ 0 ∈ O ∧
      O ⊆ cylinder Q ∩ {z | τ < z.2} ∧
      ∀ (k : ℕ) (hk : 0 < k) (u f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hpen : ContinuousOn u (cylinder Q) ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) u G f ∧
      HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G ∧
      (∀ z ∈ cylinder Q, u z ∈ Icc 0 a ∧
        f z = (k : ℝ)*max (finiteObstacle J ψ z-u z) 0 ∧
        f z ∈ Icc 0 ((k : ℝ)*a)) ∧
      HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) u G ∧
      (∃ P : HPath Q.domain.carrier Q.bottom Q.top, HasInitialTrace P Q.bottom_lt_top.le 0 ∧
        (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
          (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
            (P.interior t : Space n → ℝ)))),
      (∀ᵐ z ∂volume.restrict (cylinder Q ∩ {z | z.2 ≤ (-8 * intrinsicTime N)}), f z = 0) ∧
      (∃ ht : (-8 * intrinsicTime N) ∈ Icc Q.bottom Q.top,
        ∃ P : HPath Q.domain.carrier Q.bottom Q.top,
          (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
            (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
              (P.interior t : Space n → ℝ)) ∧ P ⟨(-8 * intrinsicTime N),ht⟩ = 0) ∧
      (∀ᵐ z ∂volume.restrict (cylinder Q ∩ {z | τ < z.2}), f z = 0) ∧ _root_.PParabolic.Coefficient.IsParabolic p A O u := by
  classical
  let t₀ := -8 * intrinsicTime N
  let m := J.sup id
  let τ := -3 * intrinsicTime (N + m) / 2
  let before := cylinder Q ∩ {z : Space n × ℝ | z.2 ≤ t₀}
  let O := cylinder Q ∩ {z : Space n × ℝ | τ < z.2}
  have hspos (j : ℕ) : 0 < intrinsicTime j := by unfold intrinsicTime; positivity
  have hsanti : Antitone intrinsicTime := by
    intro i j hij
    unfold intrinsicTime
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have hτ : τ < 0 := by
    dsimp [τ]
    linarith only [hspos (N + m)]
  have hbefore : MeasurableSet before :=
    (isOpen_cylinder Q).measurableSet.inter (isClosed_le continuous_snd continuous_const).measurableSet
  have hO : IsOpen O :=
    (isOpen_cylinder Q).inter (isOpen_lt continuous_const continuous_snd)
  have htbot : Q.bottom < t₀ := by
    dsimp [t₀]
    linarith only [hQ.2.1, hspos N]
  have httop : t₀ < Q.top := by
    have htop : 0 < Q.top := hQ.1.2.2
    dsimp [t₀]
    linarith only [htop, hspos N]
  have hcutoff (i : ℕ) (hi : i ∈ J) :
      Continuous (ψ i) ∧ (∀ z, ψ i z ≤ a) ∧
        ∀ z ∈ tsupport (ψ i),
          z.2 ∈ Icc (-9 * intrinsicTime (N + i) / 2) (-3 * intrinsicTime (N + i) / 2) := by
    obtain ⟨_, _, hinner, _, _, _, _, _, _, houter, hsmooth, hheight, _, hsupport⟩ :=
      hfamily i (hJ hi)
    refine ⟨hsmooth.continuous, fun z => (hheight z).2, ?_⟩
    intro z hz
    rcases hsupport hz with hz | hz
    · exact (hinner hz).2
    · exact (houter hz).2
  have hsupport := (finite_obstacle_properties J ψ a ha.le
    (fun i hi => (hcutoff i hi).1) (fun i hi => (hcutoff i hi).2.1)).2.2
  have hwindow (z : Space n × ℝ) (hz : z ∈ tsupport (finiteObstacle J ψ)) :
      t₀ < z.2 ∧ z.2 ≤ τ := by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hsupport hz)
    have hband := (hcutoff i hi).2.2 z hzi
    have hfirst := hsanti (Nat.le_add_right N i)
    have him : i ≤ m := Finset.le_sup (f := id) hi
    have hlast := hsanti (Nat.add_le_add_left him N)
    dsimp [t₀, τ]
    exact ⟨by linarith only [hfirst, hband.1, hspos N], by linarith only [hlast, hband.2]⟩
  refine ⟨τ, O, hτ, hO, ⟨hQ.1, hτ⟩, Subset.rfl, ?_⟩
  rintro k hk u f G ⟨hcont, hweak, _, hreaction, hlateral, P, hP₀, hP⟩
  have hfzero (z : Space n × ℝ) (hz : z ∈ cylinder Q)
      (hzψ : z ∉ tsupport (finiteObstacle J ψ)) : f z = 0 := by
    obtain ⟨hu, hf, _⟩ := hreaction z hz
    rw [hf, image_eq_zero_of_notMem_tsupport hzψ, max_eq_right (sub_nonpos.mpr hu.1), mul_zero]
  have hfstart : ∀ᵐ z ∂volume.restrict before, f z = 0 :=
    (ae_restrict_mem hbefore).mono fun z hz =>
      hfzero z hz.1 fun hs => (not_lt_of_ge hz.2) (hwindow z hs).1
  have hfend : ∀ᵐ z ∂volume.restrict O, f z = 0 :=
    (ae_restrict_mem hO.measurableSet).mono fun z hz =>
      hfzero z hz.1 fun hs => (not_lt_of_ge (hwindow z hs).2) hz.2
  have hslab : Internal.HasZeroSlabSolution p A Q.domain Q.bottom_lt_top u G f :=
    ⟨hweak, hlateral, P, hP₀, hP⟩
  have hfslab : f =ᵐ[volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom t₀)] 0 :=
    ae_mono (Measure.restrict_mono_set _ (show
      spaceTimeCylinder Q.domain.carrier Q.bottom t₀ ⊆ before from
      fun _ hz => ⟨⟨hz.1, hz.2.1, hz.2.2.trans httop⟩, hz.2.2.le⟩)) hfstart
  have huzero := Internal.penalty_slab_zero (ν := ν) (Λ := Λ)
    (Internal.penalty_slab_restrict (hbS := htbot) httop.le hslab) hfslab
  have hPzero := Internal.penalty_path_zero_at htbot httop.le P hP huzero
  exact ⟨hfstart, ⟨⟨htbot.le, httop.le⟩, P, hP, hPzero⟩, hfend,
    hcont.mono inter_subset_left, G,
    Internal.penalty_weak_congr (ν := ν) (Λ := Λ)
      (hweak.restrict hO inter_subset_left) .rfl .rfl hfend⟩

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, the bounded structural penalty
approximants for the prescribed cutoff family and nonnegative trial increments obey a uniform
local source bound (`s:local-budget`). -/
theorem singular_local_budget (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ C₀ > (0 : ℝ), ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A
      Θ.carrier Θ.isOpen L Cstar hL hC a ha ⟨N+i, by omega⟩ < d i) (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a)
    (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hfamily :
      let b := regularizedTail p N K d;
      let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
      let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
      ∀ i ∈ I,
        (∃ (hqi : 0 < q i) (hqai : q i ≤ a), (inner i).toReferenceCylinder =
          (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen
            L hL a ha ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
        (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
    (Q : ReferenceCylinder n) (hQ :
      let b := regularizedTail p N K d;
      0 ∈ cylinder Q ∧
        Q.bottom < -10 * intrinsicTime N ∧
        (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
        (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q))
    (J : Finset ℕ) (hJ : (J : Set ℕ) ⊆ I) (k : ℕ) (hk : 0 < k) (u f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hpen : ContinuousOn u (cylinder Q) ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) u G f ∧
      HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G ∧
      (∀ z ∈ cylinder Q, u z ∈ Icc 0 a ∧
        f z = (k : ℝ)*max (finiteObstacle J ψ z-u z) 0 ∧
        f z ∈ Icc 0 ((k : ℝ)*a)) ∧
      HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) u G ∧
      (∃ P : HPath Q.domain.carrier Q.bottom Q.top, HasInitialTrace P Q.bottom_lt_top.le 0 ∧
        (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
          (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
            (P.interior t : Space n → ℝ)))),
    let b := regularizedTail p N K d;
    ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      (∫ z in iterationSlab (n := n) p b j, f z) ≤
        C₀ * b j * (Capacity.Necessity.intrinsicRadius p.val (b j) j)^n := by
  obtain ⟨C₀, hC₀, hbudget⟩ :=
    singular_restrict_and_sum hn p hp hp₂ ν Λ ν₁ L Cstar hL hC
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall d hd hds
    hdpos habove hpad hsum inner outer ψ hfamily Q hQ J hJ k hk u f G hpen b j hj
  obtain ⟨hsource, hcapacity, hscale⟩ :=
    hbudget A Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall d hd hds
      hdpos habove hpad hsum inner outer ψ hfamily Q hQ J hJ k hk u f G hpen j hj
  exact hsource.trans (hcapacity.trans hscale)

end PParabolic.Coefficient.Internal
