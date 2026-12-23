/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness
public import PParabolic.Coefficient.Capacity.CompactPotential
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
import PParabolic.Coefficient.Capacity.Reference
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Comparison.StoppedLocalization
import PParabolic.Coefficient.Wiener.Sufficiency.SelectionProofs
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Penalty.Approximation
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization

/-! Boundary limits for compact reductions and selection of strict capacity tests. -/

public section

set_option autoImplicit false

open Filter Set
open scoped BigOperators

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- Choose strict admissible tests above half the positive Wiener terms, preserving divergence. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_admissibleIncrements
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (w : IntrinsicConstants) (a : ℝ) (ha : 0 < a)
    (hdiv : DivergesWienerSeries
      (PParabolic.Coefficient.intrinsicWienerTerm
        hn p hp ν Λ ν₁ A Θ hΘ w.L w.Cstar w.four_lt_L w.Cstar_pos a ha)) :
    ∃ q : {j : ℕ // 0 < j} → ℝ, (∀ j, 0 ≤ q j) ∧ DivergesWienerSeries q ∧ ∀ j,
      let ω := PParabolic.Coefficient.intrinsicWienerTerm
        hn p hp ν Λ ν₁ A Θ hΘ w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j;
      (ω = 0 → q j = 0) ∧
        (0 < ω → ∃ (hq : 0 < q j) (hqa : q j ≤ a), ω / 2 < q j ∧
          w.Cstar * q j * intrinsicRadius p j.val (q j) hq ^ n <
            PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
              (PParabolic.Coefficient.CapacityDatum.ofBall
                (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j (q j) hq hqa))) := by
  let ω := PParabolic.Coefficient.intrinsicWienerTerm
    hn p hp ν Λ ν₁ A Θ hΘ w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
  let tests (j : {j : ℕ // 0 < j}) : Set ℝ :=
    {x | ∃ (hx : 0 < x) (hxa : x ≤ a),
      w.Cstar * x * intrinsicRadius p j.val x hx ^ n <
        parabolicCapacity hn p hp ν Λ ν₁ A
          (CapacityDatum.ofBall (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j x hx hxa))}
  let trials (k : ℕ) : Set ℝ := if hk : 0 < k then tests ⟨k, hk⟩ else ∅
  have htrials (k : ℕ) : trials k ⊆ Ioc 0 a := by
    intro x hx
    by_cases hk : 0 < k
    · have htest : x ∈ tests ⟨k, hk⟩ := by simpa only [trials, dif_pos hk] using hx
      obtain ⟨hx₀, hxa, _⟩ := htest
      exact ⟨hx₀, hxa⟩
    · have hempty : trials k = ∅ := dif_neg hk
      rw [hempty] at hx
      exact hx.elim
  obtain ⟨q, hpos, hzero, hnonneg, _, _⟩ :=
    (Analysis.Internal.Selection.admissible_increment_selection a ha trials htrials).2
  have hω (j : {j : ℕ // 0 < j}) : sSup (trials j.val ∪ {0}) = ω j := by
    simp only [trials, dif_pos j.property]
    rfl
  have hpass (j : {j : ℕ // 0 < j}) (hj : 0 < ω j) :
      q j.val ∈ tests j ∧ ω j / 2 < q j.val := by
    have hj' : 0 < sSup (trials j.val ∪ {0}) := by rwa [hω j]
    obtain ⟨hmem, hhalf, _, _⟩ := hpos j.val hj'
    exact ⟨by simpa only [trials, dif_pos j.property] using hmem,
      by simpa only [hω j] using hhalf⟩
  have hle (j : {j : ℕ // 0 < j}) : ω j / 2 ≤ q j.val := by
    by_cases hj : 0 < ω j
    · exact (hpass j hj).2.le
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hj) (by norm_num)).trans (hnonneg j.val)
  refine ⟨fun j => q j.val, fun j => hnonneg j.val, ?_, ?_⟩
  · change DivergesWienerSeries ω at hdiv
    unfold DivergesWienerSeries
    refine tendsto_atTop_mono (fun N => ?_) (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hdiv)
    change (∑ k ∈ Finset.range N, ω ⟨k + 1, Nat.succ_pos k⟩) / 2 ≤
      ∑ k ∈ Finset.range N, q (k + 1)
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => by
      simpa only [div_eq_mul_inv] using hle ⟨k + 1, Nat.succ_pos k⟩)
  · intro j
    constructor
    · intro hj
      have hj' : sSup (trials j.val ∪ {0}) ≤ 0 := (hω j |>.trans hj).le
      exact hzero j.val hj'
    · intro hj
      obtain ⟨⟨hq, hqa, hcap⟩, hhalf⟩ := hpass j hj
      exact ⟨hq, hqa, hhalf, hcap⟩

set_option linter.unusedVariables false in
/-- Select localized strict capacity tests with arbitrarily large total received increment. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_localAdmissibleChain
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (w : IntrinsicConstants) (a : ℝ) (ha : 0 < a)
    (hdiv : DivergesWienerSeries
      (PParabolic.Coefficient.intrinsicWienerTerm
        hn p hp ν Λ ν₁ A Θ hΘ w.L w.Cstar w.four_lt_L w.Cstar_pos a ha))
    (H : ℝ) (hH : a < H) (Q : ReferenceCylinder n) (hzero : 0 ∈ cylinder Q) (J₀ : ℕ) (B : ℝ) :
    ∃ (N : ℕ) (indices : Fin N → {j : ℕ // 0 < j}) (q : Fin N → ℝ) (hq : ∀ k, 0 < q k ∧ q k ≤ a),
      StrictMono indices ∧ (∀ k, J₀ ≤ (indices k).val) ∧
        let d := fun k => PParabolic.Coefficient.CapacityDatum.ofBall
          (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha (indices k) (q k) (hq k).1 (hq k).2);
        let δ := fun k => if 2 < p.val then q k else w.c₀ * q k;
        (∀ k, w.Cstar * q k * intrinsicRadius p (indices k).val (q k) (hq k).1 ^ n <
          PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d k)) ∧
        B < (∑ k : Fin N, δ k) ∧ (∀ k, closure (cylinder (d k).toReferenceCylinder) ⊆ cylinder Q) ∧
        ∀ u v : Fin N, v.val = u.val + 1 →
          let s := intrinsicTime (indices u).val;
          let r := intrinsicRadius p (indices u).val (q u) (hq u).1;
          (2 < p.val → closure (cylinder (d v).toReferenceCylinder) ⊆
            euclideanBall (w.L * r) ×ˢ Ioo (-s) (s / 2)) ∧
          (p.val < 2 → closure (cylinder (d v).toReferenceCylinder) ⊆
            euclideanBall r ×ˢ Ioo (-w.η * s) (w.η * s)) := by
  let ω := PParabolic.Coefficient.intrinsicWienerTerm
    hn p hp ν Λ ν₁ A Θ hΘ w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
  obtain ⟨f, hf₀, hfdiv, hf⟩ := exists_admissibleIncrements hn p hp ν Λ ν₁ A Θ hΘ w a ha hdiv
  have hω₀ (j : {j : ℕ // 0 < j}) : 0 ≤ ω j := by
    unfold ω intrinsicWienerTerm
    refine le_csSup ⟨a, ?_⟩ (Or.inr rfl)
    rintro x (⟨_, hxa, _⟩ | hx)
    · exact hxa
    · simpa only [mem_singleton_iff.mp hx] using ha.le
  have hstrict (j : {j : ℕ // 0 < j}) (hj : 0 < f j) :
      ∃ (hja : f j ≤ a),
        w.Cstar * f j * intrinsicRadius p j.val (f j) hj ^ n <
          PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
            (PParabolic.Coefficient.CapacityDatum.ofBall
              (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j (f j) hj hja)) := by
    have hω : 0 < ω j :=
      lt_of_le_of_ne (hω₀ j) (fun h => (ne_of_gt hj) ((hf j).1 h.symm))
    obtain ⟨_, hja, _, hcap⟩ := (hf j).2 hω
    exact ⟨hja, hcap⟩
  let c : ℝ := if 2 < p.val then 1 else w.c₀
  have hc : 0 < c := by
    dsimp only [c]
    split_ifs
    · exact one_pos
    · exact w.c₀_pos
  obtain ⟨N, indices, hi, hmono, htail, hsum, hlocal, hnest⟩ :=
    intrinsicLocality hn p hp Θ hΘ w a ha f (fun j hj => (hstrict j hj).choose)
      hf₀ hfdiv (cylinder Q) ((isOpen_cylinder Q).mem_nhds hzero) J₀ (B / c)
  refine ⟨N, indices, fun k => f (indices k),
    fun k => ⟨hi k, (hstrict (indices k) (hi k)).choose⟩,
    hmono, htail, fun k => (hstrict (indices k) (hi k)).choose_spec, ?_, hlocal, hnest⟩
  have hgain := (div_lt_iff₀ hc).mp hsum
  rw [mul_comm, Finset.mul_sum] at hgain
  by_cases hp₂ : 2 < p.val
  · simpa only [c, if_pos hp₂, one_mul] using hgain
  · simpa only [c, if_neg hp₂] using hgain

open PParabolic.Boundary.Internal.Sufficiency in
set_option linter.unusedVariables false in
/-- Stop at the first prefix of the selected chain whose received sum exceeds `H - a`. -/
theorem _root_.PParabolic.Coefficient.Internal.stopAtHeight
    (a H : ℝ) (ha : 0 < a) (hH : a < H) (M : ℕ) (δ : Fin M → ℝ)
    (hδ : ∀ k, 0 < δ k) (htotal : H - a < ∑ k : Fin M, δ k) :
    ∃ N : ℕ, 0 < N ∧ N ≤ M ∧ H - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ N ∧
      ∀ k : ℕ, k < N → a ≤ H - PParabolic.Boundary.Internal.Sufficiency.prefixSum δ k := by
  classical
  have hex : ∃ k : ℕ, k ≤ M ∧ H - a < prefixSum δ k :=
    ⟨M, le_rfl, by simpa only [prefixSum, Fin.is_lt, Finset.filter_true] using htotal⟩
  have hstop := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.pos_of_ne_zero ?_, hstop.1, hstop.2, ?_⟩
  · intro hzero
    have hcross := hstop.2
    rw [hzero, prefixSum_zero] at hcross
    exact (not_lt_of_ge (sub_nonneg.mpr hH.le)) hcross
  · intro k hk
    apply le_sub_comm.mpr
    apply le_of_not_gt
    intro hcross
    exact Nat.find_min hex hk ⟨(Nat.le_of_lt hk).trans hstop.1, hcross⟩

set_option linter.unusedVariables false in
/-- Fit the terminal cylinder inside the open receiving windows of the last trial. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_finalCylinder
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Ω : PerronDomain n)
    (w : IntrinsicConstants) (hrec : ReceptionAt p A w) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
    let d := CapacityDatum.ofBall
      (intrinsicCapacityData p Ω.carrier Ω.isOpen w.L w.four_lt_L a ha j q hq hqa);
    let r := intrinsicRadius p j.val q hq;
    let s := intrinsicTime j.val;
    w.Cstar * q * r ^ n < PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d →
      ∃ Q : ReferenceCylinder n, 0 ∈ cylinder Q ∧
        (2 < p.val → closure (cylinder Q) ⊆ euclideanBall (w.L * r) ×ˢ Ioo (-s) (s / 2)) ∧
        (p.val < 2 → closure (cylinder Q) ⊆ euclideanBall r ×ˢ Ioo (-w.η * s) (w.η * s)) := by
  intro d r s _hcap
  obtain ⟨hs, hr, _⟩ := Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq
  have hradius : 0 < r / 2 := half_pos hr
  let τ := min (s / 2) (w.η * s) / 2
  have hmargin : 0 < min (s / 2) (w.η * s) := lt_min (half_pos hs) (mul_pos w.η_pos hs)
  have hτ : 0 < τ := half_pos hmargin
  have hτdeg : τ < s / 2 := (half_lt_self hmargin).trans_le (min_le_left _ _)
  have hτsing : τ < w.η * s := (half_lt_self hmargin).trans_le (min_le_right _ _)
  have htime : -τ < τ := (neg_lt_zero.mpr hτ).trans hτ
  let Q : ReferenceCylinder n := ⟨ReferenceDomain.ofBall (r / 2) hradius, -τ, τ, htime⟩
  have hzero : (0 : Space n) ∈ euclideanBall (r / 2) := by
    change spatialLength (0 : Space n) < r / 2
    rw [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_zero, norm_zero]
    exact hradius
  have hclosed : closure (cylinder Q) ⊆ {x : Space n | spatialLength x ≤ r / 2} ×ˢ Icc (-τ) τ :=
    closure_minimal (fun _ hz => ⟨(show spatialLength _ < r / 2 from hz.1).le,
      Ioo_subset_Icc_self hz.2⟩)
      ((isClosed_le Analysis.continuous_spatialLength continuous_const).prod isClosed_Icc)
  have hL : 1 < w.L := (by norm_num : (1 : ℝ) < 4).trans w.four_lt_L
  refine ⟨Q, ⟨hzero, neg_lt_zero.mpr hτ, hτ⟩, ?_, ?_⟩
  · intro _ z hz
    obtain ⟨hx, ht⟩ := hclosed hz
    exact ⟨hx.trans_lt ((half_lt_self hr).trans (lt_mul_of_one_lt_left hr hL)),
      (neg_lt_neg (hτdeg.trans (half_lt_self hs))).trans_le ht.1, ht.2.trans_lt hτdeg⟩
  · intro _ z hz
    obtain ⟨hx, ht⟩ := hclosed hz
    rw [neg_mul]
    exact ⟨hx.trans_lt (half_lt_self hr), (neg_lt_neg hτsing).trans_le ht.1, ht.2.trans_lt hτsing⟩

/-- Unite the retained compact trial sets inside the prescribed cylinder and strictly in the past. -/
theorem _root_.PParabolic.Coefficient.Internal.compactTrialUnion
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (p : Exponent) (w : IntrinsicConstants)
    (a : ℝ) (ha : 0 < a) (Q : ReferenceCylinder n) (N : ℕ)
    (indices : Fin N → {j : ℕ // 0 < j}) (q : Fin N → ℝ)
    (hq : ∀ k, 0 < q k ∧ q k ≤ a) :
    let d := fun k => PParabolic.Coefficient.CapacityDatum.ofBall
      (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha (indices k) (q k) (hq k).1 (hq k).2);
    (∀ k, cylinder (d k).toReferenceCylinder ⊆ cylinder Q) →
    let K := ⋃ k, (d k).compactSet;
    IsCompact K ∧ K ⊆ cylinder Q ∩ {z | z.2 < 0} ∧ K ⊆ Θᶜ := by
  intro d hlocal K
  refine ⟨isCompact_iUnion (fun k => (d k).isCompact), subset_inter_iff.mp ?_⟩
  intro z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  have hQ : z ∈ cylinder Q := hlocal k ((d k).subset hk)
  let s := intrinsicTime (indices k).val
  let r := intrinsicRadius p (indices k).val (q k) (hq k).1
  change z ∈ Θᶜ ∩ (closure (euclideanBall r) ×ˢ Icc (-4 * s) (-2 * s)) at hk
  have hs : 0 < s :=
    (Equation.Internal.Sufficiency.intrinsic_radius_identity p (indices k).val (q k) (hq k).1).1
  exact ⟨⟨hQ, hk.2.2.2.trans_lt (mul_neg_of_neg_of_pos (by norm_num) hs)⟩, hk.1⟩

end PParabolic.Coefficient.Internal

open scoped Topology

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The compact reduction has zero limits at the artificial bottom and sides in
`lem:local-majorant-comparison`. A single same-field penalty of a higher smooth
obstacle gives a continuous upper bound with these boundary values. -/
theorem compactContinuousReferenceBoundary (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∀ z ∈ parabolicBoundary d.domain.carrier d.bottom d.top, z ∉ d.compactSet →
      Tendsto (Internal.cylinderReduction p A d)
        (comap Subtype.val (𝓝[cylinder d.toReferenceCylinder] z)) (𝓝 0) := by
  let Q := d.toReferenceCylinder
  let Ω := continuation Q.domain Q.bottom
  let C := cylinder Q
  let a := d.height + 1
  have ha : 0 ≤ a := add_nonneg d.height_pos.le zero_le_one
  obtain ⟨η, hη, hηc, hηC, hη01, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff d.isCompact (isOpen_cylinder Q) d.subset
  obtain ⟨V, _, hKV, hηV⟩ := mem_nhdsSet_iff_exists.mp hηone
  have hηoneK : EqOn η (fun _ => 1) d.compactSet := fun _ hy => hηV (hKV hy)
  have hψC : tsupport (fun y => a * η y) ⊆ C := tsupport_mul_subset_right.trans hηC
  have hψa (y : Space n × ℝ) : a * η y ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hη01 y).2 ha
  let ψ : ObstacleDatum Q.domain Q.bottom :=
    ⟨fun y => a * η y, fun y => mul_nonneg ha (hη01 y).1,
      ⟨a, by rintro _ ⟨y, rfl⟩; exact hψa y⟩,
      hηc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right,
      hψC.trans (cylinder_subset_continuation Q)⟩
  have hψ : Continuous ψ.function := continuous_const.mul hη.continuous
  obtain ⟨u, G, hu, horder, hclosed, v, _, hv, _, hlim, _⟩ :=
    Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψC
  have hKΩ : d.compactSet ⊆ Ω := d.subset.trans (cylinder_subset_continuation Q)
  have hvK (y : Space n × ℝ) (hy : y ∈ d.compactSet) : a ≤ v y := by
    have h := le_balayage_of_continuousOn p A ψ hψ.continuousOn ⟨y, hKΩ hy⟩
    rw [← hv ⟨y, hKΩ hy⟩] at h
    have hψy : ψ.function y = a := by
      change a * η y = a
      rw [hηoneK hy, mul_one]
    exact EReal.coe_le_coe_iff.mp (by simpa only [hψy] using h)
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact d.isCompact).mp
    (hlim.mono hKΩ)
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one).exists
  have huK (y : Space n × ℝ) (hy : y ∈ d.compactSet) : d.height ≤ u k y := by
    have hnear := hk y hy
    rw [Real.dist_eq] at hnear
    have hvy : d.height + 1 ≤ v y := hvK y hy
    linarith only [hvy, (abs_lt.mp hnear).2]
  have hucont : ContinuousOn (u k) Ω := by
    intro y hy
    have hyt : y.2 < y.2 + 1 := lt_add_one _
    have hyS : y ∈ spaceTimeCylinder Q.domain.carrier Q.bottom (y.2 + 1) :=
      ⟨hy.1, hy.2, hyt⟩
    have hS : IsOpen (spaceTimeCylinder Q.domain.carrier Q.bottom (y.2 + 1)) :=
      Q.domain.isOpen.prod isOpen_Ioo
    have hc := (hclosed k _ (hy.2.trans hyt)).1.mono
      (Set.prod_mono subset_closure Ioo_subset_Icc_self)
    exact ((hc y hyS).continuousAt (hS.mem_nhds hyS)).continuousWithinAt
  have hub (y : Space n × ℝ) (hy : y ∈ Ω) : u k y ∈ Icc 0 a :=
    ⟨(horder k y hy).1, (horder k y hy).2.1.trans (horder k y hy).2.2⟩
  have hsuper := Internal.penalty_ray_superparabolic hn p hp ν Λ ν₁ A Q a ψ k (u k) (G k)
    (hu k) hucont hub
  let w : Internal.pointwiseMajorants p A Ω (compactObstacle d).function :=
    ⟨fun y => (u k y : EReal), hsuper.2, fun y hy => by
      refine ⟨EReal.coe_nonneg.mpr (hub y hy).1, EReal.coe_le_coe_iff.mpr ?_⟩
      change d.compactSet.indicator (fun _ => d.height) y ≤ u k y
      by_cases hyK : y ∈ d.compactSet
      · rw [indicator_of_mem hyK]
        exact huK y hyK
      · rw [indicator_of_notMem hyK]
        exact (hub y hy).1⟩
  have hreduce (y : C) : Internal.cylinderReduction p A d y ≤ (u k y.val : EReal) := by
    have hy := cylinder_subset_continuation Q y.property
    have hminor := (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω
      (isOpen_continuation Q.domain Q.bottom)
      (Internal.pointwiseReduction p A Ω (compactObstacle d).function)).2.1 y.val hy
    exact hminor.trans (iInf_le (fun q : Internal.pointwiseMajorants p A Ω
      (compactObstacle d).function => q.val y.val) w)
  intro z hz _
  let B := closure Q.domain.carrier ×ˢ Icc Q.bottom Q.top
  have hCB : C ⊆ B := Set.prod_mono subset_closure Ioo_subset_Icc_self
  obtain ⟨hc, hbottom, hside⟩ := hclosed k Q.top Q.bottom_lt_top
  have hzB : z ∈ B := by
    rcases hz with hz | hz
    · exact ⟨hz.1, (mem_singleton_iff.mp hz.2).symm ▸
        left_mem_Icc.mpr Q.bottom_lt_top.le⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hz0 : u k z = 0 := by
    rcases hz with hz | hz
    · change u k (z.1, z.2) = 0
      rw [mem_singleton_iff.mp hz.2]
      exact hbottom z.1 hz.1
    · exact hside z.1 hz.1 z.2 hz.2
  have hlim0 : Tendsto (u k) (𝓝[C] z) (𝓝 0) :=
    hz0 ▸ (hc z hzB).mono_left (nhdsWithin_mono z hCB)
  have hval : Tendsto (Subtype.val : C → Space n × ℝ)
      (comap Subtype.val (𝓝[C] z)) (𝓝[C] z) := map_comap_le
  have hcoe : Tendsto (fun r : ℝ => (r : EReal)) (𝓝 0) (𝓝 0) := by
    simpa only [EReal.coe_zero] using
      (continuous_coe_real_ereal.continuousAt (x := (0 : ℝ))).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hcoe.comp (hlim0.comp hval))
    (fun y => balayage_nonneg p A (compactObstacle d) (Q.rayInclusion y)) hreduce

/-- The ray reduction lies below every nonnegative cylinder majorant of the compact obstacle. -/
theorem localMajorantComparisonPunctured (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (w : (Space n × ℝ) → EReal)
    (hw : Coefficient.IsSuperparabolic p A (cylinder d.toReferenceCylinder) w)
    (h0 : ∀ z ∈ cylinder d.toReferenceCylinder, 0 ≤ w z)
    (hK : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∀ z : cylinder d.toReferenceCylinder,
      Internal.continuationReduction p A d (d.toReferenceCylinder.rayInclusion z) ≤ w z.val := by
  classical
  let Q := d.toReferenceCylinder
  let C := cylinder Q
  let U := C \ d.compactSet
  have hC : IsOpen C := isOpen_cylinder Q
  have hU : IsOpen U := hC.sdiff d.isCompact.isClosed
  have hUC : U ⊆ C := sdiff_subset
  have hUb : Bornology.IsBounded U :=
    (Q.domain.isBounded.prod (Metric.isBounded_Ioo Q.bottom Q.top)).subset hUC
  have hUoff : U ⊆ continuation d.domain d.bottom \ d.compactSet :=
    fun _ hy => ⟨cylinder_subset_continuation Q hy.1, hy.2⟩
  obtain ⟨u, _, hu, _, _, hsolution, hcontinuous⟩ :=
    compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  have hheight (y : Space n × ℝ) (hy : y ∈ C) : (u y : EReal) ≤ (d.height : EReal) :=
    EReal.coe_le_coe_iff.mpr (hu (Q.rayInclusion ⟨y, hy⟩)).2.2
  have hlocal : Internal.locallyBoundedValues U u := by
    intro y _
    refine ⟨d.height, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    have hb := (hu (Q.rayInclusion ⟨x, hUC hx⟩)).2
    exact (abs_of_nonneg hb.1).trans_le hb.2
  have hweak : Coefficient.IsWeakSubsolution p A U u :=
    (Coefficient.isWeakSolution_iff_super_and_sub.mp (hsolution.restrict hU hUoff)).2
  let v (y : Space n × ℝ) : EReal :=
    @dite EReal (y ∈ U) (Classical.propDecidable _)
      (fun hy => -essLiminf U (fun x => -u x) ⟨y, hy⟩) (fun _ => 0)
  have hv : Coefficient.IsSubparabolic p A U v :=
    (weakToComparison hn p hp ν Λ ν₁ A U hU u hlocal).2 hweak
  have hvEq (y : Space n × ℝ) (hy : y ∈ U) : v y = (u y : EReal) := by
    have hc : ContinuousAt (fun x => -u x) y :=
      ((hcontinuous.mono hUoff) y hy).neg.continuousAt (hU.mem_nhds hy)
    have hlim := Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      U hU (fun x => -u x) ⟨y, hy⟩ hc
    simp only [v, dif_pos hy, hlim, EReal.coe_neg, neg_neg]
  have hfront (ζ : Space n × ℝ) (hζ : ζ ∈ frontier U) (hζt : ζ.2 < Q.top) :
      (⊥ : EReal) < liminf w (𝓝[U] ζ) ∧ limsup v (𝓝[U] ζ) < ⊤ ∧
        limsup v (𝓝[U] ζ) ≤ liminf w (𝓝[U] ζ) := by
    have hw0 : (0 : EReal) ≤ liminf w (𝓝[U] ζ) :=
      le_liminf_of_le (h := eventually_mem_nhdsWithin.mono fun y hy => h0 y (hUC hy))
    have hvheight : limsup v (𝓝[U] ζ) ≤ (d.height : EReal) :=
      limsup_le_of_le (h := eventually_mem_nhdsWithin.mono fun y hy =>
        (hvEq y hy).le.trans (hheight y (hUC hy)))
    refine ⟨EReal.bot_lt_zero.trans_le hw0, hvheight.trans_lt (EReal.coe_lt_top _), ?_⟩
    by_cases hζC : ζ ∈ C
    · have hζK : ζ ∈ d.compactSet := by
        by_contra hζK
        exact (hU.frontier_eq ▸ hζ).2 ⟨hζC, hζK⟩
      have hwζ : w ζ ≤ liminf w (𝓝[U] ζ) :=
        lowerSemicontinuousWithinAt_iff_le_liminf.mp ((hw.2.1 ζ hζC).mono hUC)
      exact hvheight.trans ((hK ζ hζK).trans hwζ)
    · have hζB : ζ ∈ closure Q.domain.carrier ×ˢ Icc Q.bottom Q.top :=
        closure_minimal (hUC.trans (prod_mono subset_closure Ioo_subset_Icc_self))
          (isClosed_closure.prod isClosed_Icc) (frontier_subset_closure hζ)
      have hζbd : ζ ∈ parabolicBoundary d.domain.carrier d.bottom d.top := by
        by_cases ht : ζ.2 = Q.bottom
        · exact Or.inl ⟨hζB.1, ht⟩
        · have hb : Q.bottom < ζ.2 := lt_of_le_of_ne hζB.2.1 (Ne.symm ht)
          have hx : ζ.1 ∉ Q.domain.carrier := fun hx => hζC ⟨hx, hb, hζt⟩
          exact Or.inr ⟨Q.domain.isOpen.frontier_eq.symm ▸ ⟨hζB.1, hx⟩, hζB.2⟩
      have hlim := compactContinuousReferenceBoundary hn p hp ν Λ ν₁ A d ζ hζbd
        (fun hζK => hζC (d.subset hζK))
      have hlimu : Tendsto (fun y : C => (u y.val : EReal))
          (comap Subtype.val (𝓝[C] ζ)) (𝓝 0) :=
        hlim.congr fun y => (hu (Q.rayInclusion y)).1.symm
      have hmap : map (Subtype.val : C → Space n × ℝ)
          (comap Subtype.val (𝓝[C] ζ)) = 𝓝[C] ζ :=
        map_comap_of_mem (by rw [Subtype.range_val]; exact self_mem_nhdsWithin)
      have hzero : Tendsto (fun y => (u y : EReal)) (𝓝[U] ζ) (𝓝 0) := by
        refine Tendsto.mono_left ?_ (nhdsWithin_mono ζ hUC)
        rw [← hmap, tendsto_map'_iff]
        exact hlimu
      let : NeBot (𝓝[U] ζ) :=
        mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
      rw [limsup_congr (eventually_mem_nhdsWithin.mono fun y hy => hvEq y hy), hzero.limsup_eq]
      exact hw0
  intro z
  rw [← (hu (Q.rayInclusion z)).1]
  change (u z.val : EReal) ≤ w z.val
  by_cases hzK : z.val ∈ d.compactSet
  · exact (hheight z.val z.property).trans (hK z.val hzK)
  · have hzU : z.val ∈ U := ⟨z.property, hzK⟩
    rw [← hvEq z.val hzU]
    exact stoppedOpenSetComparison hn p hp ν Λ ν₁ A U hU hUb Q.top w v
      (hw.restrict hU hUC) hv hfront z.val hzU z.property.2.2

/-- Comparison with a pointwise obstacle majorant on the finite reference cylinder. -/
theorem localMajorantComparison (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (w : (Space n × ℝ) → EReal)
    (hw : Coefficient.IsSuperparabolic p A (cylinder d.toReferenceCylinder) w)
    (h0 : ∀ z ∈ cylinder d.toReferenceCylinder, 0 ≤ w z)
    (hK : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∀ z : cylinder d.toReferenceCylinder, Internal.cylinderReduction p A d z ≤ w z.val :=
  localMajorantComparisonPunctured hn p hp ν Λ ν₁ A d w hw h0 hK

open Analysis.Comparison (lowerRegularization lowerRegularization_mono_domain
  lowerRegularization_mono_on)
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)

/-- Regularizing the finite-cylinder reduction gives the restriction of the ray balayage. -/
theorem compactBalayageFiniteCylinderAgreement (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∀ z : cylinder d.toReferenceCylinder,
      lowerRegularization (cylinder d.toReferenceCylinder)
        (Internal.pointwiseReduction p A (cylinder d.toReferenceCylinder)
          (d.compactSet.indicator fun _ => d.height)) z.val = Internal.cylinderReduction p A d z := by
  let Q := d.toReferenceCylinder
  let C := cylinder Q
  let Ω := continuation Q.domain Q.bottom
  let ψ := d.compactSet.indicator (fun _ => d.height)
  let rC := Internal.pointwiseReduction p A C ψ
  let rΩ := Internal.pointwiseReduction p A Ω ψ
  have hC : IsOpen C := isOpen_cylinder Q
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have hCΩ : C ⊆ Ω := cylinder_subset_continuation Q
  intro z
  change lowerRegularization C rC z.val = lowerRegularization Ω rΩ z.val
  apply le_antisymm
  · have hraw : ∀ y ∈ C, rC y ≤ rΩ y := by
      intro y _
      apply le_iInf
      intro v
      let vC : Internal.pointwiseMajorants p A C ψ :=
        ⟨v.val, v.property.1.restrict hC hCΩ, fun x hx => v.property.2 x (hCΩ hx)⟩
      exact iInf_le (fun w : Internal.pointwiseMajorants p A C ψ => w.val y) vC
    exact (lowerRegularization_mono_on C rC rΩ hraw z.val).trans
      (lowerRegularization_mono_domain C Ω rΩ hCΩ z.val)
  · have hlsc := (lowerRegularization_is_lsc_envelope Ω hΩ rΩ).1.mono hCΩ
    refine (lowerRegularization_is_lsc_envelope C hC rC).2.2
      (lowerRegularization Ω rΩ) hlsc ?_ z.val z.property
    intro y hy
    apply le_iInf
    intro w
    have hwK (x : Space n × ℝ) (hx : x ∈ d.compactSet) : (d.height : EReal) ≤ w.val x := by
      have hw := (w.property.2 x (d.subset hx)).2
      simpa only [ψ, indicator_of_mem hx] using hw
    exact localMajorantComparison hn p hp ν Λ ν₁ A d w.val ⟨hC, w.property.1⟩
      (fun x hx => (w.property.2 x hx).1) hwK ⟨y, hy⟩

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

open Analysis.Comparison (lowerRegularization)

set_option linter.unusedVariables false in
/-- Each strict capacity test gives its branch increment on the next cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.receiveIncrement
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Ω : PerronDomain n)
    (w : IntrinsicConstants) (hrec : ReceptionAt p A w) (a : ℝ) (ha : 0 < a) (N : ℕ)
    (indices : Fin N → {j : ℕ // 0 < j}) (q : Fin N → ℝ) (hq : ∀ k, 0 < q k ∧ q k ≤ a)
    (Qlast : ReferenceCylinder n) (hzero : 0 ∈ cylinder Qlast) :
    let d := fun k => PParabolic.Coefficient.CapacityDatum.ofBall
      (intrinsicCapacityData p Ω.carrier Ω.isOpen w.L w.four_lt_L a ha (indices k) (q k) (hq k).1 (hq k).2);
    let Qnext := fun k : Fin N =>
      if hk : k.val + 1 < N then (d ⟨k.val + 1, hk⟩).toReferenceCylinder else Qlast;
    let δ := fun k => if 2 < p.val then q k else w.c₀ * q k;
    (∀ k, w.Cstar * q k * intrinsicRadius p (indices k).val (q k) (hq k).1 ^ n <
      PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d k)) →
    (∀ k, let s := intrinsicTime (indices k).val;
      let r := intrinsicRadius p (indices k).val (q k) (hq k).1;
      (2 < p.val → closure (cylinder (Qnext k)) ⊆ euclideanBall (w.L * r) ×ˢ Ioo (-s) (s / 2)) ∧
      (p.val < 2 → closure (cylinder (Qnext k)) ⊆ euclideanBall r ×ˢ Ioo (-w.η * s) (w.η * s))) →
    ∀ k (z : continuation (d k).domain (d k).bottom), z.val ∈ cylinder (Qnext k) →
      δ k ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (d k) z := by
  intro d Qnext δ hcapacity hfit k z hz
  let j := indices k
  let r := intrinsicRadius p j.val (q k) (hq k).1
  let s := intrinsicTime j.val
  have hmass := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A (d k) _).mpr rfl
  have htrial : q k ∈ intrinsicTrialSet p A w Ω.carrier Ω.isOpen a ha j.val :=
    ⟨j.property, (hq k).1, (hq k).2, _, hmass.1, hcapacity k⟩
  have hreceive : ReceivesOn p A w (q k) r s (d k) :=
    received_intrinsic_trial p A w hrec Ω.carrier Ω.isOpen a ha j.val (q k) (hq k).1 htrial
  have hbound : ∃ hz' : z.val ∈ cylinder (d k).toReferenceCylinder,
      (δ k : EReal) ≤ cylinderReduction p A (d k) ⟨z.val, hz'⟩ := by
    by_cases hdeg : 2 < p.val
    · have hwindow := (hfit k).1 hdeg (subset_closure hz)
      simpa only [δ, if_pos hdeg] using
        hreceive.1 hdeg z.val.1 hwindow.1 z.val.2 (Ioo_subset_Icc_self hwindow.2)
    · have hsing : p.val < 2 := hp.elim And.right (fun h => (hdeg h).elim)
      have hwindow := (hfit k).2 hsing (subset_closure hz)
      simpa only [δ, if_neg hdeg, EReal.coe_mul] using
        hreceive.2 hsing z.val.1 hwindow.1 z.val.2 (Ioo_subset_Icc_self hwindow.2)
  obtain ⟨hz', hbound⟩ := hbound
  let z' : cylinder (d k).toReferenceCylinder := ⟨z.val, hz'⟩
  have hagree := Internal.compactBalayageFiniteCylinderAgreement hn p hp ν Λ ν₁ A (d k) z'
  have hvalue := ((compactPotential_characterization hn p hp ν Λ ν₁ A (d k) _).mpr rfl z).1
  apply EReal.coe_le_coe_iff.mp
  calc
    (δ k : EReal) ≤ lowerRegularization (cylinder (d k).toReferenceCylinder)
        (pointwiseReduction p A (cylinder (d k).toReferenceCylinder)
          ((d k).compactSet.indicator fun _ => (d k).height)) z.val :=
      hbound.trans_eq hagree.symm
    _ = (compactPotential hn p hp ν Λ ν₁ A (d k) z : EReal) :=
      hagree.trans (show cylinderReduction p A (d k) z' = _ from hvalue.symm)

/-- Strictly past compact obstacles give a continuous potential at the origin. -/
theorem _root_.PParabolic.Coefficient.Internal.saturationContinuousAtOrigin
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n)
    (hzero : 0 ∈ continuation d.domain d.bottom) (hpast : (∀ z ∈ d.compactSet, z.2 < 0)) :
    ContinuousAt (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d) ⟨0,hzero⟩ := by
  have hnot : (0 : Space n × ℝ) ∉ d.compactSet := fun h => (lt_irrefl (0 : ℝ)) (hpast 0 h)
  have hopen : IsOpen (continuation d.domain d.bottom \ d.compactSet) :=
    (isOpen_continuation _ _).sdiff d.isCompact.isClosed
  have hz : (0 : Space n × ℝ) ∈ continuation d.domain d.bottom \ d.compactSet := ⟨hzero, hnot⟩
  obtain ⟨u, _, hu, _, _, _, hcont⟩ := Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  rw [← (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hu]
  have hval : ContinuousAt (Subtype.val : continuation d.domain d.bottom → Space n × ℝ) ⟨0, hzero⟩ :=
    continuous_subtype_val.continuousAt
  exact ContinuousAt.comp_of_eq ((hcont 0 hz).continuousAt (hopen.mem_nhds hz)) hval rfl

/-- Add the trial potential and the received increment to the current lower bound. -/
theorem _root_.PParabolic.Coefficient.Internal.shiftedMajorantComparison
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d e : PParabolic.Coefficient.CapacityDatum n)
    (hQ : cylinder e.toReferenceCylinder ⊆ continuation d.domain d.bottom)
    (hK : e.compactSet ⊆ d.compactSet) (b δ : ℝ) (hh : e.height ≤ d.height - b)
    (Qnext : ReferenceCylinder n) (hnext : cylinder Qnext ⊆ cylinder e.toReferenceCylinder)
    (hreceive : ∀ z : continuation e.domain e.bottom, z.val ∈ cylinder Qnext →
      δ ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A e z)
    (v : PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom (compactObstacle d))
    (hb : ∀ z ∈ cylinder e.toReferenceCylinder, (b : EReal) ≤ v.val z) :
    (∀ z : continuation e.domain e.bottom, z.val ∈ cylinder e.toReferenceCylinder →
      (b + PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A e z : ℝ) ≤ v.val z) ∧
    ∀ z ∈ cylinder Qnext, (b + δ : ℝ) ≤ v.val z := by
  let C := cylinder e.toReferenceCylinder
  let w : Space n × ℝ → EReal := fun z => v.val z - (b : EReal)
  have hC : IsOpen C := isOpen_cylinder e.toReferenceCylinder
  have hv : Coefficient.IsSuperparabolic p A C v.val :=
    ⟨hC, v.property.1.restrict hC hQ⟩
  have hw : Coefficient.IsSuperparabolic p A C w := by
    simpa only [w, EReal.coe_neg, sub_eq_add_neg] using
      (Internal.constantShift p A C hC (fun _ => 0) v.val (-b)).2.2.2.1.mp hv
  have hw0 (z : Space n × ℝ) (hz : z ∈ C) : 0 ≤ w z := by
    have h := EReal.sub_le_sub (hb z hz) (le_refl (b : EReal))
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero] at h
    exact h
  have hwK (z : Space n × ℝ) (hz : z ∈ e.compactSet) : (e.height : EReal) ≤ w z := by
    have hd := (v.property.2 z (hQ (e.subset hz))).2
    change ((d.compactSet.indicator (fun _ => d.height) z : ℝ) : EReal) ≤ v.val z at hd
    rw [indicator_of_mem (hK hz)] at hd
    calc
      (e.height : EReal) ≤ ((d.height - b : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hh
      _ ≤ w z := by
        rw [EReal.coe_sub]
        exact EReal.sub_le_sub hd le_rfl
  have hcompare (z : continuation e.domain e.bottom) (hz : z.val ∈ C) :
      (b + compactPotential hn p hp ν Λ ν₁ A e z : ℝ) ≤ v.val z := by
    let x : cylinder e.toReferenceCylinder := ⟨z.val, hz⟩
    have hagree := Internal.compactBalayageFiniteCylinderAgreement hn p hp ν Λ ν₁ A e x
    have hlocal := Internal.localMajorantComparison hn p hp ν Λ ν₁ A e w hw hw0 hwK x
    have hvalue := ((compactPotential_characterization hn p hp ν Λ ν₁ A e _).mpr rfl z).1
    have hbound : (compactPotential hn p hp ν Λ ν₁ A e z : EReal) ≤ w z.val := calc
      _ = lowerRegularization C
          (pointwiseReduction p A C (e.compactSet.indicator fun _ => e.height)) z.val :=
        hvalue.trans hagree.symm
      _ ≤ w z.val := hagree.trans_le hlocal
    rw [EReal.coe_add, add_comm (b : EReal)]
    exact EReal.add_le_of_le_sub hbound
  refine ⟨hcompare, ?_⟩
  intro z hz
  have hz' := hnext hz
  let x : continuation e.domain e.bottom :=
    e.toReferenceCylinder.rayInclusion ⟨z, hz'⟩
  have hδ : b + δ ≤ b + compactPotential hn p hp ν Λ ν₁ A e x :=
    add_le_add_right (hreceive x hz) b
  exact (EReal.coe_le_coe_iff.mpr hδ).trans (hcompare x hz')

open PParabolic.Boundary.Internal.Sufficiency (prefixSum prefixSum_zero prefixSum_succ) in
set_option linter.unusedVariables false in
/-- Given a nested chain of received increments whose sum exceeds the target deficit, every
admissible structural majorant is bounded below by the accumulated increment on the final cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.iterateMajorants
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (w : IntrinsicConstants) (a : ℝ) (ha : 0 < a)
    (d : PParabolic.Coefficient.CapacityDatum n) (haH : a < d.height) (N : ℕ)
    (indices : Fin N → {j : ℕ // 0 < j}) (q : Fin N → ℝ) (hq : ∀ k, 0 < q k ∧ q k ≤ a)
    (hN : 0 < N) (Qlast : ReferenceCylinder n) :
    let e := fun k => PParabolic.Coefficient.CapacityDatum.ofBall
      (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha (indices k) (q k) (hq k).1 (hq k).2);
    let δ : Fin N → ℝ := fun k => if 2 < p.val then q k else w.c₀ * q k;
    (∀ k, cylinder (e k).toReferenceCylinder ⊆ cylinder d.toReferenceCylinder) →
    d.compactSet = (⋃ k, (e k).compactSet) →
    (∀ k : Fin N, a ≤ d.height - PParabolic.Boundary.Internal.Sufficiency.prefixSum δ k.val) →
    d.height - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ N →
    (∀ k, let Qnext := if hk : k.val + 1 < N then (e ⟨k.val + 1, hk⟩).toReferenceCylinder else Qlast;
      cylinder Qnext ⊆ cylinder (e k).toReferenceCylinder ∧
        ∀ z : continuation (e k).domain (e k).bottom, z.val ∈ cylinder Qnext →
          δ k ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (e k) z) →
    ∀ (v : PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom (compactObstacle d))
        z, z ∈ cylinder Qlast →
      (d.height - a : ℝ) < (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ N : EReal) ∧
        (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ N : EReal) ≤ v.val z := by
  intro e δ hlocal hunion hresidual hcross hreceive v
  let Q (m : ℕ) : ReferenceCylinder n :=
    if hm : m < N then (e ⟨m, hm⟩).toReferenceCylinder else Qlast
  have htrial (k : Fin N) : Q k.val = (e k).toReferenceCylinder := dif_pos k.isLt
  have hRay (k : Fin N) : cylinder (e k).toReferenceCylinder ⊆ continuation d.domain d.bottom :=
    (hlocal k).trans (cylinder_subset_continuation d.toReferenceCylinder)
  have hK (k : Fin N) : (e k).compactSet ⊆ d.compactSet := by
    rw [hunion]
    exact subset_iUnion (fun i => (e i).compactSet) k
  have hbound (m : ℕ) (hm : m ≤ N) : ∀ z ∈ cylinder (Q m), (prefixSum δ m : EReal) ≤ v.val z := by
    induction m with
    | zero =>
      rw [htrial ⟨0, hN⟩, prefixSum_zero, EReal.coe_zero]
      exact fun z hz => (v.property.2 z (hRay ⟨0, hN⟩ hz)).1
    | succ m ih =>
      have hm' : m < N := hm
      let k : Fin N := ⟨m, hm'⟩
      have hb : ∀ z ∈ cylinder (e k).toReferenceCylinder, (prefixSum δ m : EReal) ≤ v.val z := by
        rw [← htrial k]
        exact ih (Nat.le_of_lt hm')
      have hrecv := hreceive k
      change cylinder (Q (m + 1)) ⊆ cylinder (e k).toReferenceCylinder ∧
        (∀ z : continuation (e k).domain (e k).bottom, z.val ∈ cylinder (Q (m + 1)) →
          δ k ≤ compactPotential hn p hp ν Λ ν₁ A (e k) z) at hrecv
      have hh : (e k).height ≤ d.height - prefixSum δ m := hresidual k
      have hnext := (shiftedMajorantComparison hn p hp ν Λ ν₁ A d (e k) (hRay k) (hK k)
        (prefixSum δ m) (δ k) hh (Q (m + 1)) hrecv.1 hrecv.2 v hb).2
      rw [prefixSum_succ δ m hm']
      exact hnext
  intro z hz
  have hlast : Q N = Qlast := dif_neg (Nat.lt_irrefl N)
  rw [← hlast] at hz
  exact ⟨EReal.coe_lt_coe_iff.mpr hcross, hbound N le_rfl z hz⟩

open PParabolic.Boundary.Internal.Sufficiency (prefixSum) in
set_option linter.unusedVariables false in
/-- The common majorant bound on the open terminal cylinder passes to the compact potential. -/
theorem _root_.PParabolic.Coefficient.Internal.saturationBound
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (w : IntrinsicConstants) (hrec : ReceptionAt p A w)
    (a : ℝ) (ha : 0 < a)
    (hdiv : DivergesWienerSeries (PParabolic.Coefficient.intrinsicWienerTerm
      hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha))
    (d : CapacityDatum n) (haH : a < d.height) (N : ℕ)
    (indices : Fin N → {j : ℕ // 0 < j}) (q : Fin N → ℝ) (hq : ∀ k, 0 < q k ∧ q k ≤ a)
    (Qlast : ReferenceCylinder n) (hzero : 0 ∈ cylinder Qlast)
    (hQ : cylinder Qlast ⊆ cylinder d.toReferenceCylinder) :
    let e := fun k => CapacityDatum.ofBall
      (intrinsicCapacityData p Ω.carrier Ω.isOpen w.L w.four_lt_L a ha (indices k) (q k)
        (hq k).1 (hq k).2);
    let δ : Fin N → ℝ := fun k => if 2 < p.val then q k else w.c₀ * q k;
    d.compactSet = (⋃ k, (e k).compactSet) →
    d.height - a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ N →
    (∀ (v : PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom (compactObstacle d))
        z, z ∈ cylinder Qlast →
      (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ N : EReal) ≤ v.val z) →
    ∀ z : continuation d.domain d.bottom, z.val ∈ cylinder Qlast →
      d.height - a ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d z := by
  intro e δ _hunion hcross hmajorants z hz
  let U := continuation d.domain d.bottom
  let R := pointwiseReduction p A U (compactObstacle d).function
  have hQU : cylinder Qlast ⊆ U :=
    hQ.trans (cylinder_subset_continuation d.toReferenceCylinder)
  have hraw (y : Space n × ℝ) (hy : y ∈ cylinder Qlast) :
      (prefixSum δ N : EReal) ≤ R y :=
    le_iInf fun v => hmajorants v y hy
  have hreg : (prefixSum δ N : EReal) ≤ continuationReduction p A d z :=
    Analysis.Comparison.le_lowerRegularization_of_continuousOn U (cylinder Qlast)
      (isOpen_cylinder Qlast) hQU R (fun _ => prefixSum δ N) continuousOn_const hraw z.val hz
  have hvalue := ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl z).1
  rw [← hvalue] at hreg
  exact hcross.le.trans (EReal.coe_le_coe_iff.mp hreg)

open PParabolic.Boundary.Internal.Sufficiency (prefixSum prefixSum_zero prefixSum_succ) in
open scoped Topology in
/-- The stopped chain gives the finite-union potential and its near-origin bound in `prop:saturation`. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_saturatedCompactPotential
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Ω : PerronDomain n)
    (w : IntrinsicConstants) (hrec : ReceptionAt p A w) (a : ℝ) (ha : 0 < a)
    (hdiv : DivergesWienerSeries (PParabolic.Coefficient.intrinsicWienerTerm
      hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha))
    (H : ℝ) (hH : a < H) (Q : ReferenceCylinder n) (hzero : 0 ∈ cylinder Q) (J₀ : ℕ) :
    ∃ (N : ℕ) (indices : Fin N → {j : ℕ // 0 < j}) (q : Fin N → ℝ)
      (hq : ∀ k, 0 < q k ∧ q k ≤ a) (d : PParabolic.Coefficient.CapacityDatum n),
      StrictMono indices ∧ (∀ k, J₀ ≤ (indices k).val) ∧ d.toReferenceCylinder = Q ∧
      d.height = H ∧ d.compactSet = (⋃ k, (PParabolic.Coefficient.CapacityDatum.ofBall
        (intrinsicCapacityData p Ω.carrier Ω.isOpen w.L w.four_lt_L a ha (indices k) (q k)
          (hq k).1 (hq k).2)).compactSet) ∧
      d.compactSet ⊆ Ω.carrierᶜ ∩ {z | z.2 < 0} ∧
      (∀ᶠ z : continuation d.domain d.bottom in Filter.comap Subtype.val (𝓝 (0 : Space n × ℝ)),
        H - a ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d z) ∧
      ∃ hz : 0 ∈ continuation d.domain d.bottom,
        ContinuousAt (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d) ⟨0,hz⟩ := by
  obtain ⟨M, fullIndices, fullQ, hfullQ, hmono, htail, hcapacity, htotal, hlocal, hnest⟩ :=
    exists_localAdmissibleChain hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen w a ha hdiv
      H hH Q hzero J₀ (H - a)
  let gain (k : Fin M) := if 2 < p.val then fullQ k else w.c₀ * fullQ k
  have hgain (k : Fin M) : 0 < gain k := by
    dsimp only [gain]
    split_ifs
    · exact (hfullQ k).1
    · exact mul_pos w.c₀_pos (hfullQ k).1
  obtain ⟨N, hN, hNM, hcross, hbefore⟩ := stopAtHeight a H ha hH M gain hgain htotal
  let indices (k : Fin N) := fullIndices (Fin.castLE hNM k)
  let q (k : Fin N) := fullQ (Fin.castLE hNM k)
  have hq (k : Fin N) : 0 < q k ∧ q k ≤ a := hfullQ (Fin.castLE hNM k)
  let e (k : Fin N) := CapacityDatum.ofBall
    (intrinsicCapacityData p Ω.carrier Ω.isOpen w.L w.four_lt_L a ha (indices k) (q k)
      (hq k).1 (hq k).2)
  let δ (k : Fin N) := gain (Fin.castLE hNM k)
  have hsums (m : ℕ) (hm : m ≤ N) : prefixSum δ m = prefixSum gain m := by
    induction m with
    | zero => rw [prefixSum_zero, prefixSum_zero]
    | succ m ih =>
      have hm' : m < N := hm
      rw [prefixSum_succ δ m hm', prefixSum_succ gain m (hm'.trans_le hNM), ih hm'.le]
      rfl
  have hcross' : H - a < prefixSum δ N := by
    rwa [hsums N le_rfl]
  have hresidual (k : Fin N) : a ≤ H - prefixSum δ k.val := by
    rw [hsums k.val k.isLt.le]
    exact hbefore k.val k.isLt
  have helocal (k : Fin N) : cylinder (e k).toReferenceCylinder ⊆ cylinder Q :=
    subset_closure.trans (hlocal (Fin.castLE hNM k))
  let r (k : Fin N) := intrinsicRadius p (indices k).val (q k) (hq k).1
  let s (k : Fin N) := intrinsicTime (indices k).val
  have hecapacity (k : Fin N) : w.Cstar * q k * r k ^ n <
      parabolicCapacity hn p hp ν Λ ν₁ A (e k) :=
    hcapacity (Fin.castLE hNM k)
  let last : Fin N := ⟨N - 1, by omega⟩
  obtain ⟨Qlast, hzeroLast, hlastDeg, hlastSing⟩ :=
    exists_finalCylinder hn p hp ν Λ ν₁ A Ω w hrec a ha (indices last) (q last)
      (hq last).1 (hq last).2 (hecapacity last)
  let Qnext (k : Fin N) :=
    if hk : k.val + 1 < N then (e ⟨k.val + 1, hk⟩).toReferenceCylinder else Qlast
  have hfit (k : Fin N) :
      (2 < p.val → closure (cylinder (Qnext k)) ⊆ euclideanBall (w.L * r k) ×ˢ
        Ioo (-s k) (s k / 2)) ∧
      (p.val < 2 → closure (cylinder (Qnext k)) ⊆ euclideanBall (r k) ×ˢ
        Ioo (-w.η * s k) (w.η * s k)) := by
    by_cases hk : k.val + 1 < N
    · rw [show Qnext k = (e ⟨k.val + 1, hk⟩).toReferenceCylinder from dif_pos hk]
      exact hnest (Fin.castLE hNM k) (Fin.castLE hNM ⟨k.val + 1, hk⟩) rfl
    · have hlast : k = last := Fin.ext (show k.val = N - 1 by have := k.isLt; omega)
      subst k
      rw [show Qnext last = Qlast from dif_neg hk]
      exact ⟨hlastDeg, hlastSing⟩
  have hnext (k : Fin N) : cylinder (Qnext k) ⊆ cylinder (e k).toReferenceCylinder := by
    intro z hz
    obtain ⟨hs, hr, _⟩ :=
      Equation.Internal.Sufficiency.intrinsic_radius_identity p (indices k).val (q k) (hq k).1
    change 0 < s k at hs
    change 0 < r k at hr
    have hL : 4 < w.L := w.four_lt_L
    change z ∈ euclideanBall (8 * w.L * r k) ×ˢ Ioo (-5 * s k) (s k)
    by_cases hdeg : 2 < p.val
    · obtain ⟨hx, ht₁, ht₂⟩ := (hfit k).1 hdeg (subset_closure hz)
      exact ⟨(show spatialLength z.1 < w.L * r k from hx).trans
          (mul_lt_mul_of_pos_right (by linarith only [hL]) hr),
        by linarith only [ht₁, hs], by linarith only [ht₂, hs]⟩
    · have hsing : p.val < 2 := hp.elim And.right (fun h => (hdeg h).elim)
      obtain ⟨hx, ht₁, ht₂⟩ := (hfit k).2 hsing (subset_closure hz)
      have hη : w.η * s k < s k := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right
          (w.η_lt_quarter.trans (by norm_num : (1 / 4 : ℝ) < 1)) hs
      rw [neg_mul] at ht₁
      exact ⟨(show spatialLength z.1 < r k from hx).trans
          (lt_mul_of_one_lt_left hr (by linarith only [hL])),
        by linarith only [ht₁, hη, hs], ht₂.trans hη⟩
  have hlastEq : Qnext last = Qlast := dif_neg (by change ¬ N - 1 + 1 < N; omega)
  have hlastLocal : cylinder Qlast ⊆ cylinder Q := by
    rw [← hlastEq]
    exact (hnext last).trans (helocal last)
  obtain ⟨hcompact, hinside, hexterior⟩ :=
    compactTrialUnion Ω.carrier Ω.isOpen p w a ha Q N indices q hq helocal
  let K := ⋃ k, (e k).compactSet
  let d : CapacityDatum n := ⟨Q, H, K, ha.trans hH, hcompact, fun _ hz => (hinside hz).1⟩
  have hreceive := receiveIncrement hn p hp ν Λ ν₁ A Ω w hrec a ha N indices q hq
    Qlast hzeroLast hecapacity hfit
  have hmajorants := iterateMajorants hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen w a ha d hH N
    indices q hq hN Qlast helocal rfl hresidual hcross' (fun k => ⟨hnext k, hreceive k⟩)
  have hbound := saturationBound hn p hp ν Λ ν₁ A Ω w hrec a ha hdiv d hH N indices q hq
    Qlast hzeroLast hlastLocal rfl hcross' (fun v z hz => (hmajorants v z hz).2)
  have hz : (0 : Space n × ℝ) ∈ continuation d.domain d.bottom :=
    cylinder_subset_continuation Q hzero
  refine ⟨N, indices, q, hq, d, fun _ _ h => hmono h, fun k => htail (Fin.castLE hNM k),
    rfl, rfl, rfl, fun _ hy => ⟨hexterior hy, (hinside hy).2⟩, ?_, ⟨hz, ?_⟩⟩
  · rw [Filter.eventually_comap]
    filter_upwards [(isOpen_cylinder Qlast).mem_nhds hzeroLast] with y hy z hzy
    exact hbound z (hzy ▸ hy)
  · exact saturationContinuousAtOrigin hn p hp ν Λ ν₁ A d hz (fun _ hy => (hinside hy).2)

end PParabolic.Coefficient.Internal
