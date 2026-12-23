/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness
public import PParabolic.Coefficient.Wiener.Condensers.IntrinsicCapacityData
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm
import PParabolic.Coefficient.Wiener.Necessity
import PParabolic.Coefficient.Wiener.Series
import PParabolic.Coefficient.Wiener.Singular.Upper
import PParabolic.Coefficient.Wiener.Interior
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization

/-! Prescribed comparisons, series transfer, and cylinder selection at a supplied structural witness. -/

public section

open Set Filter
open scoped BigOperators Topology

namespace PParabolic.Coefficient.Internal

/-- The singular fitting cutoffs form a summable series over the positive indices. -/
theorem singular_summable_cutoff (p : Exponent) (hs : p.val < 2) (w : IntrinsicConstants) :
    Summable (fun j : {j : ℕ // 0 < j} => intrinsicFittingCutoff p w j.val) :=
  (summable_intrinsicFittingCutoff p hs w).subtype (fun j => 0 < j)

/-- At fixed structural constants, the selected trials retain a fixed fraction of the
increment sum and each next closed cylinder fits inside the preceding receiver. -/
theorem structural_receiver_containment {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) :
    ∃ m : ℕ, 3 ≤ m ∧ 5 * (2 : ℝ)⁻¹ ^ m < w.η ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a)
        (I : Finset {j : ℕ // 0 < j}) (q : {j : ℕ // 0 < j} → ℝ)
        (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a),
        (∀ j (hj : j ∈ I),
          w.Cstar * q j * (intrinsicRadius p j.val (q j) (hq j hj).1) ^ n <
            parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall
              (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j (q j)
                (hq j hj).1 (hq j hj).2))) →
        ∃ (N : ℕ) (indices : Fin N → {j : ℕ // 0 < j}) (hmem : ∀ k, indices k ∈ I),
          StrictMono indices ∧
          (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ k : Fin N, q (indices k) ∧
          ∀ u v : Fin N, v.val = u.val + 1 →
            let j := indices u
            let k := indices v
            let r := intrinsicRadius p j.val (q j) (hq _ (hmem u)).1
            let s := intrinsicTime j.val
            let d := intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha k (q k)
              (hq _ (hmem v)).1 (hq _ (hmem v)).2
            m ≤ k.val - j.val ∧
            (2 < p.val → closure (Capacity.cylinder d) ⊆ euclideanBall (w.L * r) ×ˢ Ioo (-s) (s / 2)) ∧
            (p.val < 2 → closure (Capacity.cylinder d) ⊆ euclideanBall r ×ˢ Ioo (-w.η * s) (w.η * s)) := by
  have hpne : p.val ≠ 2 := hp.elim (fun h => h.2.ne) (fun h => h.ne')
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos w.η_pos (by norm_num : (0 : ℝ) < 5))
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  obtain ⟨m, _, hm, hselect⟩ :=
    select_nested_intrinsic_trials_at_witness (n := n) p hpne w (max 3 M)
  have hpow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right 3 M).trans hm)
  refine ⟨m, (le_max_left 3 M).trans hm, ?_, ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp (hpow.trans_lt hM)
  intro A inst Θ hΘ a ha I q hq _hcapacity
  let valEmbedding : {j : ℕ // 0 < j} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let qNat (j : ℕ) : ℝ := if hj : 0 < j then q ⟨j, hj⟩ else 0
  have qNat_eq (j : ℕ) (hj : 0 < j) : qNat j = q ⟨j, hj⟩ := dif_pos hj
  have hqNat (j : ℕ) (hj : j ∈ I.map valEmbedding) : 0 < qNat j ∧ qNat j ≤ a := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    change 0 < qNat k.val ∧ qNat k.val ≤ a
    rw [qNat_eq _ k.property]
    exact hq k hk
  obtain ⟨N, selected, hselected, hmono, hgain, hfit⟩ :=
    hselect Θ hΘ a ha (I.map valEmbedding) qNat hqNat
  have hpos (k : Fin N) : 0 < selected k := by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hselected k)
    rw [← hj]
    exact j.property
  let indices (k : Fin N) : {j : ℕ // 0 < j} := ⟨selected k, hpos k⟩
  have hmem (k : Fin N) : indices k ∈ I := by
    obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp (hselected k)
    exact (Subtype.ext heq : j = indices k) ▸ hj
  have hqselected (k : Fin N) : qNat (selected k) = q (indices k) := qNat_eq _ (hpos k)
  refine ⟨N, indices, hmem, hmono, ?_, ?_⟩
  · rw [Finset.sum_map] at hgain
    simpa only [show ∀ j : {j : ℕ // 0 < j}, qNat (valEmbedding j) = q j from
        fun j => qNat_eq _ j.property, hqselected] using hgain
  · intro u v huv
    simpa only [intrinsicTrialDatum, intrinsicBallDatum, intrinsicCapacityData, Capacity.cylinder,
      intrinsicRadius, hqselected, indices] using hfit u v huv

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

private theorem prescribed_test_eq_tail {n : ℕ} (p : Exponent)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (j : {j : ℕ // 0 < j}) :
    finiteComplementTail Θ (potentialScale p j.val) j.val j.val =
      potentialTestSet p Θ j.val := by
  rw [(potentialTestSets p Θ hΘ j).1]
  ext z
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    have heq : k.val = j.val := le_antisymm k.property.2.2 k.property.2.1
    simpa only [finiteComplementPiece, pastStrip, heq] using hk
  · intro hz
    exact Set.mem_iUnion.mpr ⟨⟨j.val, j.property, le_rfl, le_rfl⟩, hz⟩

private theorem sum_attached_self (j : {j : ℕ // 0 < j})
    (f : {k : ℕ // 0 < k} → ℝ) :
    (∑ k ∈ (Finset.Icc j.val j.val).attach,
      f ⟨k.val, j.property.trans_le (Finset.mem_Icc.mp k.property).1⟩) = f j := by
  let k₀ : (Finset.Icc j.val j.val : Finset ℕ) :=
    ⟨j.val, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  refine (Finset.sum_eq_single k₀ ?_ (fun h => (h (Finset.mem_attach _ _)).elim)).trans rfl
  intro k _ hne
  exact (hne (Subtype.ext (le_antisymm (Finset.mem_Icc.mp k.property).2
    (Finset.mem_Icc.mp k.property).1))).elim

private theorem prescribed_whole_upper {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) :
    ∃ (C B : ℝ), 0 < C ∧ (2 < p.val → 1 < B) ∧ (p.val < 2 → B = 1) ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (_hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
        (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j})
        (b : ℝ) (hb : b < 0) (hK : IsCompact (potentialTestSet p Θ.carrier j.val))
        (hKb : potentialTestSet p Θ.carrier j.val ⊆ {z | b < z.2}),
        ∃ hBa : 0 < B * a,
          wholeSpaceCompactBalayage p A b _ hK hKb a ha ⟨0, hb⟩ ≤
            (↑(C * intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos (B * a) hBa j) : EReal) := by
  have hbranch : p.val < 2 ∨ 2 < p.val := hp.imp And.right id
  obtain ⟨hsing, hdeg⟩ := cumulativeUpper hn p hp ν Λ w
  rcases hbranch with hp₂ | hp₂
  · obtain ⟨C, hC, hupper⟩ := hsing hp₂
    refine ⟨C, 1, hC, fun h => (h.not_gt hp₂).elim, fun _ => rfl, ?_⟩
    intro A inst Θ hzero a ha j b hb hK hKb
    have hwhole := (hupper ν₁ A Θ hzero a ha (potentialScale p j.val)
      (Boundary.Necessity.potentialScale_pos p j.val) j.val j.val j.property le_rfl).1
    rw [prescribed_test_eq_tail p Θ.carrier Θ.isOpen j, sum_attached_self j] at hwhole
    simp only [one_mul]
    exact ⟨ha, (hwhole b hb hK hKb).trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _))⟩
  · obtain ⟨C, B, hB, hC, hupper⟩ := hdeg hp₂ ν₁
    refine ⟨C, B, hC, fun _ => hB, fun h => (h.not_gt hp₂).elim, ?_⟩
    intro A inst Θ hzero a ha j b hb hK hKb
    have hBpos := zero_lt_one.trans hB
    have hBa := mul_pos hBpos ha
    refine ⟨hBa, ?_⟩
    have hwhole := hupper A Θ hzero (B * a) hBa (potentialScale p j.val)
      (Boundary.Necessity.potentialScale_pos p j.val) j.val j.val j.property le_rfl
    dsimp only at hwhole
    rw [prescribed_test_eq_tail p Θ.carrier Θ.isOpen j, sum_attached_self j] at hwhole
    have hbound := (hwhole b hb hK hKb).trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _))
    simpa only [mul_div_cancel_left₀ a hBpos.ne'] using hbound

set_option linter.unusedVariables false in
/-- Compare the prescribed potential with the whole-space value and the single intrinsic term. -/
theorem _root_.PParabolic.Coefficient.Internal.prescribed_upper
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) :
    ∃ (C B : ℝ), 0 < C ∧ (2 < p.val → 1 < B) ∧ (p.val < 2 → B = 1) ∧
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        ∀ (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}), ∃ hb : 0 < B * a,
          let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)
          let whole := wholeSpaceCompactBalayage p A d.bottom d.compactSet d.isCompact
            (fun z hz => (d.subset hz).2.1) a ha ⟨0, by
              change -5 * intrinsicTime j.val < (0 : ℝ)
              exact mul_neg_of_neg_of_pos (by norm_num) (by unfold intrinsicTime; positivity)⟩
          (↑(a * potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j) : EReal) ≤ whole ∧
            whole ≤ (↑(C * intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos (B * a) hb j) : EReal) := by
  obtain ⟨C, B, hC, hB, hBs, hupper⟩ := prescribed_whole_upper hn p hp ν Λ ν₁ w
  refine ⟨C, B, hC, hB, hBs, ?_⟩
  intro A inst Θ hzero a ha j
  let e := potentialTestData p Θ.carrier Θ.isOpen a ha j.val
  let d := CapacityDatum.ofBall e
  have hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder :=
    potential_origin_mem p Θ.carrier Θ.isOpen a ha j.val
  let z := d.toReferenceCylinder.rayInclusion ⟨0, hz⟩
  obtain ⟨hBa, hbound⟩ := hupper A Θ hzero a ha j d.bottom hz.2.1 d.isCompact
    (fun y hy => (d.subset hy).2.1)
  refine ⟨hBa, ?_, hbound⟩
  rw [Coefficient.potentialWienerTerm, mul_div_cancel₀ _ ha.ne']
  have hval := ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl z).1
  rw [show (↑(compactPotential hn p hp ν Λ ν₁ A d z) : EReal) =
    continuationReduction p A d z from hval]
  unfold wholeSpaceCompactBalayage wholeSpaceBalayage
  -- The prescribed centered ball is one of the exhaustion references.
  let R : {R : ℝ // 0 < R} := ⟨e.radius, e.radius_pos⟩
  have hR : tsupport (d.compactSet.indicator (fun _ => a)) ⊆ continuation d.domain d.bottom :=
    (compactObstacle d).support_subset
  exact le_iSup_of_le ⟨R, hR, z.property⟩ le_rfl

private theorem potential_term_nonneg {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    0 ≤ potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j := by
  let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)
  unfold potentialWienerTerm
  exact div_nonneg (((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl) _).2.1 ha.le

private theorem prescribed_upper_normalized {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) :
    ∃ (C B : ℝ), 0 < C ∧ (2 < p.val → 1 < B) ∧ (p.val < 2 → B = 1) ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (_hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
        (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}), ∃ hb : 0 < B * a,
          potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j ≤
            C / a * intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos (B * a) hb j := by
  obtain ⟨C, B, hC, hBd, hBs, hupper⟩ := prescribed_upper hn p hp ν Λ ν₁ w
  refine ⟨C, B, hC, hBd, hBs, ?_⟩
  intro A inst Θ hzero a ha j
  obtain ⟨hb, hleft, hright⟩ := hupper A Θ hzero a ha j
  refine ⟨hb, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
  exact EReal.coe_le_coe_iff.mp (hleft.trans hright)

set_option linter.unusedVariables false in
/-- At fixed height, the degenerate trials give a lower comparison on the common fitting tail. -/
theorem _root_.PParabolic.Coefficient.Internal.potential_degenerate_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (hdeg : 2 < p.val) (w : IntrinsicConstants) :
    ∃ (C B : ℝ), 0 < C ∧ 1 < B ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        ReceptionAt p A w → ∀ (a : ℝ) (ha : 0 < a), ∃ J : ℕ,
          ∀ (j : {j : ℕ // 0 < j}), J ≤ j.val → ∃ hb : 0 < B * a,
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j) / a ≤
              potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j ∧
            potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j ≤
              C / a * intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
                w.L w.Cstar w.four_lt_L w.Cstar_pos (B * a) hb j := by
  obtain ⟨C, B, hC, hBd, _, hupper⟩ := prescribed_upper_normalized hn p hp ν Λ ν₁ w
  refine ⟨C, B, hC, hBd hdeg, ?_⟩
  intro A inst Θ hzero hrec a ha
  obtain ⟨J, hfit⟩ := (degenerate_cylinder_fit p hdeg w Θ.carrier Θ.isOpen a ha).2
  refine ⟨J, ?_⟩
  intro j hj
  obtain ⟨hb, hupperj⟩ := hupper A Θ hzero a ha j
  refine ⟨hb, ?_, hupperj⟩
  rw [div_le_iff₀ ha, mul_comm _ a]
  unfold intrinsicWienerTerm
  refine csSup_le ?_ ?_
  · exact ⟨0, Or.inr rfl⟩
  rintro q (⟨hq, hqa, htrial⟩ | hq)
  · obtain ⟨_, hK, hB⟩ := hfit j hj q hq hqa
    obtain ⟨_, hprescribed, hreceive, _⟩ :=
      prescribed_lower hn p hp ν Λ ν₁ w A hrec Θ hzero a ha j q hq hqa htrial hK hB
    exact (hreceive hdeg).trans hprescribed
  · rw [Set.mem_singleton_iff.mp hq]
    exact mul_nonneg ha.le (potential_term_nonneg hn p hp ν Λ ν₁ A Θ a ha j)

set_option linter.unusedVariables false in
/-- In the singular range the fitting cutoff bounds the loss in the lower comparison. -/
theorem _root_.PParabolic.Coefficient.Internal.potential_singular_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (hs : p.val < 2) (w : IntrinsicConstants) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        ReceptionAt p A w → ∀ (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}),
          w.c₀ / a * max ((intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
            w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j) - intrinsicFittingCutoff p w j.val) 0 ≤
            potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j ∧
          potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j ≤
            C / a * (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j) ∧
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
            w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j ≤ intrinsicFittingCutoff p w j.val +
              a * (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j) / w.c₀ := by
  obtain ⟨C, B, hC, _, hBs, hupper⟩ := prescribed_upper_normalized hn p hp ν Λ ν₁ w
  have hB := hBs hs
  subst B
  refine ⟨C, hC, ?_⟩
  intro A inst Θ hzero hrec a ha j
  let ω := intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
    w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j
  let V := potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j
  let δ := intrinsicFittingCutoff p w j.val
  change w.c₀ / a * max (ω - δ) 0 ≤ V ∧ V ≤ C / a * ω ∧ ω ≤ δ + a * V / w.c₀
  obtain ⟨_, hupperj⟩ := hupper A Θ hzero a ha j
  obtain ⟨habove, hbelow⟩ := singular_lower_supremum hn p hp ν Λ ν₁ hs w A hrec Θ hzero a ha j
  change (δ < ω → w.c₀ * ω ≤ a * V) at habove
  change (ω ≤ δ → 0 ≤ a * V) at hbelow
  have hpart : max (ω - δ) 0 ≤ a * V / w.c₀ := by
    rcases lt_or_ge δ ω with h | h
    · have hδ : 0 ≤ δ := by
        change 0 ≤ intrinsicFittingCutoff p w j.val
        rw [intrinsicFittingCutoff_eq p hs w j.val]
        exact mul_nonneg (Real.rpow_nonneg (by linarith only [w.four_lt_L]) _)
          (Real.rpow_nonneg (by norm_num) _)
      rw [max_eq_left (sub_nonneg.mpr h.le)]
      exact (sub_le_self ω hδ).trans ((le_div_iff₀ w.c₀_pos).mpr (by
        rw [mul_comm]
        exact habove h))
    · rw [max_eq_right (sub_nonpos.mpr h)]
      exact div_nonneg (hbelow h) w.c₀_pos.le
  refine ⟨?_, ?_, (sub_le_iff_le_add').mp ((le_max_left _ _).trans hpart)⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ ha, mul_comm V a, mul_comm w.c₀]
    exact (le_div_iff₀ w.c₀_pos).mp hpart
  · simpa only [one_mul] using hupperj

private theorem diverges_iff_not_summable {f : {j : ℕ // 0 < j} → ℝ} (hf : ∀ j, 0 ≤ f j) :
    DivergesWienerSeries f ↔ ¬ Summable f := by
  let e : ℕ ≃ {j : ℕ // 0 < j} := Equiv.pnatEquivNat.symm
  have h := not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k : ℕ => hf (e k))
  exact h.symm.trans (not_congr e.summable_iff)

set_option linter.unusedVariables false in
/-- Summability transfers at the reduced height, giving the divergence implication. -/
theorem _root_.PParabolic.Coefficient.Internal.potential_to_intrinsic_series
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) :
    ∃ B : ℝ, (2 < p.val → 1 < B) ∧ (p.val < 2 → B = 1) ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        ((∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
          (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)) →
          (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos a ha))) ∧
        ∀ (a : ℝ) (ha : 0 < a), Summable (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha) → ∃ hB : 0 < a/B,
          Summable (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen (a/B) hB) := by
  obtain ⟨C, B, _, hBd, hBs, hupper⟩ := prescribed_upper_normalized hn p hp ν Λ ν₁ w
  have hBpos : 0 < B := hp.elim (fun h => hBs h.2 ▸ zero_lt_one) (fun h => zero_lt_one.trans (hBd h))
  refine ⟨B, hBd, hBs, ?_⟩
  intro A inst Θ hzero
  have htransfer (a : ℝ) (ha : 0 < a) (hsum :
      Summable (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
        w.L w.Cstar w.four_lt_L w.Cstar_pos a ha)) : ∃ hB : 0 < a/B,
      Summable (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen (a/B) hB) := by
    have hB := div_pos ha hBpos
    refine ⟨hB, (hsum.mul_left (C / (a/B))).of_nonneg_of_le
      (potential_term_nonneg hn p hp ν Λ ν₁ A Θ (a/B) hB) ?_⟩
    intro j
    obtain ⟨_, hbound⟩ := hupper A Θ hzero (a/B) hB j
    simpa only [mul_div_cancel₀ a hBpos.ne'] using hbound
  refine ⟨?_, htransfer⟩
  intro hdiv a ha
  apply (diverges_iff_not_summable ?_).2
  · intro hsum
    obtain ⟨hB, hpot⟩ := htransfer a ha hsum
    exact (diverges_iff_not_summable (potential_term_nonneg hn p hp ν Λ ν₁ A Θ (a/B) hB)).1
      (hdiv (a/B) hB) hpot
  · intro j
    unfold intrinsicWienerTerm
    refine le_csSup ?_ ?_
    · refine ⟨a, ?_⟩
      rintro q (⟨_, hqa, _⟩ | hq)
      · exact hqa
      · rw [Set.mem_singleton_iff.mp hq]
        exact ha.le
    · exact Or.inr rfl

/-- The lower comparisons transfer intrinsic divergence at each positive height. -/
theorem _root_.PParabolic.Coefficient.Internal.intrinsic_to_potential_series
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hrec : ReceptionAt p A w)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
      (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
        w.L w.Cstar w.four_lt_L w.Cstar_pos a ha)) →
    (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
      (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)) := by
  intro hdiv a ha
  let intrinsicTerm := intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
    w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
  let potentialTerm := potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha
  have hintrinsic : DivergesWienerSeries intrinsicTerm := hdiv a ha
  have transfer {f : {j : ℕ // 0 < j} → ℝ} (hf : DivergesWienerSeries f)
      (hle : ∀ j, f j ≤ potentialTerm j) : DivergesWienerSeries potentialTerm :=
    Filter.tendsto_atTop_mono (fun _ => Finset.sum_le_sum (fun k _ => hle ⟨k + 1, Nat.succ_pos k⟩)) hf
  rcases hp.imp And.right id with hs | hd
  · obtain ⟨_, _, hcompare⟩ := potential_singular_comparison hn p hp ν Λ ν₁ hs w
    let cutoff (j : {j : ℕ // 0 < j}) := intrinsicFittingCutoff p w j.val
    have hsum : Summable cutoff := singular_summable_cutoff p hs w
    let paperIndex (k : ℕ) : {j : ℕ // 0 < j} := ⟨k + 1, Nat.succ_pos k⟩
    have hindex : Function.Injective paperIndex := fun _ _ h => Nat.succ.inj (congrArg Subtype.val h)
    have hcut := (hsum.comp_injective hindex).hasSum.tendsto_sum_nat
    have hdiff : DivergesWienerSeries (fun j => intrinsicTerm j - cutoff j) := by
      unfold DivergesWienerSeries
      simp only [Finset.sum_sub_distrib]
      simpa only [sub_eq_add_neg, Function.comp_def, paperIndex] using
        Filter.Tendsto.atTop_add hintrinsic hcut.neg
    have hscale : 0 < w.c₀ / a := div_pos w.c₀_pos ha
    apply transfer (f := fun j => w.c₀ / a * (intrinsicTerm j - cutoff j))
    · simpa only [DivergesWienerSeries, Finset.mul_sum] using
        (Filter.tendsto_const_mul_atTop_of_pos hscale).mpr hdiff
    · intro j
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hscale.le).trans
        (hcompare A Θ hzero hrec a ha j).1
  · obtain ⟨_, _, _, _, hcompare⟩ := potential_degenerate_comparison hn p hp ν Λ ν₁ hd w
    obtain ⟨J, htail⟩ := hcompare A Θ hzero hrec a ha
    let scaled (j : {j : ℕ // 0 < j}) := intrinsicTerm j / a
    let trimmed (j : {j : ℕ // 0 < j}) := if J ≤ j.val then scaled j else 0
    have hscaled : DivergesWienerSeries scaled := by
      simpa only [DivergesWienerSeries, scaled, Finset.sum_div] using
        Filter.Tendsto.atTop_div_const ha hintrinsic
    have hagree : ∀ᶠ j : ℕ in Filter.atTop, ∀ hj : 0 < j, scaled ⟨j, hj⟩ = trimmed ⟨j, hj⟩ :=
      Filter.eventually_atTop.mpr ⟨J, fun _ hj _ => (if_pos hj).symm⟩
    refine transfer ((Internal.diverges_wiener_series_congr_tail scaled trimmed hagree).mp hscaled) ?_
    intro j
    by_cases hj : J ≤ j.val
    · obtain ⟨_, hle, _⟩ := htail j hj
      simpa only [trimmed, if_pos hj] using hle
    · simpa only [trimmed, if_neg hj] using potential_term_nonneg hn p hp ν Λ ν₁ A Θ a ha j

/-- Divergence at every positive height is equivalent for the intrinsic and prescribed series. -/
theorem _root_.PParabolic.Coefficient.Internal.potential_transfer
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hrec : ReceptionAt p A w)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
      (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
        w.L w.Cstar w.four_lt_L w.Cstar_pos a ha)) ↔
    (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
      (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)) := by
  obtain ⟨_, _, _, htransfer⟩ := potential_to_intrinsic_series hn p hp ν Λ ν₁ w
  exact ⟨intrinsic_to_potential_series hn p hp ν Λ ν₁ w A hrec Θ hzero,
    (htransfer A Θ hzero).1⟩

set_option linter.unusedVariables false in
/-- A summable intrinsic series yields a bounded past majorant with a strict interior gap. -/
theorem _root_.PParabolic.Coefficient.Internal.structural_irregularity_majorant
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) :
    ∃ (B : ℝ), (2 < p.val → 1 < B) ∧ (p.val < 2 → B = 1) ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
        (a : ℝ) (ha : 0 < a),
        Summable (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha) →
        ∃ (U : Space n × ℝ → EReal) (M R : ℝ), 0 < R ∧
          PParabolic.Coefficient.IsSuperparabolic p A
            (Θ.carrier ∩ Prod.snd ⁻¹' Iio (0 : ℝ)) U ∧
          (∀ z ∈ (Θ.carrier ∩ Prod.snd ⁻¹' Iio (0 : ℝ)), U z ∈ Icc 0 (M : EReal)) ∧
          (∀ z ∈ frontier (Θ.carrier ∩ Prod.snd ⁻¹' Iio (0 : ℝ)) ∩
            (Prod.snd ⁻¹' Iio (0 : ℝ)) ∩ Metric.ball 0 R,
            ((a / B : ℝ) : EReal) ≤ Filter.liminf U
              (𝓝[(Θ.carrier ∩ Prod.snd ⁻¹' Iio (0 : ℝ))] z)) ∧
          ∃ z : ℕ → Space n × ℝ, (∀ k, z k ∈ (Θ.carrier ∩ Prod.snd ⁻¹' Iio (0 : ℝ))) ∧
            Tendsto z atTop (𝓝 0) ∧ Filter.limsup (U ∘ z) atTop < ((a / B : ℝ) : EReal) := by
  classical
  obtain ⟨A₀, hA₀, hsmall⟩ :=
    Internal.finite_potentials_small hn p hp ν Λ ν₁ w.L w.Cstar w.four_lt_L w.Cstar_pos
  -- The larger loss also works for the compact upper estimate by obstacle monotonicity.
  let Ared := if hd : 2 < p.val then
    max A₀ ((cumulativeUpper hn p hp ν Λ w).2 hd ν₁).choose_spec.choose else A₀
  have hAred : A₀ ≤ Ared := by
    unfold Ared
    split
    · exact le_max_left _ _
    · exact le_rfl
  let B := if 2 < p.val then Ared else 1
  refine ⟨B, fun hd => ?_, fun hs => ?_, ?_⟩
  · simpa only [B, if_pos hd] using hA₀.trans_le hAred
  · exact if_neg (not_lt_of_ge hs.le)
  intro A hA Θ hzero a ha hsum
  have hindex : Function.Injective (fun k : ℕ => (⟨k + 1, Nat.succ_pos k⟩ : {j : ℕ // 0 < j})) :=
    fun _ _ heq => Nat.succ.inj (congrArg Subtype.val heq)
  obtain ⟨N, h, hN, hh, hhd, hhs, S, χ, V, hdFamily, hsFamily, hχ, hfinite⟩ :=
    hsmall Ared hAred A Θ hzero a ha 1 zero_lt_one (hsum.comp_injective hindex)
  let P := Internal.pastPart Θ
  have hP : IsOpen P := Θ.isOpen.inter (isOpen_Iio.preimage continuous_snd)
  have horigin : (0 : Space n × ℝ) ∈ closure Θ.carrier := frontier_subset_closure hzero
  obtain ⟨hheight, hS, h0, hPS, hV⟩ :
      h = a / B ∧ IsOpen S ∧ (0 : Space n × ℝ) ∈ S ∧ P ⊆ S ∧
        ((∀ m ≥ N, ∀ z ∈ S, (V m z : EReal) = Analysis.Comparison.lowerRegularization S
          (Internal.pointwiseReduction p A S (Internal.finiteObstacle (Finset.Icc N m) χ)) z) ∨
        (S = univ ∧ ∃ tstart : ℝ, tstart < 0 ∧
          ∀ m ≥ N, Internal.IsWholeSpaceObstaclePotential p A tstart
            (Internal.finiteObstacle (Finset.Icc N m) χ) (V m))) := by
    rcases (isWienerExponent_iff n p).mp hp with ⟨_, hs⟩ | hd
    · obtain ⟨Q, rfl, hQ, hpot⟩ := hsFamily hs
      have hQS := hQ.trans (cylinder_subset_continuation Q)
      refine ⟨?_, isOpen_continuation _ _, hQS ⟨horigin, by simp⟩, ?_, Or.inl ?_⟩
      · simpa only [B, if_neg (not_lt_of_ge hs.le), div_one] using hhs hs
      · intro z hz
        exact hQS ⟨subset_closure hz.1, (show z.2 < 0 from hz.2).le⟩
      · intro m hm z hz
        obtain ⟨ψ, hψ, hvalue⟩ := hpot m hm
        have hval := hvalue ⟨z, hz⟩
        rwa [balayage, hψ] at hval
    · have hfamily := hdFamily hd
      refine ⟨?_, hfamily.1.symm ▸ isOpen_univ, hfamily.1.symm ▸ mem_univ _,
        hfamily.1.symm ▸ subset_univ _, Or.inr hfamily⟩
      simpa only [B, if_pos hd] using hhd hd
  have horder := Internal.finite_family_order hn p hp ν Λ ν₁ A N hN h hh S hS V χ
    (fun j hj => ⟨(hχ j hj).1, (hχ j hj).2.1, (hχ j hj).2.2.2⟩) hV
  have hU := Internal.increasing_tail_majorant hn p hp ν Λ ν₁ A N hN h hh S hS V
    (fun m hm => ⟨(horder m hm).1, fun z hz => ⟨(horder m hm).2 z hz |>.1,
      (horder m hm).2 z hz |>.2.1⟩⟩)
  have hcontact := Internal.tail_past_contact Θ hzero 1 zero_lt_one N hN h hh S hS V χ hχ
    (fun m hm z hz => ⟨(horder m hm).2 z hz |>.1, (horder m hm).2 z hz |>.2.2⟩)
  obtain ⟨_, hzeroSmall, hrecover⟩ :=
    Internal.tail_canonical_past_recovery hn p hp ν Λ ν₁ A N hN h hh S hS V h0 hU hfinite
  obtain ⟨z, hzlim, _, hzsup⟩ := Internal.past_interior_sequence Θ hzero 1 zero_lt_one N hN
    h hh S hS h0 (Internal.tailSup N V)
    (hrecover ▸ EReal.coe_le_coe_iff.mpr hzeroSmall)
    (fun y hy => (interior_subset (hcontact y hy.1)).2)
  let O : Set (Space n × ℝ) := euclideanBall (1 / 2) ×ˢ Ioi (-2 * intrinsicTime N)
  have hO : IsOpen O := (Analysis.isOpen_euclideanBall _).prod isOpen_Ioi
  have h0O : (0 : Space n × ℝ) ∈ O := by
    have htime : 0 < intrinsicTime N := by unfold intrinsicTime; positivity
    refine ⟨?_, mul_neg_of_neg_of_pos (by norm_num) htime⟩
    change spatialLength (0 : Space n) < 1 / 2
    simp [Analysis.spatialLength_eq_norm]
  obtain ⟨R, hR, hRO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0O)
  refine ⟨fun y => (Internal.tailSup N V y : EReal), h, R, hR, hU.1.restrict hP hPS, ?_, ?_,
    fun k => (z k).val, fun k => (z k).property, hzlim, ?_⟩
  · intro y hy
    exact ⟨EReal.coe_nonneg.mpr (hU.2 y (hPS hy)).1,
      EReal.coe_le_coe_iff.mpr (hU.2 y (hPS hy)).2⟩
  · intro y hy
    have hyΘ : y ∈ Θ.carrierᶜ := fun hyΘ =>
      (hP.frontier_eq ▸ hy.1.1).2 ⟨hyΘ, hy.1.2⟩
    have hyO := hRO hy.2
    have hycontact := hcontact y ⟨hyΘ, hyO.1, hyO.2, hy.1.2⟩
    rw [← hheight]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hycontact)] with x hx
    rw [(show Internal.tailSup N V x = h from hx.2)]
  · rw [← hheight]
    exact hzsup.trans_lt (EReal.coe_lt_coe_iff.mpr (half_lt_self hh))

end PParabolic.Coefficient.Internal
