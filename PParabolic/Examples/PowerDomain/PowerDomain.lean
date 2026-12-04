/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection
open Set MeasureTheory
open Filter Topology
open scoped BigOperators

/-- The power-law domain, definitionally identical to the set-builder in
`power_domain_regularity_degenerate` and `power_domain_critical_heights`. -/
@[expose] def _root_.PParabolic.Examples.powerDomain {n : ℕ} (C β : ℝ) : Set (PParabolic.Space n × ℝ) :=
  {z | PParabolic.spatialLength z.1 < C * (-z.2) ^ β ∧ -1 < z.2 ∧ z.2 < 0}

/-- The power-law domain is open, bounded, and has the origin on its boundary.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary {n : ℕ} (_hn : 2 ≤ n)
    (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    IsOpen (PParabolic.Examples.powerDomain (n := n) C β) ∧
      Bornology.IsBounded (PParabolic.Examples.powerDomain (n := n) C β) ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.powerDomain (n := n) C β) := by
  have hlength : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hradial : Continuous (fun z : PParabolic.Space n × ℝ =>
      C * (max (-z.2) 0) ^ β) := by
    have hm : Continuous (fun z : PParabolic.Space n × ℝ => max (-z.2) 0) := by
      exact (continuous_snd.neg).max continuous_const
    exact continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp hm)
  have hopen : IsOpen (PParabolic.Examples.powerDomain (n := n) C β) := by
    have heq : PParabolic.Examples.powerDomain (n := n) C β =
        {z | PParabolic.spatialLength z.1 < C * (max (-z.2) 0) ^ β ∧
          -1 < z.2 ∧ z.2 < 0} := by
      ext z
      simp only [PParabolic.Examples.powerDomain, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hlo, hhi⟩
        have hneg : 0 < -z.2 := by linarith
        rw [max_eq_left hneg.le]
        exact ⟨hx, hlo, hhi⟩
      · rintro ⟨hx, hlo, hhi⟩
        have hneg : 0 < -z.2 := by linarith
        rw [max_eq_left hneg.le] at hx
        exact ⟨hx, hlo, hhi⟩
    rw [heq]
    have hlt : IsOpen {z : PParabolic.Space n × ℝ | PParabolic.spatialLength z.1 <
        C * (max (-z.2) 0) ^ β} := isOpen_lt hlength hradial
    have hleft : IsOpen {z : PParabolic.Space n × ℝ | -1 < z.2} :=
      isOpen_lt continuous_const continuous_snd
    have hright : IsOpen {z : PParabolic.Space n × ℝ | z.2 < 0} :=
      isOpen_lt continuous_snd continuous_const
    have hset : {z : PParabolic.Space n × ℝ |
        PParabolic.spatialLength z.1 < C * (max (-z.2) 0) ^ β ∧ -1 < z.2 ∧ z.2 < 0} =
        ({z | PParabolic.spatialLength z.1 < C * (max (-z.2) 0) ^ β} ∩
          {z | -1 < z.2}) ∩ {z | z.2 < 0} := by
      ext z
      simp [and_assoc]
    rw [hset]
    exact (hlt.inter hleft).inter hright
  have hbounded : Bornology.IsBounded (PParabolic.Examples.powerDomain (n := n) C β) := by
    apply ((PParabolic.Analysis.isBounded_euclideanBall (n := n) C).prod
      (Metric.isBounded_Ioo (-1 : ℝ) 0)).subset
    intro z hz
    rcases hz with ⟨hx, hlo, hhi⟩
    have htpos : 0 < -z.2 := by linarith
    have htle : -z.2 ≤ 1 := by linarith
    have hpw : (-z.2) ^ β ≤ 1 := Real.rpow_le_one htpos.le htle hβ.le
    constructor
    · change PParabolic.spatialLength z.1 < C
      exact hx.trans_le (mul_le_of_le_one_right hC.le hpw)
    · exact ⟨hlo, hhi⟩
  have hclosure : (0 : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Examples.powerDomain (n := n) C β) := by
    let γ : ℕ → PParabolic.Space n × ℝ := fun k => (0, -((k : ℝ) + 2)⁻¹)
    have hmem : ∀ k, γ k ∈ PParabolic.Examples.powerDomain (n := n) C β := by
      intro k
      have hden : (1 : ℝ) < (k : ℝ) + 2 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have htime : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
      have htime_lt : ((k : ℝ) + 2)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).2 hden
      rw [PParabolic.Examples.powerDomain]
      simp only [γ, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [PParabolic.Analysis.spatialLength_eq_norm]
        have hzero : ‖PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n)‖ = 0 := by simp
        rw [hzero]
        simpa only [neg_neg] using mul_pos hC (Real.rpow_pos_of_pos htime β)
      · linarith
      · linarith
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    have hγ : Tendsto γ atTop (𝓝 ((0 : PParabolic.Space n), (0 : ℝ))) := by
      simpa [γ] using (tendsto_const_nhds.prodMk_nhds hinv.neg)
    exact mem_closure_iff_seq_limit.mpr ⟨γ, hmem, hγ⟩
  have hnot : (0 : PParabolic.Space n × ℝ) ∉ PParabolic.Examples.powerDomain (n := n) C β := by
    simp [PParabolic.Examples.powerDomain]
  have hfrontier : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.powerDomain (n := n) C β) := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hclosure, subset_closure hnot⟩
  exact ⟨hopen, hbounded, hfrontier⟩

/-- The intrinsic time scale tends to zero.
-/
private theorem power_domain_intrinsic_time_tendsto_zero :
    Tendsto PParabolic.intrinsicTime atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)

private theorem power_domain_intrinsic_radius_factorization (p : PParabolic.Exponent)
    (j : ℕ) (q : ℝ) (hq : 0 < q) :
    PParabolic.intrinsicRadius p j q hq =
      q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
  have htime : 0 ≤ PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1.le
  have hexp : (p.val - 2) * (1 / p.val) = (p.val - 2) / p.val := by
    field_simp [p.pos.ne']
  dsimp [PParabolic.intrinsicRadius]
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) htime]
  calc
    (q ^ (p.val - 2)) ^ (1 / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) =
        q ^ ((p.val - 2) * (1 / p.val)) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
          rw [Real.rpow_mul hq.le]
    _ = q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
          rw [hexp]

/-- Radius monotonicity and decay in the intrinsic radius formula. -/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_radius_monotonicity {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n))) :
    (∀ q : ℝ, ∀ hq : 0 < q,
      Tendsto (fun j : ℕ => PParabolic.intrinsicRadius p j q hq) atTop (𝓝 0)) ∧
    (∀ (j : ℕ) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂),
      q₁ ≤ q₂ →
        (p.val < 2 → PParabolic.intrinsicRadius p j q₂ hq₂ ≤ PParabolic.intrinsicRadius p j q₁ hq₁) ∧
        (2 < p.val → PParabolic.intrinsicRadius p j q₁ hq₁ ≤ PParabolic.intrinsicRadius p j q₂ hq₂)) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    have hbase : Tendsto (fun j : ℕ => q ^ (p.val - 2) * PParabolic.intrinsicTime j) atTop (𝓝 0) := by
      simpa using (Wiener.Examples.power_domain_intrinsic_time_tendsto_zero.const_mul (q ^ (p.val - 2)))
    have hpow : ContinuousAt (fun x : ℝ => x ^ (1 / p.val)) 0 :=
      Real.continuousAt_rpow_const 0 _ (.inr (one_div_pos.mpr p.pos).le)
    have hrad : Tendsto (fun j : ℕ =>
        (q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)) atTop (𝓝 (0 ^ (1 / p.val))) :=
      hpow.tendsto.comp hbase
    have hzero : (0 : ℝ) ^ (1 / p.val) = 0 :=
      Real.zero_rpow (ne_of_gt (one_div_pos.mpr p.pos))
    rw [hzero] at hrad
    simpa [PParabolic.intrinsicRadius] using hrad
  · intro j q₁ q₂ hq₁ hq₂ hq12
    constructor
    · intro hpneg
      have hpow : q₂ ^ (p.val - 2) ≤ q₁ ^ (p.val - 2) :=
        Real.rpow_le_rpow_of_nonpos hq₁ hq12 (sub_nonpos.mpr (by linarith))
      have hbase : q₂ ^ (p.val - 2) * PParabolic.intrinsicTime j ≤
          q₁ ^ (p.val - 2) * PParabolic.intrinsicTime j :=
        mul_le_mul_of_nonneg_right hpow (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q₁ hq₁).1.le
      exact Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hq₂.le _) (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q₂ hq₂).1.le)
        hbase (one_div_nonneg.mpr p.pos.le)
    · intro hppos
      have hpow : q₁ ^ (p.val - 2) ≤ q₂ ^ (p.val - 2) :=
        Real.rpow_le_rpow hq₁.le hq12 (sub_nonneg.mpr (by linarith))
      have hbase : q₁ ^ (p.val - 2) * PParabolic.intrinsicTime j ≤
          q₂ ^ (p.val - 2) * PParabolic.intrinsicTime j :=
        mul_le_mul_of_nonneg_right hpow (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q₁ hq₁).1.le
      exact Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hq₁.le _) (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q₁ hq₁).1.le)
        hbase (one_div_nonneg.mpr p.pos.le)

/-- Uniform upper bound for the tube ratio when `q ≤ a`. -/
private theorem power_domain_tube_irregular_ratio {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (_hpn : p.val < n) (C β a : ℝ)
    (hC : 0 < C) (_hβ : 0 < β) (_ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j)
    (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
    PParabolic.intrinsicRadius p j q hq / (C * (2 * PParabolic.intrinsicTime j) ^ β) ≤
      a ^ ((p.val - 2) / p.val) / (C * 2 ^ β) *
        PParabolic.intrinsicTime j ^ (1 / p.val - β) := by
  let α : ℝ := (p.val - 2) / p.val
  have htime := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have htimeA : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity
  have hqpow : q ^ α ≤ a ^ α :=
    Real.rpow_le_rpow hq.le hqa (div_nonneg (sub_nonneg.mpr (by linarith)) p.pos.le)
  have hcoeff : q ^ α / (C * 2 ^ β) ≤ a ^ α / (C * 2 ^ β) :=
    div_le_div_of_nonneg_right hqpow
      (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) β))
  have htworpow : (2 * PParabolic.intrinsicTime j) ^ β =
      2 ^ β * PParabolic.intrinsicTime j ^ β :=
    Real.mul_rpow (by norm_num) htime.le
  calc
    PParabolic.intrinsicRadius p j q hq / (C * (2 * PParabolic.intrinsicTime j) ^ β) =
        (q ^ α / (C * 2 ^ β)) * PParabolic.intrinsicTime j ^ (1 / p.val - β) := by
      rw [power_domain_intrinsic_radius_factorization p j q hq, htworpow]
      dsimp [α]
      rw [Real.rpow_sub htimeA]
      field_simp
    _ ≤ (a ^ α / (C * 2 ^ β)) * PParabolic.intrinsicTime j ^ (1 / p.val - β) :=
      mul_le_mul_of_nonneg_right hcoeff
        (Real.rpow_nonneg htime.le _)

/-- If the intrinsic radius is below the domain radius on the test time
interval, the compact test set is empty, has zero capacity, and `q` is not
admissible at any height at least `q`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_test_set_empty {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n))) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C β)
    (j : ℕ) (hj : 3 ≤ j) (q : ℝ) (hq : 0 < q)
    (hr : PParabolic.intrinsicRadius p j q hq < C * (2 * PParabolic.intrinsicTime j) ^ β)
    (a : ℝ) (ha : 0 < a) (_hqa : q ≤ a) :
    (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
      PParabolic.Examples.powerDomain (n := n) C β) ∧
    PParabolic.intrinsicTestSet T j q hq = ∅ ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (hp.elim (fun h => Or.inl h) (fun h => Or.inr h.1)) T a ha j q hq = 0 ∧
    q ∉ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p
      (hp.elim (fun h => Or.inl h) (fun h => Or.inr h.1)) T a ha j := by
  have hpApi : ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      2 < p.val) := hp.elim (fun h => Or.inl h) (fun h => Or.inr h.1)
  have hradpos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have htimepos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have htimeSmall : PParabolic.intrinsicTime j ≤ (1 / 8 : ℝ) := by
    have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have htimeEq : PParabolic.intrinsicTime j = (1 / 2 : ℝ) ^ j := by
      simp [PParabolic.intrinsicTime]
    rw [htimeEq]
    calc
      (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ 3 := hpow
      _ = 1 / 8 := by norm_num
  have hspaceContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosureBound : closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.intrinsicRadius p j q hq} := by
    apply closure_minimal
    · intro x hx
      change PParabolic.spatialLength x < PParabolic.intrinsicRadius p j q hq at hx
      exact hx.le
    · exact isClosed_le hspaceContinuous continuous_const
  have hslab : closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
      Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
      PParabolic.Examples.powerDomain (n := n) C β := by
    intro z hz
    rcases hz with ⟨hzx, hzt⟩
    have hzlength : PParabolic.spatialLength z.1 ≤ PParabolic.intrinsicRadius p j q hq := hclosureBound hzx
    have htupper : z.2 ≤ -2 * PParabolic.intrinsicTime j := hzt.2
    have htlower : -4 * PParabolic.intrinsicTime j ≤ z.2 := hzt.1
    have htimeLow : 2 * PParabolic.intrinsicTime j ≤ -z.2 := by linarith
    have htpos : 0 < -z.2 := by nlinarith [htimepos]
    have htneg : z.2 < 0 := by linarith
    have htLowerOpen : -1 < z.2 := by nlinarith [htimeSmall, htlower]
    have hpow : (2 * PParabolic.intrinsicTime j) ^ β ≤ (-z.2) ^ β :=
      Real.rpow_le_rpow (by positivity) htimeLow hβ.le
    have hxdom : PParabolic.spatialLength z.1 < C * (-z.2) ^ β := by
      calc
        PParabolic.spatialLength z.1 ≤ PParabolic.intrinsicRadius p j q hq := hzlength
        _ < C * (2 * PParabolic.intrinsicTime j) ^ β := hr
        _ ≤ C * (-z.2) ^ β := mul_le_mul_of_nonneg_left hpow hC.le
    exact ⟨hxdom, htLowerOpen, htneg⟩
  have hK : PParabolic.intrinsicTestSet T j q hq = ∅ := by
    unfold PParabolic.intrinsicTestSet
    rw [hT]
    ext z
    constructor
    · rintro ⟨hznot, hzslab⟩
      exact hznot (hslab hzslab)
    · intro hz
      cases hz
  have hcap : PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpApi T a ha j q hq = 0 := by
    have hmass := (PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass hn p hpApi T a ha j q hq).2
    have hmeasure :
        PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hpApi
            (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)
          (Subtype.val ⁻¹' (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq).compactSet) = 0 := by
      have hset : (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq).compactSet = ∅ := by
        simp [PParabolic.Capacity.Sufficiency.intrinsicCapacityData, hK]
      rw [hset]
      simp
    rw [hmeasure, ENNReal.toReal_zero] at hmass
    exact hmass
  have hnot : q ∉ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hpApi T a ha j := by
    intro hmem
    simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨_, _, _, hstrict⟩
    rw [hcap] at hstrict
    have hthreshold : 0 < T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n :=
      mul_pos (mul_pos T.threshold_pos hq) (pow_pos hradpos n)
    exact (not_lt_of_ge hthreshold.le) hstrict
  exact ⟨hslab, hK, hcap, hnot⟩

/-- For any intrinsic data, the Wiener increment is between zero and its height.
-/
private theorem power_domain_omega_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val))
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hA (q : ℝ) (hq : q ∈ A) : q ≤ a := by
    dsimp [A, PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet] at hq
    rcases hq with ⟨_, _, hqa, _⟩
    exact hqa
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro q (hq | hq)
    · exact hA q hq
    · simpa only [Set.mem_singleton_iff.mp hq] using ha.le
  constructor
  · dsimp [PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a]
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · dsimp [PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a]
    apply csSup_le (s := A ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro q hq
    rcases hq with hq | hq
    · exact hA q hq
    · simpa only [Set.mem_singleton_iff.mp hq] using ha.le

/-- Empty intrinsic compact sets force zero increments eventually and convergence
of the nonnegative Wiener series.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_vanishing_to_convergence {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (_hpn : p.val < n) (Θ : Set (PParabolic.Space n × ℝ))
    (_hopen : IsOpen Θ) (_hbounded : Bornology.IsBounded Θ)
    (_hfrontier : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (T : PParabolic.IntrinsicData n p) (_hT : T.theta = Θ)
    (a : ℝ) (ha : 0 < a) (j₀ : ℕ)
    (hempty : ∀ j : ℕ, j₀ ≤ j → ∀ q : ℝ, ∀ hq : 0 < q, q ≤ a →
      PParabolic.intrinsicTestSet T j q hq = ∅) :
    (∀ j : ℕ, j₀ ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0) ∧
      ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  have hno (j : ℕ) (hj : j₀ ≤ j) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
      (hmem : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j) : False := by
    have hK := hempty j hj q hq hqa
    have hcap : PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq = 0 := by
      have hmass := (PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass hn p (Or.inr hp) T a ha j q hq).2
      have hmeasure :
          PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp)
              (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)
            (Subtype.val ⁻¹' (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq).compactSet) = 0 := by
        have hset : (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq).compactSet = ∅ := by
          simp [PParabolic.Capacity.Sufficiency.intrinsicCapacityData, hK]
        rw [hset]
        simp
      rw [hmeasure, ENNReal.toReal_zero] at hmass
      exact hmass
    have hmem' := hmem
    simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, Set.mem_ofPred_eq] at hmem'
    rcases hmem' with ⟨_, _, _, hstrict⟩
    rw [hcap] at hstrict
    have hradius := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hpositive : 0 < T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n :=
      mul_pos (mul_pos T.threshold_pos hq) (pow_pos hradius n)
    exact (not_lt_of_ge hpositive.le) hstrict
  have hzero (j : ℕ) (hj : j₀ ≤ j) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0 := by
    have hset : PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∪ {0} = {0} := by
      ext q
      constructor
      · rintro (hq | hq)
        · have hq' := hq
          simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, Set.mem_ofPred_eq] at hq'
          rcases hq' with ⟨_, hqpos, hqa, _⟩
          exact False.elim (hno j hj q hqpos hqa hq)
        · exact hq
      · intro hq
        exact Or.inr hq
    unfold PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a
    rw [hset]
    simp
  have hnonneg (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j :=
    (Wiener.Examples.power_domain_omega_bounds hn p (Or.inr hp) T a ha j).1
  have hupper (j : ℕ) : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤ a :=
    (Wiener.Examples.power_domain_omega_bounds hn p (Or.inr hp) T a ha j).2
  have hsupport : {j : ℕ | PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≠ 0}.Finite := by
    apply (Set.finite_Iio j₀).subset
    intro j hj
    by_contra hj0
    have hj' : j₀ ≤ j := Nat.le_of_not_gt hj0
    exact hj (hzero j hj')
  have hsummable : Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) :=
    summable_of_hasFiniteSupport hsupport
  have hbdd : BddAbove (Set.range (fun N : ℕ =>
      ∑ j ∈ Finset.Icc 1 N, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j)) := by
    refine ⟨∑' j : ℕ, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hsummable.sum_le_tsum (Finset.Icc 1 N) (by
      intro j hj
      exact hnonneg j)
  refine ⟨fun j hj => hzero j hj, ?_⟩
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
  exact not_not_intro hbdd

/-- For `β < 1/p`, the tested compact sets vanish eventually, uniformly over
all intrinsic data on the domain and all increments bounded by a fixed height.
-/
private theorem power_domain_vanishing_small_beta {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ)
    (hC : 0 < C) (hβ : 0 < β) (hβsmall : β < 1 / p.val) :
    ∀ (a : ℝ) (_ha : 0 < a),
      ∃ j₀ : ℕ, 3 ≤ j₀ ∧
        ∀ T : PParabolic.IntrinsicData n p, T.theta = PParabolic.Examples.powerDomain (n := n) C β →
          ∀ j : ℕ, j₀ ≤ j → ∀ q : ℝ, ∀ hq : 0 < q, q ≤ a →
            PParabolic.intrinsicTestSet T j q hq = ∅ := by
  intro a ha
  let δ : ℝ := 1 / p.val - β
  let A : ℝ := a ^ ((p.val - 2) / p.val) / (C * 2 ^ β)
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (Real.rpow_pos_of_pos ha _)
      (mul_pos hC (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β))
  have htimePow : Tendsto (fun j : ℕ => PParabolic.intrinsicTime j ^ δ) atTop (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 δ (.inr hδ.le)).tendsto.comp
      power_domain_intrinsic_time_tendsto_zero
    rw [Real.zero_rpow (ne_of_gt hδ)] at hpow
    exact hpow
  have hlim : Tendsto (fun j : ℕ => A * PParabolic.intrinsicTime j ^ δ) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htimePow
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let j₀ : ℕ := max 3 N
  refine ⟨j₀, le_max_left _ _, ?_⟩
  intro T hT j hj q hq hqa
  have hjN : N ≤ j := le_trans (le_max_right _ _) hj
  have hratioUpper := power_domain_tube_irregular_ratio hn p hp hpn C β a
    hC hβ ha j (by omega) q hq hqa
  have hratioLt : PParabolic.intrinsicRadius p j q hq /
      (C * (2 * PParabolic.intrinsicTime j) ^ β) < 1 := by
    have hright :
        a ^ ((p.val - 2) / p.val) / (C * 2 ^ β) *
          PParabolic.intrinsicTime j ^ (1 / p.val - β) < 1 := by
      simpa [A, δ] using hN j hjN
    exact hratioUpper.trans_lt hright
  have hden : 0 < C * (2 * PParabolic.intrinsicTime j) ^ β :=
    mul_pos hC (Real.rpow_pos_of_pos
      (mul_pos (by norm_num : (0 : ℝ) < 2) (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1) β)
  have hr : PParabolic.intrinsicRadius p j q hq < C * (2 * PParabolic.intrinsicTime j) ^ β :=
    (div_lt_one hden).mp hratioLt
  exact (PParabolic.Examples.Internal.Examples.power_domain_test_set_empty hn p (Or.inr ⟨hp, hpn⟩) C β hC hβ T hT
    j (by omega) q hq hr a ha hqa).2.1

/-- At the critical power, the strict small-height bound makes every late
intrinsic test compact set empty; the cutoff index is the fixed value `3`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_vanishing_critical {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C : ℝ) (hC : 0 < C) :
    ∀ (a : ℝ) (_ha : 0 < a), a < (2 * C ^ p.val) ^ (1 / (p.val - 2)) →
      ∃ j₀ : ℕ, j₀ = 3 ∧
        ∀ T : PParabolic.IntrinsicData n p,
          T.theta = PParabolic.Examples.powerDomain (n := n) C (1 / p.val) →
          ∀ j : ℕ, j₀ ≤ j → ∀ q : ℝ, ∀ hq : 0 < q, q ≤ a →
            PParabolic.intrinsicTestSet T j q hq = ∅ := by
  intro a ha hheight
  let α : ℝ := (p.val - 2) / p.val
  have hα : 0 < α := div_pos (sub_pos.mpr hp) p.pos
  have hbase : 0 < 2 * C ^ p.val := by positivity
  have hexp : (1 / (p.val - 2)) * α = 1 / p.val := by
    dsimp [α]
    field_simp [ne_of_gt (sub_pos.mpr hp), p.pos.ne']
  have hpow : a ^ α < (2 * C ^ p.val) ^ (1 / p.val) := by
    calc
      a ^ α < ((2 * C ^ p.val) ^ (1 / (p.val - 2))) ^ α :=
        Real.rpow_lt_rpow ha.le hheight hα
      _ = (2 * C ^ p.val) ^ (1 / p.val) := by
        rw [← Real.rpow_mul hbase.le, hexp]
  have hbaseFactor : (2 * C ^ p.val) ^ (1 / p.val) =
      2 ^ (1 / p.val) * C := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hC.le _)]
    rw [← Real.rpow_mul hC.le]
    have hpExp : p.val * (1 / p.val) = 1 := by field_simp [p.pos.ne']
    rw [hpExp, Real.rpow_one]
  have hden : 0 < C * 2 ^ (1 / p.val) :=
    mul_pos hC (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  have hcoeff : a ^ α / (C * 2 ^ (1 / p.val)) < 1 := by
    apply (div_lt_one hden).2
    simpa [mul_comm] using hpow.trans_eq hbaseFactor
  refine ⟨3, rfl, ?_⟩
  intro T hT j hj q hq hqa
  have hratio := Wiener.Examples.power_domain_tube_irregular_ratio hn p hp hpn C (1 / p.val) a
    hC (one_div_pos.mpr p.pos) ha j hj q hq hqa
  have hratio' : PParabolic.intrinsicRadius p j q hq /
      (C * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val)) ≤
      a ^ α / (C * 2 ^ (1 / p.val)) := by
    simpa [α] using hratio
  have hdenj : 0 < C * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) :=
    mul_pos hC (Real.rpow_pos_of_pos
      (mul_pos (by norm_num : (0 : ℝ) < 2) (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1) _)
  have hr : PParabolic.intrinsicRadius p j q hq < C * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) :=
    (div_lt_one hdenj).mp (hratio'.trans_lt hcoeff)
  exact (PParabolic.Examples.Internal.Examples.power_domain_test_set_empty hn p (Or.inr ⟨hp, hpn⟩) C (1 / p.val) hC
    (one_div_pos.mpr p.pos) T hT j hj q hq hr a ha hqa).2.1

/-- Part (ii) of Proposition `g-power-divergence`: below the critical power,
all sufficiently late test sets vanish and the Wiener series converges at every
height, for every intrinsic data set on the domain.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_part_ii {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ)
    (hC : 0 < C) (hβ : 0 < β) (hβsmall : β < 1 / p.val) :
    ∀ (a : ℝ) (ha : 0 < a),
      ∃ j₀ : ℕ, 3 ≤ j₀ ∧
        ∀ T : PParabolic.IntrinsicData n p, T.theta = PParabolic.Examples.powerDomain (n := n) C β →
          (∀ j : ℕ, j₀ ≤ j → ∀ q : ℝ, ∀ hq : 0 < q, q ≤ a →
            PParabolic.intrinsicTestSet T j q hq = ∅) ∧
          (∀ j : ℕ, j₀ ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0) ∧
          ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  intro a ha
  obtain ⟨j₀, hj₀, hempty⟩ :=
    Wiener.Examples.power_domain_vanishing_small_beta hn p hp hpn C β hC hβ hβsmall a ha
  refine ⟨j₀, hj₀, ?_⟩
  intro T hT
  let hdom := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C β hC hβ
  have hconv := PParabolic.Examples.Internal.Examples.power_domain_vanishing_to_convergence hn p hp hpn
    (PParabolic.Examples.powerDomain (n := n) C β) hdom.1 hdom.2.1 hdom.2.2 T hT a ha j₀
    (hempty T hT)
  exact ⟨hempty T hT, hconv.1, hconv.2⟩

end Wiener.Examples
