/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Boundary.Sufficiency.ReferenceCylinderLocality
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
open Set
open scoped BigOperators
namespace Wiener.Sufficiency

private theorem diverges_tail_indicator_of_diverges (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, 1 ≤ j → 0 ≤ c j)
    (hdiv : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries c) (k : ℕ) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
      (fun j => if k < j then c j else 0) := by
  have htail := (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff c hc k).mp hdiv
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at htail ⊢
  intro hbounded
  apply htail
  obtain ⟨B, hB⟩ := hbounded
  refine ⟨B, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hfilter : (Finset.Icc 1 N).filter (fun j : ℕ => k < j) =
      Finset.Icc (k + 1) N := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hsum : (∑ j ∈ Finset.Icc 1 N, if k < j then c j else 0) =
      ∑ j ∈ Finset.Icc (k + 1) N, c j := by
    rw [← Finset.sum_filter, hfilter]
  exact hB ⟨N, hsum⟩

private theorem diverges_mul_const_of_pos (c : ℝ) (hc : 0 < c) (q : ℕ → ℝ)
    (hdiv : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (fun j => c * q j) := by
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hdiv ⊢
  intro hbounded
  apply hdiv
  obtain ⟨B, hB⟩ := hbounded
  refine ⟨B / c, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hsum : (∑ j ∈ Finset.Icc 1 N, c * q j) =
      c * ∑ j ∈ Finset.Icc 1 N, q j := by rw [Finset.mul_sum]
  have hle : c * ∑ j ∈ Finset.Icc 1 N, q j ≤ B := by
    rw [← hsum]
    exact hB ⟨N, rfl⟩
  exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hle)

private theorem diverges_when_complement_summable (q : ℕ → ℝ)
    (hq : ∀ j : ℕ, 1 ≤ j → 0 ≤ q j)
    (hdiv : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q)
    {discard : ℕ → Prop} [DecidablePred discard]
    (hdiscard : Summable (fun k : ℕ =>
      if discard (k + 1) then q (k + 1) else 0)) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
      (fun j => if discard j then 0 else q j) := by
  classical
  let f : ℕ → ℝ := fun k => if discard (k + 1) then q (k + 1) else 0
  have hf0 (k : ℕ) : 0 ≤ f k := by
    dsimp only [f]
    split_ifs with h
    · exact hq (k + 1) (by omega)
    · exact le_rfl
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hdiv ⊢
  intro hbounded
  apply hdiv
  obtain ⟨B, hB⟩ := hbounded
  refine ⟨B + ∑' k, f k, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hdiscardFinite :
      (∑ j ∈ Finset.Icc 1 N, if discard j then q j else 0) ≤ ∑' k, f k := by
    let S : Finset ℕ := (Finset.Icc 1 N).image (fun j => j - 1)
    have heq : (∑ k ∈ S, f k) =
        ∑ j ∈ Finset.Icc 1 N, if discard j then q j else 0 := by
      dsimp only [S]
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        simp only [f, Nat.sub_add_cancel hj1]
      · intro i hi j hj hij
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        dsimp only at hij
        omega
    rw [← heq]
    exact hdiscard.sum_le_tsum S (fun k _ => hf0 k)
  have hsplit : (∑ j ∈ Finset.Icc 1 N, q j) =
      (∑ j ∈ Finset.Icc 1 N, if discard j then 0 else q j) +
        ∑ j ∈ Finset.Icc 1 N, if discard j then q j else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : discard j
    · simp only [hj, ite_true]
      ring
    · simp only [hj, ite_false]
      ring
  change (∑ j ∈ Finset.Icc 1 N, q j) ≤ B + ∑' k, f k
  rw [hsplit]
  exact add_le_add (hB ⟨N, rfl⟩) hdiscardFinite

private theorem singular_nonlocal_terms_summable (p R : ℝ) (q r : ℕ → ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hR : 0 < R)
    (hq0 : ∀ j : ℕ, 1 ≤ j → 0 ≤ q j)
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < q j → 0 < r j)
    (hscale : ∀ j : ℕ, 1 ≤ j → 0 < q j →
      q j ^ (2 - p) * r j ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    Summable (fun k : ℕ => if R ≤ r (k + 1) then q (k + 1) else 0) := by
  have hd : 0 < 2 - p := sub_pos.mpr hp2
  have hbound (j : ℕ) (hj : 1 ≤ j) (hjR : R ≤ r j) :
      q j ≤ R ^ (-p / (2 - p)) * (2 : ℝ) ^ (-(j : ℝ) / (2 - p)) := by
    by_cases hqj : 0 < q j
    · have hrj := hr j hj hqj
      have hpow := Real.rpow_le_rpow_of_nonpos hR hjR
        (by linarith only [hp] : -p ≤ 0)
      have hqi := PParabolic.Analysis.Internal.Selection.intrinsic_singular_identity p (q j) (r j) j hrj
        (hscale j hj hqj)
      have hle : q j ^ (2 - p) ≤
          (2 : ℝ) ^ (-(j : ℝ)) * R ^ (-p) := by
        rw [hqi]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hqj _) hle
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hqj,
        Real.log_rpow hR, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      apply (Real.log_le_log_iff hqj (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hR,
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      apply (mul_le_mul_iff_right₀ hd).mp
      have he : (2 - p) *
          ((-p / (2 - p)) * Real.log R +
            (-(j : ℝ) / (2 - p)) * Real.log 2) =
          -(j : ℝ) * Real.log 2 + -p * Real.log R := by
        field_simp
        ring
      rw [he]
      exact hlog
    · have hqj0 : q j = 0 := le_antisymm (le_of_not_gt hqj) (hq0 j hj)
      rw [hqj0]
      positivity
  let f : ℕ → ℝ := fun k => if R ≤ r (k + 1) then q (k + 1) else 0
  have hf0 (k : ℕ) : 0 ≤ f k := by
    dsimp only [f]
    split_ifs with h
    · exact hq0 (k + 1) (by omega)
    · exact le_rfl
  have hmajor (k : ℕ) : f k ≤
      R ^ (-p / (2 - p)) *
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / (2 - p)) := by
    dsimp only [f]
    split_ifs with h
    · exact hbound (k + 1) (by omega) h
    · positivity
  have hgeo : Summable
      (fun k : ℕ => (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / (2 - p))) := by
    simpa only [Nat.mul_one] using
      (PParabolic.Analysis.Internal.Selection.dyadic_source_series (2 - p) hd 1 (by omega)).1
  have hmajorSeries := hgeo.mul_left (R ^ (-p / (2 - p)))
  exact Summable.of_nonneg_of_le hf0 hmajor hmajorSeries

theorem _root_.PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_bound (p : PParabolic.Exponent) (j : ℕ) (q a : ℝ)
    (hq : 0 ≤ q) (hqa : q ≤ a) (hp2 : 2 < p.val) :
    (q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
      a ^ ((p.val - 2) / p.val) *
        (2 : ℝ) ^ (-((j : ℝ) / p.val)) := by
  have hp0 : 0 < p.val := p.pos
  have hd : 0 < (p.val - 2) / p.val := by positivity
  have htime : PParabolic.intrinsicTime j = (2 : ℝ) ^ (-(j : ℝ)) := by
    dsimp only [PParabolic.intrinsicTime]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simpa only [one_div] using (one_div_pow (2 : ℝ) j)
  have hqpow : q ^ ((p.val - 2) / p.val) ≤ a ^ ((p.val - 2) / p.val) :=
    Real.rpow_le_rpow hq hqa hd.le
  have hradEq :
      (q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) =
        q ^ ((p.val - 2) / p.val) *
          (2 : ℝ) ^ (-((j : ℝ) / p.val)) := by
    rw [htime, Real.mul_rpow (Real.rpow_nonneg hq _) (by positivity)]
    rw [← Real.rpow_mul hq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    · field_simp [ne_of_gt hp0]
    · field_simp [ne_of_gt hp0]
  rw [hradEq]
  exact mul_le_mul_of_nonneg_right hqpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

theorem _root_.PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_factorization (p : PParabolic.Exponent) (j : ℕ) (q : ℝ)
    (hq : 0 < q) :
    (q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) =
      q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
  have htime : 0 ≤ PParabolic.intrinsicTime j :=
    (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1.le
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) htime]
  rw [← Real.rpow_mul hq.le]
  congr 1
  field_simp [ne_of_gt p.pos]

theorem _root_.PParabolic.Boundary.Internal.Sufficiency.degenerate_radius_majorant_tendsto (p : PParabolic.Exponent) (a : ℝ)
    (_ha : 0 < a) (_hp2 : 2 < p.val) :
    Filter.Tendsto
      (fun j : ℕ => a ^ ((p.val - 2) / p.val) *
        (2 : ℝ) ^ (-((j : ℝ) / p.val))) Filter.atTop (nhds 0) := by
  let b : ℝ := (2 : ℝ) ^ (-1 / p.val)
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hb1 : b < 1 := by
    dsimp only [b]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) p.pos
  have hpow : Filter.Tendsto (fun j : ℕ => b ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have hbEq (j : ℕ) : (2 : ℝ) ^ (-((j : ℝ) / p.val)) = b ^ j := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  simpa only [hbEq, mul_zero] using
    hpow.const_mul (a ^ ((p.val - 2) / p.val))

private theorem finite_union_localization_core
    {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent) (T : PParabolic.IntrinsicData n p)
    (a _H D τ c₀ : ℝ) (ha : 0 < a) (_hH : a < _H) (hD : 0 < D) (hτ : 0 < τ)
    (hc₀ : 0 < c₀) (hc₀le : c₀ ≤ 1)
    (_hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hbranch : p.val < 2 ∨ 2 < p.val)
    (ω q : ℕ → ℝ)
    (hω : ∀ j : ℕ, 1 ≤ j → 0 ≤ ω j ∧ ω j ≤ a)
    (hq : ∀ j : ℕ, 1 ≤ j → 0 < ω j → ω j / 2 < q j ∧ q j ≤ ω j)
    (hqzero : ∀ j : ℕ, ω j ≤ 0 → q j = 0)
    (hdivq : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q)
    : ∀ J₀ : ℕ, ∃ (J : ℕ) (R : ℝ),
      J₀ ≤ J ∧ 1 ≤ J ∧ 0 < R ∧
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (fun j => if J ≤ j ∧ 0 < ω j ∧
          (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) < R
          then (if 2 < p.val then q j else c₀ * q j) else 0) ∧
      (∀ (j : ℕ) (hj : 1 ≤ j) (_hJj : J ≤ j) (hωj : 0 < ω j),
        (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) < R →
        closure (PParabolic.intrinsicTestCylinder T j (q j)
          (by have hp := (hq j hj hωj).1
              linarith)) ⊆
            PParabolic.euclideanBall D ×ˢ Ioo (-τ) τ ∧
        IsCompact (PParabolic.intrinsicTestSet T j (q j)
          (by have hp := (hq j hj hωj).1
              linarith)) ∧
        PParabolic.intrinsicTestSet T j (q j)
            (by have hp := (hq j hj hωj).1
                linarith) ⊆
          PParabolic.euclideanBall D ×ˢ Ioo (-τ) τ ∩ {z : PParabolic.Space n × ℝ | z.2 < 0}) := by
  classical
  intro J₀
  let r : ℕ → ℝ := fun j =>
    (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)
  let δ : ℕ → ℝ := fun j => if 2 < p.val then q j else c₀ * q j
  let Qstar : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall D ×ˢ Ioo (-τ) τ
  have htime (j : ℕ) : PParabolic.intrinsicTime j =
      (2 : ℝ) ^ (-(j : ℝ)) := by
    dsimp only [PParabolic.intrinsicTime]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simpa only [one_div] using (one_div_pow (2 : ℝ) j)
  have hqnonneg (j : ℕ) (hj : 1 ≤ j) : 0 ≤ q j := by
    by_cases hωpos : 0 < ω j
    · linarith [(hq j hj hωpos).1]
    · rw [hqzero j (le_of_not_gt hωpos)]
  have hqle (j : ℕ) (hj : 1 ≤ j) : q j ≤ a := by
    by_cases hωpos : 0 < ω j
    · exact ((hq j hj hωpos).2).trans (hω j hj).2
    · rw [hqzero j (le_of_not_gt hωpos)]
      exact ha.le
  have hδnonneg (j : ℕ) (hj : 1 ≤ j) : 0 ≤ δ j := by
    by_cases hdeg : 2 < p.val
    · simpa only [δ, if_pos hdeg] using hqnonneg j hj
    · simp only [δ, if_neg hdeg]
      exact mul_nonneg hc₀.le (hqnonneg j hj)
  have hδle (j : ℕ) (hj : 1 ≤ j) : δ j ≤ a := by
    by_cases hdeg : 2 < p.val
    · simpa only [δ, if_pos hdeg] using hqle j hj
    · simp only [δ, if_neg hdeg]
      exact (mul_le_mul_of_nonneg_left (hqle j hj) hc₀.le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₀le ha.le)
  have hδzero (j : ℕ) (hωj : ω j ≤ 0) : δ j = 0 := by
    by_cases hdeg : 2 < p.val
    · simp [δ, hdeg, hqzero j hωj]
    · simp [δ, hdeg, hqzero j hωj]
  have hδdiv : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries δ := by
    by_cases hdeg : 2 < p.val
    · simpa only [δ, if_pos hdeg] using hdivq
    · have hscale := diverges_mul_const_of_pos c₀ hc₀ q hdivq
      simpa only [δ, if_neg hdeg] using hscale
  have hL : 0 < T.scale := by linarith [T.four_lt_scale]
  have hU : IsOpen Qstar := (PParabolic.Analysis.isOpen_euclideanBall D).prod isOpen_Ioo
  have h0 : (0 : PParabolic.Space n × ℝ) ∈ Qstar := by
    change (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall D ∧ (0 : ℝ) ∈ Ioo (-τ) τ
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < D
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hD
    · exact ⟨by linarith, by linarith⟩
  obtain ⟨_, _, R, Jgeom, _hd', _hτ', hR, _hRsmall, hinner, hgeometry⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.eventually_reference_cylinder_closure
      (n := n) T.scale hL r Qstar hU h0
  have hradBound (hdeg : 2 < p.val) (j : ℕ) (hj : 1 ≤ j) : r j ≤
      a ^ ((p.val - 2) / p.val) * (2 : ℝ) ^ (-((j : ℝ) / p.val)) := by
    dsimp only [r]
    exact PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_bound p j (q j) a (hqnonneg j hj)
      (hqle j hj) hdeg
  have hdegenerateSmall (hdeg : 2 < p.val) :
      ∃ J : ℕ, 1 ≤ J ∧ ∀ j : ℕ, J ≤ j → r j < R := by
    let b : ℝ := (2 : ℝ) ^ (-1 / p.val)
    have hb0 : 0 ≤ b := by dsimp only [b]; positivity
    have hb1 : b < 1 := by
      dsimp only [b]
      apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) p.pos
    have hpow : Filter.Tendsto (fun j : ℕ => b ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
    have hbEq (j : ℕ) : (2 : ℝ) ^ (-((j : ℝ) / p.val)) = b ^ j := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hupper : Filter.Tendsto
        (fun j : ℕ => a ^ ((p.val - 2) / p.val) *
          (2 : ℝ) ^ (-((j : ℝ) / p.val))) Filter.atTop (nhds 0) := by
      simpa only [hbEq, mul_zero] using
        hpow.const_mul (a ^ ((p.val - 2) / p.val))
    obtain ⟨Jlim, hJlim⟩ := Filter.eventually_atTop.mp
      (hupper.eventually (Iio_mem_nhds hR))
    let J := max Jlim 1
    refine ⟨J, le_max_right _ _, ?_⟩
    intro j hj
    exact (hradBound hdeg j (by omega)).trans_lt (hJlim j (le_trans (le_max_left _ _) hj))
  have hδnonnegAll : ∀ j : ℕ, 1 ≤ j → 0 ≤ δ j := hδnonneg
  have hδdivTail (J : ℕ) (hJ : 1 ≤ J) :
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (fun j => if J ≤ j then δ j else 0) := by
    have htail := diverges_tail_indicator_of_diverges δ hδnonnegAll hδdiv (J - 1)
    have hJsub : J - 1 + 1 = J := Nat.sub_add_cancel hJ
    have hJiff (j : ℕ) : J - 1 < j ↔ J ≤ j := by
      constructor
      · intro hj
        have hj' : J - 1 + 1 ≤ j := (Nat.lt_iff_add_one_le).mp hj
        rw [hJsub] at hj'
        exact hj'
      · intro hj
        have hlt : J - 1 < J := by omega
        exact hlt.trans_le hj
    have heq : (fun j => if J - 1 < j then δ j else 0) =
        (fun j => if J ≤ j then δ j else 0) := by
      funext j
      by_cases hj : J ≤ j <;> simp [hj, hJiff j]
    rw [heq] at htail
    exact htail
  have hQtail (J : ℕ) (hJ : 1 ≤ J) (hsing : p.val < 2) :
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (fun j => if J ≤ j ∧ r j < R then q j else 0) := by
    have hscale (j : ℕ) (hj : 1 ≤ j) (hqj : 0 < q j) :
          q j ^ (2 - p.val) * r j ^ p.val = (2 : ℝ) ^ (-(j : ℝ)) := by
        have hωpos : 0 < ω j := by
          by_contra hnot
          have hqzero' := hqzero j (le_of_not_gt hnot)
          linarith
        have hqpos : 0 < q j := by linarith [(hq j hj hωpos).1]
        have hrEq : r j = PParabolic.intrinsicRadius p j (q j) hqpos := by
          dsimp only [r, PParabolic.intrinsicRadius]
        rw [hrEq]
        calc
          q j ^ (2 - p.val) *
              PParabolic.intrinsicRadius p j (q j) hqpos ^ p.val =
              PParabolic.intrinsicTime j :=
                (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) hqpos).2.2
          _ = (2 : ℝ) ^ (-(j : ℝ)) := htime j
    have hrpos (j : ℕ) (hj : 1 ≤ j) (hqj : 0 < q j) : 0 < r j := by
        have hωpos : 0 < ω j := by
          by_contra hnot
          have hqzero' := hqzero j (le_of_not_gt hnot)
          linarith
        have hqpos : 0 < q j := by linarith [(hq j hj hωpos).1]
        have hrEq : r j = PParabolic.intrinsicRadius p j (q j) hqpos := by
          dsimp only [r, PParabolic.intrinsicRadius]
        rw [hrEq]
        exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) hqpos).2.1
    have hsummable := singular_nonlocal_terms_summable p.val R q r p.one_lt hsing hR
      hqnonneg hrpos hscale
    have hlocal := diverges_when_complement_summable q hqnonneg hdivq
      (discard := fun j => R ≤ r j) hsummable
    have hlocalNonneg (j : ℕ) (hj : 1 ≤ j) :
        0 ≤ (if R ≤ r j then 0 else q j) := by
      by_cases hh : R ≤ r j
      · simp [hh]
      · simp [hh, hqnonneg j hj]
    have hlocalTail := diverges_tail_indicator_of_diverges
      (fun j => if R ≤ r j then 0 else q j) hlocalNonneg hlocal (J - 1)
    have heqLocal :
        (fun j => if J - 1 < j then (if R ≤ r j then 0 else q j) else 0) =
        (fun j => if J ≤ j ∧ r j < R then q j else 0) := by
      funext j
      have hJiff (j : ℕ) : J - 1 < j ↔ J ≤ j := by
        constructor
        · intro hj
          have hj' : J - 1 + 1 ≤ j := (Nat.lt_iff_add_one_le).mp hj
          rw [Nat.sub_add_cancel hJ] at hj'
          exact hj'
        · intro hj
          have hlt : J - 1 < J := by omega
          exact hlt.trans_le hj
      by_cases hJ' : J ≤ j
      · by_cases hR' : R ≤ r j <;> simp [hJiff j, hJ', hR']
      · simp [hJiff j, hJ']
    rw [heqLocal] at hlocalTail
    exact hlocalTail
  let Jtime := max J₀ (max Jgeom 1)
  have hJtime : J₀ ≤ Jtime := le_max_left _ _
  have hJtimepos : 1 ≤ Jtime := le_trans (le_max_right _ _) (le_max_right _ _)
  have hJgeom : Jgeom ≤ Jtime := le_trans (le_max_left _ _) (le_max_right _ _)
  by_cases hsing : p.val < 2
  · have hdivret := hQtail Jtime hJtimepos hsing
    refine ⟨Jtime, R, hJtime, hJtimepos, hR, ?_, ?_⟩
    · have heq : (fun j => if Jtime ≤ j ∧ 0 < ω j ∧ r j < R then δ j else 0) =
          (fun j => if Jtime ≤ j ∧ r j < R then c₀ * q j else 0) := by
        funext j
        have hpnot : ¬ 2 < p.val := by linarith
        by_cases hcond : Jtime ≤ j ∧ r j < R
        · by_cases hωpos : 0 < ω j
          · simp [δ, hpnot, hcond, hωpos]
          · have hq0 := hqzero j (le_of_not_gt hωpos)
            simp [δ, hcond, hωpos, hq0]
        · have hleft : ¬ (Jtime ≤ j ∧ 0 < ω j ∧ r j < R) := by
            rintro ⟨hJ, hωpos, hr⟩
            exact hcond ⟨hJ, hr⟩
          simp [hcond, hleft]
      rw [heq]
      simpa only [mul_ite, mul_zero] using (diverges_mul_const_of_pos c₀ hc₀
        (fun j => if Jtime ≤ j ∧ r j < R then q j else 0) hdivret)
    · intro j hj hJj hωpos hrj
      have hgeom := hgeometry j (hJgeom.trans hJj) hrj
      have hqpos : 0 < q j := by linarith [(hq j hj hωpos).1]
      have hradEq : r j = PParabolic.intrinsicRadius p j (q j) hqpos := by
        dsimp only [r, PParabolic.intrinsicRadius]
      have htimePos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) hqpos).1
      have hcomp := PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j (q j) hqpos
      have hKQ : PParabolic.intrinsicTestSet T j (q j) hqpos ⊆
          PParabolic.intrinsicTestCylinder T j (q j) hqpos := hcomp.2.2.2
      have hKcompact : IsCompact (PParabolic.intrinsicTestSet T j (q j) hqpos) :=
        hcomp.2.2.1
      have hKneg : PParabolic.intrinsicTestSet T j (q j) hqpos ⊆
          {z : PParabolic.Space n × ℝ | z.2 < 0} := by
        intro z hz
        have htimeInterval := hz.2.2
        exact lt_of_le_of_lt htimeInterval.2 (by nlinarith [htimePos])
      have hCylEq : PParabolic.intrinsicTestCylinder T j (q j) hqpos =
          PParabolic.euclideanBall (8 * T.scale * r j) ×ˢ
            Ioo (-5 * (2 : ℝ) ^ (-(j : ℝ))) ((2 : ℝ) ^ (-(j : ℝ))) := by
        simp only [PParabolic.intrinsicTestCylinder,
          PParabolic.spaceTimeCylinder, hradEq, htime]
      have hCyl : closure (PParabolic.intrinsicTestCylinder T j (q j) hqpos) ⊆ Qstar := by
        rw [hCylEq]
        exact hgeom.2.trans hinner
      have hKQstar := hKQ.trans (subset_closure.trans hCyl)
      exact ⟨hCyl, hKcompact, fun z hz => ⟨hKQstar hz, hKneg hz⟩⟩
  · have hdeg : 2 < p.val := by
      rcases hbranch with hp2' | hp2'
      · exact False.elim (hsing hp2')
      · exact hp2'
    obtain ⟨Jrad, hJradpos, hradsmall⟩ := hdegenerateSmall hdeg
    let J := max Jtime Jrad
    have hJ : Jtime ≤ J := le_max_left _ _
    have hJr : Jrad ≤ J := le_max_right _ _
    have hJpos : 1 ≤ J := le_trans hJtimepos hJ
    have htail := hδdivTail J hJpos
    have heq : (fun j => if J ≤ j ∧ 0 < ω j ∧ r j < R then δ j else 0) =
        (fun j => if J ≤ j then δ j else 0) := by
      funext j
      by_cases hJ' : J ≤ j
      · by_cases hωpos : 0 < ω j
        · have hrad' := hradsmall j (le_trans hJr hJ')
          simp [hJ', hωpos, hrad']
        · have hωle : ω j ≤ 0 := le_of_not_gt hωpos
          have hzero' := hδzero j hωle
          simp [hJ', hωpos, hzero']
      · simp [hJ']
    have hdivret := htail
    have hJ0 : J₀ ≤ J := hJtime.trans hJ
    have hJpos : 1 ≤ J := le_trans hJtimepos hJ
    refine ⟨J, R, hJ0, hJpos, hR, ?_, ?_⟩
    · rw [heq]
      exact htail
    · intro j hj hjtail hωpos hrj
      have hgeom : Jgeom ≤ j := hJgeom.trans (hJ.trans hjtail)
      have hgeom' := hgeometry j hgeom hrj
      have hqpos : 0 < q j := by linarith [(hq j hj hωpos).1]
      have hradEq : r j = PParabolic.intrinsicRadius p j (q j) hqpos := by
        dsimp only [r, PParabolic.intrinsicRadius]
      have htimePos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) hqpos).1
      have hcomp := PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j (q j) hqpos
      have hKQ : PParabolic.intrinsicTestSet T j (q j) hqpos ⊆
          PParabolic.intrinsicTestCylinder T j (q j) hqpos := hcomp.2.2.2
      have hKcompact : IsCompact (PParabolic.intrinsicTestSet T j (q j) hqpos) :=
        hcomp.2.2.1
      have hKneg : PParabolic.intrinsicTestSet T j (q j) hqpos ⊆
          {z : PParabolic.Space n × ℝ | z.2 < 0} := by
        intro z hz
        have htimeInterval := hz.2.2
        exact lt_of_le_of_lt htimeInterval.2 (by nlinarith [htimePos])
      have hCylEq : PParabolic.intrinsicTestCylinder T j (q j) hqpos =
          PParabolic.euclideanBall (8 * T.scale * r j) ×ˢ
            Ioo (-5 * (2 : ℝ) ^ (-(j : ℝ))) ((2 : ℝ) ^ (-(j : ℝ))) := by
        simp only [PParabolic.intrinsicTestCylinder,
          PParabolic.spaceTimeCylinder, hradEq, htime]
      have hCyl : closure (PParabolic.intrinsicTestCylinder T j (q j) hqpos) ⊆ Qstar := by
        rw [hCylEq]
        exact hgeom'.2.trans hinner
      have hKQstar := hKQ.trans (subset_closure.trans hCyl)
      exact ⟨hCyl, hKcompact, fun z hz => ⟨hKQstar hz, hKneg hz⟩⟩

private theorem finite_union_localization_normalized
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (T : PParabolic.IntrinsicData n p)
    (a H D τ c₀ : ℝ) (ha : 0 < a) (hH : a < H) (hD : 0 < D) (hτ : 0 < τ)
    (hc₀ : 0 < c₀) (hc₀le : c₀ ≤ 1)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hbranch : p.val < 2 ∨ 2 < p.val)
    (ω q : ℕ → ℝ)
    (hω : ∀ j : ℕ, 1 ≤ j → 0 ≤ ω j ∧ ω j ≤ a)
    (hq : ∀ j : ℕ, 1 ≤ j → 0 < ω j → ω j / 2 < q j ∧ q j ≤ ω j)
    (hqzero : ∀ j : ℕ, ω j ≤ 0 → q j = 0)
    (hdivq : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q) :
    let r : ℕ → ℝ := fun j =>
      (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)
    (2 < p.val →
      (∀ j : ℕ, 1 ≤ j → 0 < ω j →
        (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) =
            q j ^ ((p.val - 2) / p.val) *
              PParabolic.intrinsicTime j ^ (1 / p.val) ∧
          (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
            a ^ ((p.val - 2) / p.val) *
              (2 : ℝ) ^ (-((j : ℝ) / p.val))) ∧
        Filter.Tendsto
          (fun j : ℕ => a ^ ((p.val - 2) / p.val) *
            (2 : ℝ) ^ (-((j : ℝ) / p.val))) Filter.atTop (nhds 0)) ∧
    (∀ J₀ : ℕ, ∃ B : Set ℕ,
      B ⊆ {j : ℕ | 0 < ω j} ∩ Set.Ici J₀ ∧
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (B.indicator (fun j => if 2 < p.val then q j else c₀ * q j)) ∧
      ∀ j : ℕ, j ∈ B →
        closure (PParabolic.euclideanBall (n := n) (8 * T.scale * r j) ×ˢ
          Ioo (-5 * PParabolic.intrinsicTime j)
            (PParabolic.intrinsicTime j)) ⊆
            PParabolic.euclideanBall D ×ˢ Ioo (-τ) τ ∧
        IsCompact (T.thetaᶜ ∩ (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j)
            (-2 * PParabolic.intrinsicTime j))) ∧
        T.thetaᶜ ∩ (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j)
            (-2 * PParabolic.intrinsicTime j)) ⊆
          PParabolic.euclideanBall D ×ˢ Ioo (-τ) τ ∩ {z : PParabolic.Space n × ℝ | z.2 < 0}) := by
  let r : ℕ → ℝ := fun j =>
    (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)
  let δ : ℕ → ℝ := fun j => if 2 < p.val then q j else c₀ * q j
  have hcore := finite_union_localization_core hn p T a H D τ c₀ ha hH hD hτ
    hc₀ hc₀le hpc hbranch ω q hω hq hqzero hdivq
  constructor
  · intro hp2
    constructor
    · intro j hj hωj
      have hqj : 0 < q j := by linarith [(hq j hj hωj).1]
      exact ⟨PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_factorization p j (q j) hqj,
        PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_bound p j (q j) a (le_of_lt hqj)
          ((hq j hj hωj).2.trans (hω j hj).2) hp2⟩
    · exact PParabolic.Boundary.Internal.Sufficiency.degenerate_radius_majorant_tendsto p a ha hp2
  · intro J₀
    obtain ⟨J, R, hJ₀, hJpos, hR, hdiv, hgeometry⟩ := hcore J₀
    let B : Set ℕ := {j | J ≤ j ∧ 0 < ω j ∧ r j < R}
    refine ⟨B, ?_, ?_, ?_⟩
    · intro j hj
      rcases hj with ⟨hJj, hωj, _hrj⟩
      exact ⟨hωj, hJ₀.trans hJj⟩
    · have hindicator : B.indicator δ =
          (fun j => if J ≤ j ∧ 0 < ω j ∧ r j < R then δ j else 0) := by
        funext j
        simp [Set.indicator, B]
      rw [hindicator]
      simpa only [δ] using hdiv
    · intro j hj
      rcases hj with ⟨hJj, hωj, hrj⟩
      have hj1 : 1 ≤ j := le_trans hJpos hJj
      have hqj : 0 < q j := by linarith [(hq j hj1 hωj).1]
      have hgeom := hgeometry j hj1 hJj hωj hrj
      have hradEq : r j = PParabolic.intrinsicRadius p j (q j) hqj := by
        dsimp only [r, PParabolic.intrinsicRadius]
      have hQeq : PParabolic.euclideanBall (n := n) (8 * T.scale * r j) ×ˢ
          Ioo (-5 * PParabolic.intrinsicTime j)
            (PParabolic.intrinsicTime j) =
          PParabolic.intrinsicTestCylinder T j (q j) hqj := by
        simp only [PParabolic.intrinsicTestCylinder,
          PParabolic.spaceTimeCylinder, hradEq]
      have hKeq : T.thetaᶜ ∩ (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j)
            (-2 * PParabolic.intrinsicTime j)) =
          PParabolic.intrinsicTestSet T j (q j) hqj := by
        simp only [PParabolic.intrinsicTestSet, hradEq]
      rw [hQeq]
      rw [hKeq]
      exact hgeom


theorem _root_.PParabolic.Boundary.Internal.Sufficiency.finite_union_localization
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (T : PParabolic.IntrinsicData n p)
    (a H D τ c₀ : ℝ) (ha : 0 < a) (hH : a < H) (hD : 0 < D) (hτ : 0 < τ)
    (hc₀ : 0 < c₀) (hc₀le : c₀ ≤ 1)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hbranch : p.val < 2 ∨ 2 < p.val)
    (A : ℕ → Set ℝ) (hA : ∀ j, A j ⊆ Ioc 0 a)
    (hdivω : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
      (fun j => sSup (A j ∪ {0}))) :
    ∃ q : ℕ → ℝ,
      (∀ j, 0 < sSup (A j ∪ {0}) →
        q j ∈ A j ∧ sSup (A j ∪ {0}) / 2 < q j ∧
          q j ≤ sSup (A j ∪ {0}) ∧ sSup (A j ∪ {0}) ≤ a) ∧
      (let r : ℕ → ℝ := fun j =>
        (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)
       (2 < p.val →
          (∀ j : ℕ, 1 ≤ j → 0 < sSup (A j ∪ {0}) →
            (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) =
                q j ^ ((p.val - 2) / p.val) *
                  PParabolic.intrinsicTime j ^ (1 / p.val) ∧
              (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
                a ^ ((p.val - 2) / p.val) *
                  (2 : ℝ) ^ (-((j : ℝ) / p.val))) ∧
            Filter.Tendsto
              (fun j : ℕ => a ^ ((p.val - 2) / p.val) *
                (2 : ℝ) ^ (-((j : ℝ) / p.val))) Filter.atTop (nhds 0)) ∧
        (∀ J₀ : ℕ, ∃ B : Set ℕ,
          B ⊆ {j : ℕ | 0 < sSup (A j ∪ {0})} ∩ Set.Ici J₀ ∧
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
            (B.indicator (fun j => if 2 < p.val then q j else c₀ * q j)) ∧
          ∀ j : ℕ, j ∈ B →
            closure (PParabolic.euclideanBall (n := n) (8 * T.scale * r j) ×ˢ
              Ioo (-5 * PParabolic.intrinsicTime j)
                (PParabolic.intrinsicTime j)) ⊆
                PParabolic.euclideanBall D ×ˢ Ioo (-τ) τ ∧
            IsCompact (T.thetaᶜ ∩ (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
              Icc (-4 * PParabolic.intrinsicTime j)
                (-2 * PParabolic.intrinsicTime j))) ∧
            T.thetaᶜ ∩ (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
              Icc (-4 * PParabolic.intrinsicTime j)
                (-2 * PParabolic.intrinsicTime j)) ⊆
              PParabolic.euclideanBall D ×ˢ Ioo (-τ) τ ∩ {z : PParabolic.Space n × ℝ | z.2 < 0})) := by
  let ω : ℕ → ℝ := fun j => sSup (A j ∪ {0})
  let selection := PParabolic.Analysis.Internal.Selection.admissible_increment_selection a ha A hA
  let q : ℕ → ℝ := Classical.choose selection.2
  have hb (j : ℕ) : BddAbove (A j ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · exact (hA j hx).2
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hωlo (j : ℕ) : 0 ≤ ω j := le_csSup (hb j) (Or.inr (Set.mem_singleton 0))
  have hωhi (j : ℕ) : ω j ≤ a := by
    apply csSup_le (s := A j ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    rintro x (hx | hx)
    · exact (hA j hx).2
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hωbound : ∀ j : ℕ, 1 ≤ j → 0 ≤ ω j ∧ ω j ≤ a := by
    intro j _hj
    exact ⟨hωlo j, hωhi j⟩
  have hspec := Classical.choose_spec selection.2
  have hqbound : ∀ j : ℕ, 1 ≤ j → 0 < ω j →
      ω j / 2 < q j ∧ q j ≤ ω j := by
    intro j _hj hωj
    rcases hspec.1 j hωj with ⟨_hqA, hhalf, hle, _hωle⟩
    exact ⟨hhalf, hle⟩
  have hdivω' : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries ω := by
    simpa only [ω] using hdivω
  have hdivq : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q :=
    hspec.2.2.2.2 hdivω'
  have hqzero : ∀ j : ℕ, ω j ≤ 0 → q j = 0 := hspec.2.1
  refine ⟨q, ?_, ?_⟩
  · intro j hωj
    exact hspec.1 j hωj
  · exact Wiener.Sufficiency.finite_union_localization_normalized hn p T a H D τ c₀ ha hH hD hτ
      hc₀ hc₀le hpc hbranch ω q hωbound hqbound hqzero hdivq

end Wiener.Sufficiency

