/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Perron.Perron
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Analysis.Series.SeriesDivergence
import PParabolic.Capacity.CompactCapacityHeightConsistency
import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
import PParabolic.Boundary.Sufficiency.FiniteUnionLocalization
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open Set MeasureTheory
open scoped Topology BigOperators

/-- The terminal cylinder is a nonempty bounded open set with the origin on its boundary. -/
theorem _root_.PParabolic.Examples.Internal.Examples.terminal_slice_domain_basic {n : ℕ} :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0}
    Θ.Nonempty ∧ IsOpen Θ ∧ Bornology.IsBounded Θ ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      frontier Θ =
        (closure (PParabolic.euclideanBall 1) ×ˢ ({0} : Set ℝ)) ∪
          (closure (PParabolic.euclideanBall 1) ×ˢ ({-1} : Set ℝ)) ∪
          (frontier (PParabolic.euclideanBall 1) ×ˢ Set.Icc (-1 : ℝ) 0) := by
  let Θ : Set (PParabolic.Space n × ℝ) :=
    {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0}
  have hTheta : Θ = PParabolic.euclideanBall 1 ×ˢ Set.Ioo (-1 : ℝ) 0 := by
    ext z
    simp [Θ, PParabolic.euclideanBall]
  have hnonempty : Θ.Nonempty := by
    rw [hTheta]
    refine Set.Nonempty.prod ?_ ?_
    · exact ⟨0, by simp [PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm]⟩
    · exact Set.nonempty_Ioo.mpr (by norm_num)
  have hopen : IsOpen Θ := by
    rw [hTheta]
    exact (PParabolic.Analysis.isOpen_euclideanBall 1).prod isOpen_Ioo
  have hbounded : Bornology.IsBounded Θ := by
    rw [hTheta]
    exact (PParabolic.Analysis.isBounded_euclideanBall 1).prod (Metric.isBounded_Ioo (-1 : ℝ) 0)
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
    rw [frontier_eq_closure_inter_closure, hTheta, closure_prod_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact subset_closure (by simp [PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm])
    · rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
      norm_num
    · have hnot : (0 : PParabolic.Space n × ℝ) ∉ Θ := by
        simp [Θ]
      exact subset_closure hnot
  have hboundary : frontier Θ =
      (closure (PParabolic.euclideanBall 1) ×ˢ ({0} : Set ℝ)) ∪
        (closure (PParabolic.euclideanBall 1) ×ˢ ({-1} : Set ℝ)) ∪
        (frontier (PParabolic.euclideanBall 1) ×ˢ Set.Icc (-1 : ℝ) 0) := by
    rw [hTheta, frontier_prod_eq, frontier_Ioo (by norm_num),
      closure_Ioo (by norm_num)]
    ext ⟨x, t⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_Icc]
    tauto
  exact ⟨hnonempty, hopen, hbounded, hfront, hboundary⟩

private theorem terminal_slice_time_le_third (j : ℕ) (hj : 3 ≤ j) :
    PParabolic.intrinsicTime j ≤ (1 / 8 : ℝ) := by
  have hjdecomp : j = 3 + (j - 3) := by omega
  rw [hjdecomp]
  dsimp only [PParabolic.intrinsicTime]
  rw [pow_add]
  have hpow : (2 : ℝ)⁻¹ ^ (j - 3) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hbase : 0 ≤ (2 : ℝ)⁻¹ ^ 3 := by positivity
  calc
    (2 : ℝ)⁻¹ ^ 3 * (2 : ℝ)⁻¹ ^ (j - 3) ≤ (2 : ℝ)⁻¹ ^ 3 * 1 :=
      mul_le_mul_of_nonneg_left hpow hbase
    _ = (2 : ℝ)⁻¹ ^ 3 := by rw [mul_one]
    _ = (1 / 8 : ℝ) := by norm_num

private theorem terminal_slice_time_pos (j : ℕ) : 0 < PParabolic.intrinsicTime j := by
  dsimp only [PParabolic.intrinsicTime]
  positivity

private theorem terminal_slice_time_identity (j : ℕ) :
    PParabolic.intrinsicTime j = (2 : ℝ) ^ (-(j : ℝ)) := by
  dsimp only [PParabolic.intrinsicTime]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simpa only [one_div] using (one_div_pow (2 : ℝ) j)

private theorem terminal_slice_spatial_closure_bound {n : ℕ} {r : ℝ}
    {x : PParabolic.Space n} (hx : x ∈ closure (PParabolic.euclideanBall r)) :
    PParabolic.spatialLength x ≤ r := by
  have hcont : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed {y : PParabolic.Space n | PParabolic.spatialLength y ≤ r} :=
    isClosed_le hcont continuous_const
  have hball : PParabolic.euclideanBall r ⊆ {y : PParabolic.Space n | PParabolic.spatialLength y ≤ r} := by
    intro y hy
    change PParabolic.spatialLength y < r at hy
    exact hy.le
  exact (closure_minimal hball hclosed) hx

private theorem terminal_slice_compact_empty {n : ℕ} {p : PParabolic.Exponent}
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = {z : PParabolic.Space n × ℝ |
      PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0})
    (j : ℕ) (hj : 3 ≤ j) (q : ℝ) (hq : 0 < q)
    (hr : PParabolic.intrinsicRadius p j q hq < 1) :
    PParabolic.intrinsicTestSet T j q hq = ∅ := by
  classical
  ext z
  constructor
  · intro hz
    change z ∈ T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Set.Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) at hz
    rcases hz with ⟨hzT, ⟨hzx, hzt⟩⟩
    have hzT : z ∉ T.theta := by simpa only [Set.mem_compl_iff] using hzT
    rcases hzt with ⟨htlo, hthi⟩
    have hspace : PParabolic.spatialLength z.1 < 1 :=
      (terminal_slice_spatial_closure_bound hzx).trans_lt hr
    have htimepos := terminal_slice_time_pos j
    have htimele := terminal_slice_time_le_third j hj
    have htlo' : -1 < z.2 := by nlinarith
    have hthi' : z.2 < 0 := by nlinarith
    have hzTheta : z ∈ {w : PParabolic.Space n × ℝ |
        PParabolic.spatialLength w.1 < 1 ∧ -1 < w.2 ∧ w.2 < 0} :=
      ⟨hspace, htlo', hthi'⟩
    exact hzT (hT ▸ hzTheta)
  · intro hz
    cases hz

private theorem terminal_slice_capc_empty {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ)
    (hq : 0 < q) (hK : PParabolic.intrinsicTestSet T j q hq = ∅) :
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq = 0 := by
  let d : PParabolic.CapacityDatum n := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  have hd : d.compactSet = ∅ := by
    dsimp only [d, PParabolic.Capacity.Sufficiency.intrinsicCapacityData]
    exact hK
  have hempty := PParabolic.Capacity.Internal.Capacity.compactCapacity_empty hn p hp d hd
  have hconsistent := PParabolic.Capacity.Internal.Capacity.compactCapacity_intrinsic_consistency hn p hp T a ha j q hq
  have hle : PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq ≤ 0 := by
    apply ENNReal.ofReal_eq_zero.mp
    rw [hconsistent]
    exact hempty.1
  have hge : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq := by
    unfold PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a
    exact ENNReal.toReal_nonneg
  exact le_antisymm hle hge

private theorem terminal_slice_radius_mono_degenerate (p : PParabolic.Exponent) (j : ℕ)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hqa : q ≤ a)
    (hp : 2 < p.val) :
    PParabolic.intrinsicRadius p j q hq ≤ PParabolic.intrinsicRadius p j a ha := by
  rw [PParabolic.intrinsicRadius, PParabolic.intrinsicRadius,
    PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_factorization p j q hq,
    PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_factorization p j a ha]
  have hexp : 0 < (p.val - 2) / p.val := by positivity
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hq.le hqa hexp.le)
    (Real.rpow_nonneg (terminal_slice_time_pos j).le _)

private theorem terminal_slice_singular_radius_lt_one (p : PParabolic.Exponent) (j : ℕ)
    (q : ℝ) (hq : 0 < q) (hp : p.val < 2)
    (hthreshold : PParabolic.intrinsicTime j ^ (1 / (2 - p.val)) < q) :
    PParabolic.intrinsicRadius p j q hq < 1 := by
  have hd : 0 < 2 - p.val := by linarith
  have htime : 0 < PParabolic.intrinsicTime j := terminal_slice_time_pos j
  have hqpow : PParabolic.intrinsicTime j < q ^ (2 - p.val) := by
    have hpow := Real.rpow_lt_rpow
      (Real.rpow_nonneg htime.le _) hthreshold hd
    have hpowEq : (PParabolic.intrinsicTime j ^ (1 / (2 - p.val))) ^ (2 - p.val) =
        PParabolic.intrinsicTime j := by
      rw [← Real.rpow_mul htime.le]
      have hexp : (1 / (2 - p.val)) * (2 - p.val) = 1 := by
        rw [one_div]
        exact inv_mul_cancel₀ hd.ne'
      rw [hexp, Real.rpow_one]
    rw [hpowEq] at hpow
    exact hpow
  have hid := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.2
  have hqpowpos : 0 < q ^ (2 - p.val) := Real.rpow_pos_of_pos hq _
  have hradEq : PParabolic.intrinsicRadius p j q hq ^ p.val =
      PParabolic.intrinsicTime j / q ^ (2 - p.val) := by
    apply (eq_div_iff hqpowpos.ne').2
    calc
      PParabolic.intrinsicRadius p j q hq ^ p.val * q ^ (2 - p.val) =
          q ^ (2 - p.val) * PParabolic.intrinsicRadius p j q hq ^ p.val := by ring
      _ = PParabolic.intrinsicTime j := hid
  have hradpow : PParabolic.intrinsicRadius p j q hq ^ p.val < 1 := by
    rw [hradEq]
    exact (div_lt_one hqpowpos).2 hqpow
  by_contra hnot
  have hge : 1 ≤ PParabolic.intrinsicRadius p j q hq := le_of_not_gt hnot
  have hgepow : 1 ≤ PParabolic.intrinsicRadius p j q hq ^ p.val :=
    Real.one_le_rpow hge p.pos.le
  linarith

private theorem terminal_slice_omega_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_, _, hqa, _⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  constructor
  · change 0 ≤ sSup (A ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · change sSup (A ∪ {0}) ≤ a
    apply csSup_le (s := A ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro x hx
    rcases hx with hx | hx
    · rcases hx with ⟨_, _, hqa, _⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le

private theorem terminal_slice_divergence_iff_not_summable (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
  classical
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
  constructor
  · intro hdiv hsum
    apply hdiv
    refine ⟨∑' j, f j, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hsum.sum_le_tsum _ (fun i _ => hf i)
  · intro hsum hbounded
    apply hsum
    obtain ⟨B, hB⟩ := hbounded
    apply summable_of_sum_range_le hf (c := f 0 + B)
    intro N
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hn0 : 0 ∉ Finset.Icc 1 N := by simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => hf j)
    rw [Finset.sum_insert hn0] at hle
    exact hle.trans (add_le_add (le_refl _) (hB ⟨N, rfl⟩))

private theorem terminal_slice_exists_degenerate_radius_tail (p : PParabolic.Exponent)
    (a : ℝ) (ha : 0 < a) (hp2 : 2 < p.val) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ j : ℕ, J ≤ j →
      PParabolic.intrinsicRadius p j a ha < 1 := by
  let f : ℕ → ℝ := fun j =>
    a ^ ((p.val - 2) / p.val) * (2 : ℝ) ^ (-((j : ℝ) / p.val))
  have hlim := PParabolic.Boundary.Internal.Sufficiency.degenerate_radius_majorant_tendsto p a ha hp2
  have hev : ∀ᶠ j : ℕ in atTop, f j < 1 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max 3 N, le_max_left _ _, ?_⟩
  intro j hj
  have hjN : N ≤ j := le_trans (le_max_right _ _) hj
  have hmajor := PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_bound p j a a ha.le le_rfl hp2
  exact lt_of_le_of_lt hmajor (hN j hjN)

/-- The degenerate terminal-slice test sets vanish on a tail for every intrinsic
data with this domain. -/
private theorem terminal_slice_degenerate_empty {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) (_hpn : p.val < n)
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = {z : PParabolic.Space n × ℝ |
      PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0})
    (a : ℝ) (ha : 0 < a) :
    ∃ j₀ : ℕ, 3 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      (∀ q : ℝ, ∀ hq : 0 < q, q ≤ a →
        PParabolic.intrinsicRadius p j q hq ≤ PParabolic.intrinsicRadius p j a ha ∧
        PParabolic.intrinsicRadius p j a ha < 1 ∧
        PParabolic.intrinsicTestSet T j q hq = ∅ ∧
        q ∉ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp2) T a ha j) ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j = 0 := by
  have htail := terminal_slice_exists_degenerate_radius_tail p a ha hp2
  obtain ⟨j₀, hj₀, hsmall⟩ := htail
  refine ⟨j₀, hj₀, ?_⟩
  intro j hj
  have hra := hsmall j hj
  have hAempty : PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp2) T a ha j = ∅ := by
    ext q
    constructor
    · intro hqA
      rcases hqA with ⟨_, hq, hqa, htest⟩
      have hmono := terminal_slice_radius_mono_degenerate p j q a hq ha hqa hp2
      have hK := terminal_slice_compact_empty T hT j (le_trans hj₀ hj) q hq
        (hmono.trans_lt hra)
      have hcap := terminal_slice_capc_empty hn p (Or.inr hp2) T a ha j q hq hK
      have hrpos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
      have hpositive : 0 < T.threshold * q *
          (PParabolic.intrinsicRadius p j q hq) ^ n :=
        mul_pos (mul_pos T.threshold_pos hq) (pow_pos hrpos _)
      rw [hcap] at htest
      exact (not_lt_of_ge (le_of_lt hpositive)) htest
    · intro hq
      cases hq
  refine ⟨?_, ?_⟩
  · intro q hq hqa
    have hmono := terminal_slice_radius_mono_degenerate p j q a hq ha hqa hp2
    have hK := terminal_slice_compact_empty T hT j (le_trans hj₀ hj) q hq
      (hmono.trans_lt hra)
    exact ⟨hmono, hra, hK, by simp [hAempty]⟩
  · change sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp2) T a ha j ∪ {0}) = 0
    rw [hAempty]
    simp

/-- The singular terminal-slice upper bound holds uniformly for all intrinsic
data on the domain. -/
private theorem terminal_slice_singular_top {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = {z : PParabolic.Space n × ℝ |
      PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0})
    (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 3 ≤ j) :
    (∀ q : ℝ, ∀ hq : 0 < q,
      PParabolic.intrinsicTime j ^ (1 / (2 - p.val)) < q →
        PParabolic.intrinsicRadius p j q hq < 1 ∧
        PParabolic.intrinsicTestSet T j q hq = ∅ ∧
        q ∉ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl ⟨hpc, hp2⟩) T a ha j) ∧
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j ≤
      min a ((2 : ℝ) ^ (-((j : ℝ) / (2 - p.val)))) := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inl ⟨hpc, hp2⟩
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  let threshold : ℝ := PParabolic.intrinsicTime j ^ (1 / (2 - p.val))
  have hd : 0 < 2 - p.val := by linarith
  have htimeid := terminal_slice_time_identity j
  have hthresholdEq : threshold =
      (2 : ℝ) ^ (-((j : ℝ) / (2 - p.val))) := by
    dsimp only [threshold]
    rw [htimeid, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hthreshold_pos : 0 < threshold := by
    dsimp only [threshold]
    exact Real.rpow_pos_of_pos (terminal_slice_time_pos j) _
  have hnotadmissible : ∀ q : ℝ, ∀ hq : 0 < q,
      threshold < q → q ∉ A := by
    intro q hq hqthreshold hqA
    rcases hqA with ⟨_, hq', _, htest⟩
    have hr := terminal_slice_singular_radius_lt_one p j q hq hp2 hqthreshold
    have hK := terminal_slice_compact_empty T hT j hj q hq hr
    have hcap := terminal_slice_capc_empty hn p hp T a ha j q hq hK
    have hrpos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hpositive : 0 < T.threshold * q *
        (PParabolic.intrinsicRadius p j q hq) ^ n :=
      mul_pos (mul_pos T.threshold_pos hq) (pow_pos hrpos _)
    rw [hcap] at htest
    exact (not_lt_of_ge (le_of_lt hpositive)) htest
  have hω := terminal_slice_omega_bounds hn p hp T a ha j
  have hAupper : ∀ x : ℝ, x ∈ A → x ≤ threshold := by
    intro x hx
    have hxA : x ∈ A := hx
    rcases hx with ⟨_, hxpos, _, _⟩
    by_contra hxle
    have hlt : threshold < x := lt_of_not_ge hxle
    exact (hnotadmissible x hxpos hlt) hxA
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_, _, hxa, _⟩
      exact hxa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hωthreshold : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ threshold := by
    change sSup (A ∪ {0}) ≤ threshold
    apply csSup_le (s := A ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro x hx
    rcases hx with hx | hx
    · exact hAupper x hx
    · simpa only [Set.mem_singleton_iff.mp hx] using hthreshold_pos.le
  have hωnonneg : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := hω.1
  have hωa : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := hω.2
  refine ⟨?_, hωnonneg, ?_⟩
  · intro q hq hqthreshold
    have hr := terminal_slice_singular_radius_lt_one p j q hq hp2 hqthreshold
    have hK := terminal_slice_compact_empty T hT j hj q hq hr
    exact ⟨hr, hK, hnotadmissible q hq hqthreshold⟩
  · calc
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ min a threshold :=
        le_min hωa hωthreshold
      _ = min a ((2 : ℝ) ^ (-((j : ℝ) / (2 - p.val)))) := by
        rw [hthresholdEq]

/-- The intrinsic Wiener series converges at every height for all intrinsic
data on the terminal cylinder. -/
theorem _root_.PParabolic.Examples.Internal.Examples.terminal_slice_series_converges {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (hpn : 2 < p.val → p.val < n)
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = {z : PParabolic.Space n × ℝ |
      PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0})
    (a : ℝ) (ha : 0 < a) :
    Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) := by
  classical
  rcases hp with ⟨hpc, hp2⟩ | hp2
  · let hp' : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let f : ℕ → ℝ := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp' T a ha
    have hd : 0 < 2 - p.val := by linarith
    have hgeoBase :=
      (PParabolic.Analysis.Internal.Selection.dyadic_source_series (2 - p.val) hd 1 (by norm_num)).1
    have hgeo : Summable
        (fun k : ℕ => (2 : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / (2 - p.val)))) := by
      have hcomp : Summable
          (fun k : ℕ =>
            ((fun m : ℕ => (2 : ℝ) ^ (-(((m + 1) * 1 : ℕ) : ℝ) / (2 - p.val)))
              (k + 2))) :=
        hgeoBase.comp_injective (i := fun k : ℕ => k + 2)
          (by intro i j hij; exact Nat.add_right_cancel hij)
      have hfun : (fun k : ℕ =>
          (2 : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / (2 - p.val)))) =
          (fun k : ℕ =>
            ((fun m : ℕ =>
              (2 : ℝ) ^ (-(((m + 1) * 1 : ℕ) : ℝ) / (2 - p.val)))
              (k + 2))) := by
        funext k
        norm_num [Nat.cast_add, Nat.mul_one]
        congr 1
        ring
      rw [hfun]
      exact hcomp
    have hnonneg : ∀ k : ℕ, 0 ≤ f (k + 3) := by
      intro k
      have htop := Wiener.Examples.terminal_slice_singular_top hn p hpc hp2 T hT a ha (k + 3) (by omega)
      exact htop.2.1
    have hmajor : ∀ k : ℕ,
        f (k + 3) ≤ (2 : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / (2 - p.val))) := by
      intro k
      have htop := Wiener.Examples.terminal_slice_singular_top hn p hpc hp2 T hT a ha (k + 3) (by omega)
      exact htop.2.2.trans (min_le_right a
        ((2 : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / (2 - p.val)))))
    have htail : Summable (fun k : ℕ => f (k + 3)) :=
      Summable.of_nonneg_of_le hnonneg hmajor hgeo
    exact (summable_nat_add_iff 3).1 htail
  · let hp' : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inr hp2
    let f : ℕ → ℝ := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp' T a ha
    have hJ := Wiener.Examples.terminal_slice_degenerate_empty hn p hp2 (hpn hp2) T hT a ha
    obtain ⟨J, hJ3, hzero⟩ := hJ
    have htailzero : (fun k : ℕ => f (k + J)) = fun _ => 0 := by
      funext k
      exact (hzero (k + J) (by omega)).2
    have htail : Summable (fun k : ℕ => f (k + J)) := by
      rw [htailzero]
      exact summable_zero
    exact (summable_nat_add_iff J).1 htail

/-- The Wiener criterion implies that the origin is irregular because the
terminal-slice series converges. -/
theorem _root_.PParabolic.Examples.Internal.Examples.terminal_slice_irregular_origin {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0}
    let hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ :=
      (PParabolic.Examples.Internal.Examples.terminal_slice_domain_basic (n := n)).2.2.2.1
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
  dsimp only
  classical
  let Θ : Set (PParabolic.Space n × ℝ) :=
    {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0}
  have htopo := PParabolic.Examples.Internal.Examples.terminal_slice_domain_basic (n := n)
  have hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := htopo.2.2.2.1
  obtain ⟨L, Cstar, c₀, η, hL, hC, hLs, hc₀, hc₀le, hη, hη4, hrec, hcriterion⟩ :=
    PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p hp
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, htopo.2.1, htopo.2.2.1, hzero, hL, hC, hLs⟩
  have hsum : Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T 1 (by norm_num)) :=
    PParabolic.Examples.Internal.Examples.terminal_slice_series_converges hn p hp hpn T rfl 1 (by norm_num)
  have hnonneg : ∀ j : ℕ, 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T 1 (by norm_num) j :=
    fun j => (Wiener.Examples.terminal_slice_omega_bounds hn p hp T 1 (by norm_num) j).1
  have hnotdiv : ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T 1 (by norm_num)) :=
    fun hdiv => ((Wiener.Examples.terminal_slice_divergence_iff_not_summable _ hnonneg).1 hdiv) hsum
  intro hregular
  have hcrit := hcriterion Θ htopo.2.1 htopo.2.2.1 hzero
  exact hnotdiv ((hcrit.1.mp hregular) 1 (by norm_num))

end Wiener.Examples
