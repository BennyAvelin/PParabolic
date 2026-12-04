/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
namespace Wiener
end Wiener
namespace Wiener.LpDuality
end Wiener.LpDuality


/-! Disjoint finite indicator sums and their Lp limits. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace Wiener.LpDuality

/-- The union of the first `n` members of a sequence of sets. -/
noncomputable def _root_.PParabolic.Analysis.Internal.LpDuality.dualPartialSet {α : Type*}
    (f : ℕ → Set α) (n : ℕ) : Set α := ⋃ i ∈ Finset.range n, f i

/-- A literal signed sum of the first `n` indicator functions. -/
noncomputable def _root_.PParabolic.Analysis.Internal.LpDuality.dualSignedPartial {α : Type*}
    (f : ℕ → Set α) (c : ℕ → ℝ) (n : ℕ) : α → ℝ :=
  fun x => ∑ i ∈ Finset.range n, c i * (if x ∈ f i then 1 else 0)

theorem _root_.PParabolic.Analysis.Internal.LpDuality.abs_dualSignedPartial {α : Type*} {f : ℕ → Set α}
    (hd : Pairwise (Function.onFun Disjoint f)) (c : ℕ → ℝ)
    (hc : ∀ i, |c i| = 1) (n : ℕ) (x : α) :
    |PParabolic.Analysis.Internal.LpDuality.dualSignedPartial f c n x| =
      if x ∈ PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n then 1 else 0 := by
  classical
  by_cases hx : x ∈ PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n
  · have hmem : ∃ i < n, x ∈ f i := by
      rcases Set.mem_iUnion₂.mp (show x ∈ ⋃ i ∈ Finset.range n, f i from hx) with
        ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_range.mp hi, hxi⟩
    obtain ⟨j, hj, hxj⟩ := hmem
    have hj' : j ∈ Finset.range n := Finset.mem_range.mpr hj
    have hsum : (∑ i ∈ Finset.range n,
        (if x ∈ f i then c i else 0)) = c j := by
      rw [Finset.sum_eq_single j]
      · simp [hxj]
      · intro i hi hij
        have hnot : x ∉ f i := disjoint_left.mp (hd hij).symm hxj
        simp [hnot]
      · intro hjnot
        exact (hjnot hj').elim
    have hsum' : (∑ i ∈ Finset.range n,
        c i * (if x ∈ f i then (1 : ℝ) else 0)) = c j := by
      calc
        _ = ∑ i ∈ Finset.range n, (if x ∈ f i then c i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hxi : x ∈ f i <;> simp [hxi]
        _ = c j := hsum
    change |∑ i ∈ Finset.range n,
        c i * (if x ∈ f i then (1 : ℝ) else 0)| = _
    rw [hsum']
    simp [hx, hc]
  · have hsum : (∑ i ∈ Finset.range n,
        (if x ∈ f i then c i else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnot : x ∉ f i := by
        intro hxi
        exact hx (Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
      simp [hnot]
    have hsum' : (∑ i ∈ Finset.range n,
        c i * (if x ∈ f i then (1 : ℝ) else 0)) = 0 := by
      calc
        _ = ∑ i ∈ Finset.range n, (if x ∈ f i then c i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hxi : x ∈ f i <;> simp [hxi]
        _ = 0 := hsum
    change |∑ i ∈ Finset.range n,
        c i * (if x ∈ f i then (1 : ℝ) else 0)| = _
    rw [hsum']
    simp [hx]

theorem _root_.PParabolic.Analysis.Internal.LpDuality.coeFn_finset_sum {α ι : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} {μ : Measure α} (s : Finset ι) (g : ι → Lp ℝ p μ) :
    (∑ i ∈ s, g i : Lp ℝ p μ) =ᵐ[μ] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact Lp.coeFn_zero ℝ p μ
  | @insert i s his ih =>
      rw [Finset.sum_insert his]
      filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with x hadd hsum
      rw [hadd, Pi.add_apply, hsum, Finset.sum_insert his]

theorem _root_.PParabolic.Analysis.Internal.LpDuality.indicator_partial_eq_sum {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℕ → Set α) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (n : ℕ)
    (hS : MeasurableSet (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n)) :
    indicatorConstLp p hS (measure_ne_top μ _) (1 : ℝ) =
      ∑ i ∈ Finset.range n,
        indicatorConstLp p (hf i) (measure_ne_top μ (f i)) (1 : ℝ) := by
  classical
  have hmeas (k : ℕ) : MeasurableSet (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f k) := by
    simp only [PParabolic.Analysis.Internal.LpDuality.dualPartialSet]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i
  have hUnionSucc (k : ℕ) : PParabolic.Analysis.Internal.LpDuality.dualPartialSet f (k + 1) = PParabolic.Analysis.Internal.LpDuality.dualPartialSet f k ∪ f k := by
    ext x
    simp only [PParabolic.Analysis.Internal.LpDuality.dualPartialSet, Set.mem_union, Set.mem_iUnion, Finset.mem_range_succ_iff]
    constructor
    · rintro ⟨i, hi, hxi⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · left
        exact ⟨i, Finset.mem_range.mpr hlt, hxi⟩
      · right
        simpa [heq] using hxi
    · rintro (⟨i, hi, hxi⟩ | hxi)
      · exact ⟨i, Nat.le_of_lt (Finset.mem_range.mp hi), hxi⟩
      · exact ⟨k, le_rfl, hxi⟩
  have hdisj (k : ℕ) : Disjoint (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f k) (f k) := by
    rw [Set.disjoint_left]
    intro x hxS hxk
    rcases Set.mem_iUnion₂.mp (show x ∈ ⋃ i ∈ Finset.range k, f i from hxS) with
      ⟨i, hi, hxi⟩
    have hik : i ≠ k := by
      intro e
      subst i
      exact (Finset.mem_range.mp hi).false
    exact disjoint_left.mp (hd hik) hxi hxk
  revert hS
  induction n with
  | zero =>
      intro hS
      change indicatorConstLp p (hmeas 0) (measure_ne_top μ _) (1 : ℝ) = _
      have hI : indicatorConstLp p (hmeas 0) (measure_ne_top μ _) (1 : ℝ) =
          indicatorConstLp p MeasurableSet.empty (by simp) (1 : ℝ) := by
        apply (indicatorConstLp_inj (μ := μ) (hs := hmeas 0)
          (hsμ := measure_ne_top μ _) (ht := MeasurableSet.empty)
          (htμ := by simp) (hc := one_ne_zero)).2
        filter_upwards [] with x
        simp [PParabolic.Analysis.Internal.LpDuality.dualPartialSet]
      simpa using hI
  | succ n ih =>
      intro hS
      change indicatorConstLp p (hmeas (n + 1)) (measure_ne_top μ _) (1 : ℝ) = _
      have hI : indicatorConstLp p (hmeas (n + 1)) (measure_ne_top μ _) (1 : ℝ) =
          indicatorConstLp p ((hmeas n).union (hf n)) (by finiteness) (1 : ℝ) := by
        apply (indicatorConstLp_inj (μ := μ) (hs := hmeas (n + 1))
          (hsμ := measure_ne_top μ _) (ht := (hmeas n).union (hf n))
          (htμ := by finiteness) (hc := one_ne_zero)).2
        filter_upwards [] with x
        simp [hUnionSucc n]
      rw [hI, indicatorConstLp_disjoint_union (hmeas n) (hf n)
        (measure_ne_top μ (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n)) (measure_ne_top μ (f n)) (hdisj n) (1 : ℝ)]
      rw [ih (hmeas n), Finset.sum_range_succ]

private theorem symmDiff_dualPartialSet {α : Type*} {f : ℕ → Set α}
    (hd : Pairwise (Function.onFun Disjoint f)) (n : ℕ) :
    symmDiff (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) (⋃ i, f i) = ⋃ i ≥ n, f i := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_iUnion]
  constructor
  · rintro (⟨hxS, hxU⟩ | ⟨hxU, hxS⟩)
    · rcases Set.mem_iUnion₂.mp
        (show x ∈ ⋃ i ∈ Finset.range n, f i from hxS) with ⟨i, hi, hxi⟩
      exact False.elim (hxU ⟨i, hxi⟩)
    · rcases hxU with ⟨i, hxi⟩
      have hin : i ≥ n := by
        by_contra hnot
        have hin' : i < n := Nat.lt_of_not_ge hnot
        have hxPart : x ∈ PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n := by
          exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hin', hxi⟩
        exact hxS hxPart
      exact ⟨i, ⟨hin, hxi⟩⟩
  · rintro ⟨i, hin, hxi⟩
    right
    refine ⟨?_, ?_⟩
    · exact ⟨i, hxi⟩
    · intro hxPart
      rcases Set.mem_iUnion₂.mp (show x ∈ ⋃ j ∈ Finset.range n, f j from hxPart) with
        ⟨j, hj, hxj⟩
      have hjn : j < n := Finset.mem_range.mp hj
      have hji : j ≠ i := by
        intro e
        subst i
        exact (not_lt_of_ge hin) hjn
      exact disjoint_left.mp (hd hji) hxj hxi

theorem _root_.PParabolic.Analysis.Internal.LpDuality.tendsto_partial_indicatorConstLp {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    (f : ℕ → Set α) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    Tendsto (fun n : ℕ => indicatorConstLp p
      (show MeasurableSet (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) from by
        simp only [PParabolic.Analysis.Internal.LpDuality.dualPartialSet]
        exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i)
      (measure_ne_top μ (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n)) (1 : ℝ)) atTop
      (nhds (indicatorConstLp p (MeasurableSet.iUnion hf)
        (measure_ne_top μ (⋃ i, f i)) (1 : ℝ))) := by
  let U : Set α := ⋃ i, f i
  have hU : MeasurableSet U := MeasurableSet.iUnion hf
  have hpartialMeas (n : ℕ) : MeasurableSet (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) := by
    simp only [PParabolic.Analysis.Internal.LpDuality.dualPartialSet]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i
  have htail := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
    (μ := μ) (fun i => (hf i).nullMeasurableSet) hd
  have hsymmTendsto : Tendsto
      (fun n : ℕ => μ (symmDiff (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) U)) atTop (nhds 0) := by
    apply Filter.Tendsto.congr (fun n => ?_) htail
    rw [Wiener.LpDuality.symmDiff_dualPartialSet hd n]
    simp only [Function.comp_apply]
  have hconv := tendsto_indicatorConstLp_set (p := p) (μ := μ)
    (t := PParabolic.Analysis.Internal.LpDuality.dualPartialSet f) (ht := hpartialMeas)
    (hμt := fun n => measure_ne_top μ (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n))
    (s := U) (hs := hU) (hμs := measure_ne_top μ U) (c := (1 : ℝ)) hpTop
    hsymmTendsto
  simpa [U, hpartialMeas] using hconv

theorem _root_.PParabolic.Analysis.Internal.LpDuality.measurableSet_dualPartialSet {α : Type*} [MeasurableSpace α]
    {f : ℕ → Set α} (hf : ∀ i, MeasurableSet (f i)) (n : ℕ) :
    MeasurableSet (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) := by
  simp only [PParabolic.Analysis.Internal.LpDuality.dualPartialSet]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i


end Wiener.LpDuality
