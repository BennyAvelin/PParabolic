/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Sufficiency.Selection
public import PParabolic.Coefficient.Wiener.Condensers.IntrinsicCapacityData
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
import PParabolic.Analysis.Series.DyadicTail
import PParabolic.Boundary.Coefficient.Selection.Adapters
import PParabolic.Boundary.Selection.LargestIncrement
import PParabolic.Coefficient.Foundations.WienerSeries

/-! Sparse selection in `lem:selection` and the cutoff in `s:singular-locality`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace PParabolic.Coefficient.Internal

/-- The dyadic sequence in `lem:selection` has a fixed geometric ratio. -/
private theorem dyadic_eq_pow (d : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℝ) / d) = ((2 : ℝ) ^ (-1 / d)) ^ j := by
  simpa only [Nat.mul_one, Nat.cast_one] using Analysis.Internal.Selection.dyadic_term d 1 j

/-- Both advance spacing requirements in `lem:selection` hold from a positive threshold onward. -/
theorem exists_selectionSpacing (p : Exponent) (hp₂ : p.val ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ m : ℕ, 0 < m ∧ ∀ m' ≥ m, SelectionSpacing p.val Λ m' := by
  let d : ℝ := |p.val - 2|
  let z : ℝ := (2 : ℝ) ^ (-1 / d)
  let C : ℝ := Λ ^ (p.val / d)
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hp₂)
  have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hz₁ : z < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hd)
  have hC : 0 < C := Real.rpow_pos_of_pos (zero_lt_one.trans hΛ) _
  have hden : 0 < 1 - z := sub_pos.mpr hz₁
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (Λ ^ p.val) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz₁).eventually_lt_const (div_pos hden hC))
  refine ⟨m₁ + m₂ + 1, by omega, fun m' hm' => ?_⟩
  unfold SelectionSpacing
  constructor
  · rw [Real.rpow_natCast]
    exact hm₁.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have hsum : (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m' : ℕ) : ℝ) / d)) = (1 - z)⁻¹ * z ^ m' := by
      calc
        _ = ∑' ℓ : ℕ, z ^ (ℓ + m') := tsum_congr fun ℓ => dyadic_eq_pow d (ℓ + m')
        _ = _ := by simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hz.le hz₁]
    change C * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m' : ℕ) : ℝ) / d)) ≤ 1
    rw [hsum, mul_left_comm, ← div_eq_inv_mul, mul_comm C, div_le_one hden]
    exact ((lt_div_iff₀ hC).mp (hm₂ m' (by omega))).le

set_option linter.unusedVariables false in
/-- The greedy removal in `lem:selection` produces a run whose removed blocks partition the trials.
The partition construction applies to the prescribed removal rule without using the clock. -/
theorem exists_greedyTrialRun (p : Exponent) (hp₂ : p.val ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ)
    (m : ℕ) (hm : 0 < m) (a : ℝ) (I : Finset ℕ) (q r : ℕ → ℝ)
    (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a) (hr : ∀ j ∈ I, 0 < r j)
    (hclock : ∀ j ∈ I, q j ^ (2 - p.val) * r j ^ p.val = intrinsicTime j) :
    ∃ (N : ℕ) (pick : Fin N → ℕ) (R : ℕ → Finset ℕ),
      IsGreedyTrialRun p.val Λ m I q r N pick R ∧
        ∀ i ∈ I, ∃! k : Fin N, i ∈ R k.val ∧ RemovesTrial p.val Λ m r (pick k) i := by
  classical
  let D := RemovesTrial p.val Λ m r
  have hself (j : ℕ) : D j j := by
    change (j < j + m ∧ j < j + m) ∨ _
    exact Or.inl ⟨by omega, by omega⟩
  -- The subset invariant lets us exclude every later stage for a trial removed first.
  have existsRun (F : Finset ℕ) :
      ∃ (N : ℕ) (pick : Fin N → ℕ) (R : ℕ → Finset ℕ),
        IsGreedyTrialRun p.val Λ m F q r N pick R ∧ (∀ k : Fin N, R k.val ⊆ F) ∧
          ∀ i ∈ F, ∃! k : Fin N, i ∈ R k.val ∧ D (pick k) i := by
    revert F
    apply Finset.strongInduction
    intro F ih
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image F q hF
      let remaining := F.filter fun i => ¬ D j i
      have hproper : remaining ⊂ F :=
        Finset.filter_ssubset.mpr ⟨j, hj, fun h => h (hself j)⟩
      obtain ⟨N, f, S, ⟨hstart, hend, hstep⟩, hsub, hpartition⟩ := ih remaining hproper
      let pick : Fin (N + 1) → ℕ := Fin.cases j f
      let R : ℕ → Finset ℕ := fun k => Nat.casesOn k F S
      refine ⟨N + 1, pick, R, ?_, ?_, ?_⟩
      · refine ⟨rfl, hend, ?_⟩
        intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · refine ⟨hj, hmax, fun i => ?_⟩
          change i ∈ S 0 ↔ i ∈ F ∧ ¬ D j i
          rw [hstart]
          exact Finset.mem_filter
        · simpa only [pick, Fin.cases_succ, Fin.val_succ] using hstep k
      · intro k
        refine Fin.cases Finset.Subset.rfl (fun k => ?_) k
        exact (hsub k).trans hproper.subset
      · intro i hi
        by_cases hremove : D j i
        · refine ⟨0, ⟨hi, hremove⟩, ?_⟩
          intro k
          refine Fin.cases (fun _ => rfl) (fun k hk => ?_) k
          exact ((Finset.mem_filter.mp (hsub k hk.1)).2 hremove).elim
        · have hi' : i ∈ remaining := Finset.mem_filter.mpr ⟨hi, hremove⟩
          obtain ⟨k, hk, huniq⟩ := hpartition i hi'
          refine ⟨k.succ, ?_, ?_⟩
          · simpa only [pick, Fin.cases_succ, Fin.val_succ] using hk
          · intro l
            refine Fin.cases (fun hl => (hremove hl.2).elim) (fun l hl => ?_) l
            apply congrArg Fin.succ
            apply huniq l
            simpa only [pick, Fin.cases_succ, Fin.val_succ] using hl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      exact ⟨0, Fin.elim0, fun _ => ∅, ⟨rfl, rfl, fun k => k.elim0⟩, fun k => k.elim0,
        fun i hi => (Finset.notMem_empty i hi).elim⟩
  obtain ⟨N, pick, R, hrun, _, hpartition⟩ := existsRun I
  exact ⟨N, pick, R, hrun, hpartition⟩

/-- In `lem:selection`, the remaining trials decrease through the last stage of the run. -/
private theorem greedy_remainders_subset {p Λ : ℝ} {m : ℕ} {I : Finset ℕ}
    {q r : ℕ → ℝ} {N : ℕ} {pick : Fin N → ℕ} {R : ℕ → Finset ℕ}
    (hrun : IsGreedyTrialRun p Λ m I q r N pick R) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) :
    R t ⊆ R s := by
  revert ht
  induction t, hst using Nat.le_induction with
  | base => exact fun _ => Finset.Subset.rfl
  | succ t _ ih =>
    intro ht
    have hstep := (hrun.2.2 ⟨t, by omega⟩).2.2
    exact fun _ hi => ih (by omega) ((hstep _).mp hi).1

set_option linter.unusedVariables false in
/-- For `eq:selection-nesting`, sorting the choices gives separated indices and nested radii. -/
theorem selectionNesting (p : Exponent) (hp₂ : p.val ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ) (m₀ : ℕ) :
    ∃ M : ℕ, 0 < M ∧ m₀ ≤ M ∧ ∀ (m : ℕ), M ≤ m →
      ∀ (a : ℝ) (I : Finset ℕ) (q r : ℕ → ℝ)
        (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a) (hr : ∀ j ∈ I, 0 < r j)
        (hclock : ∀ j ∈ I, q j ^ (2 - p.val) * r j ^ p.val = intrinsicTime j),
      ∀ (N : ℕ) (pick : Fin N → ℕ) (R : ℕ → Finset ℕ),
        IsGreedyTrialRun p.val Λ m I q r N pick R →
        ∃ indices : Fin N → ℕ, StrictMono indices ∧
          Finset.univ.image indices = Finset.univ.image pick ∧
          (∀ u v : Fin N, v.val = u.val + 1 →
            m ≤ indices v - indices u ∧ r (indices v) ≤ Λ⁻¹ * r (indices u)) := by
  classical
  obtain ⟨mBase, hmBase, hspacing⟩ := exists_selectionSpacing p hp₂ Λ hΛ
  refine ⟨max m₀ mBase, hmBase.trans_le (le_max_right _ _), le_max_left _ _, ?_⟩
  intro m hm a I q r hq hr hclock N pick R hrun
  have hmBase' := (le_max_right m₀ mBase).trans hm
  have hmpos := hmBase.trans_le hmBase'
  have hspace := (hspacing m hmBase').1
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  have hpick_mem (k : Fin N) : pick k ∈ I := by
    rw [← hrun.1]
    exact greedy_remainders_subset hrun (Nat.zero_le _) k.isLt.le (hrun.2.2 k).1
  have hclock' (i : ℕ) (hi : i ∈ I) : q i ^ (2 - p.val) * r i ^ p.val = (2 : ℝ) ^ (-(i : ℝ)) :=
    (hclock i hi).trans (intrinsicTime_eq_rpow i)
  have hsurvives (s t : Fin N) (hst : s < t) :
      pick t ∈ R s.val ∧ ¬ RemovesTrial p.val Λ m r (pick s) (pick t) := by
    have hmem : pick t ∈ R (s.val + 1) :=
      greedy_remainders_subset hrun (Nat.succ_le_of_lt hst) t.isLt.le (hrun.2.2 t).1
    exact ((hrun.2.2 s).2.2 _).mp hmem
  have hdistinct (s t : Fin N) (hst : s < t) : pick s ≠ pick t := by
    intro heq
    apply (hsurvives s t hst).2
    rw [← heq]
    exact Or.inl ⟨by omega, by omega⟩
  have hinj : Function.Injective pick := by
    intro s t heq
    exact le_antisymm (le_of_not_gt fun h => hdistinct t s h heq.symm)
      (le_of_not_gt fun h => hdistinct s t h heq)
  have hpair (s t : Fin N) (hst : pick s < pick t) :
      m ≤ pick t - pick s ∧ r (pick t) ≤ Λ⁻¹ * r (pick s) := by
    have hsI := hpick_mem s
    have htI := hpick_mem t
    have hne : s ≠ t := fun h => hst.ne (congrArg pick h)
    rcases lt_or_gt_of_ne hne with hst' | hts'
    · obtain ⟨htR, hkeep⟩ := hsurvives s t hst'
      have hgap : pick s + m ≤ pick t :=
        le_of_not_gt fun h => hkeep (Or.inl ⟨h, by omega⟩)
      refine ⟨by omega, ?_⟩
      rcases lt_or_gt_of_ne hp₂ with hp | hp
      · rw [← div_eq_inv_mul]
        exact le_of_not_gt fun h => hkeep (Or.inr (Or.inr ⟨hp, hst, h⟩))
      · exact Analysis.Internal.Selection.degenerate_later_radius p.val Λ
          (q (pick t)) (q (pick s)) (r (pick t)) (r (pick s)) (pick t) (pick s) m hp hΛpos
          (hq _ htI).1 (hq _ hsI).1 (hr _ htI) (hr _ hsI) hgap
          ((hrun.2.2 s).2.1 _ htR) hspace (hclock' _ htI) (hclock' _ hsI)
    · obtain ⟨hsR, hkeep⟩ := hsurvives t s hts'
      have hgap : pick s + m ≤ pick t :=
        le_of_not_gt fun h => hkeep (Or.inl ⟨by omega, h⟩)
      refine ⟨by omega, ?_⟩
      rcases lt_or_gt_of_ne hp₂ with hp | hp
      · exact Analysis.Internal.Selection.singular_earlier_radius p.val Λ
          (q (pick s)) (q (pick t)) (r (pick s)) (r (pick t)) (pick s) (pick t) m p.one_lt hp hΛpos
          (hq _ hsI).1 (hq _ htI).1 (hr _ hsI) (hr _ htI) hgap
          ((hrun.2.2 t).2.1 _ hsR) hspace (hclock' _ hsI) (hclock' _ htI)
      · exact (le_inv_mul_iff₀ hΛpos).2
          (le_of_not_gt fun h => hkeep (Or.inr (Or.inl ⟨hp, hst, h⟩)))
  let S := Finset.univ.image pick
  have hcard : S.card = N := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let indices := S.orderEmbOfFin hcard
  refine ⟨indices, indices.strictMono, S.image_orderEmbOfFin_univ hcard, ?_⟩
  intro u v huv
  have huv' : u < v := by omega
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard u)
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard v)
  have hst : pick s < pick t := by
    rw [hs, ht]
    exact indices.strictMono huv'
  rw [← hs, ← ht]
  exact hpair s t hst

open scoped Classical in
set_option linter.unusedVariables false in
/-- In `lem:selection`, the near and far removals have a combined charge of at most `2 * m * q j`. -/
theorem removedIncrementBounds (p : Exponent) (hp₂ : p.val ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ) (m₀ : ℕ) :
    ∃ M : ℕ, 0 < M ∧ m₀ ≤ M ∧ ∀ (m : ℕ), M ≤ m →
      ∀ (a : ℝ) (I : Finset ℕ) (q r : ℕ → ℝ)
        (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a) (hr : ∀ j ∈ I, 0 < r j)
        (hclock : ∀ j ∈ I, q j ^ (2 - p.val) * r j ^ p.val = intrinsicTime j),
      ∀ (N : ℕ) (pick : Fin N → ℕ) (R : ℕ → Finset ℕ),
        IsGreedyTrialRun p.val Λ m I q r N pick R → ∀ k : Fin N,
          let j := pick k
          let near : ℕ → Prop := fun i => i < j + m ∧ j < i + m
          let block := (R k.val).filter (fun i => RemovesTrial p.val Λ m r j i)
          (∑ i ∈ block.filter near, q i) ≤ (2 * (m : ℝ) - 1) * q j ∧
          (∀ i ∈ block, ¬ near i →
            q i ≤ Λ ^ (p.val / |p.val - 2|) * (2 : ℝ) ^ (-|(i : ℝ) - j| / |p.val - 2|) * q j) ∧
          (∑ i ∈ block.filter (fun i => ¬ near i), q i) ≤ q j ∧
          (∑ i ∈ block, q i) ≤ 2 * (m : ℝ) * q j := by
  obtain ⟨mBase, hmBase, hspacing⟩ := exists_selectionSpacing p hp₂ Λ hΛ
  refine ⟨max m₀ mBase, hmBase.trans_le (le_max_right _ _), le_max_left _ _, ?_⟩
  intro m hm a I q r hq hr hclock N pick R hrun k j near block
  have hmBase' := (le_max_right m₀ mBase).trans hm
  have hmpos := hmBase.trans_le hmBase'
  have htail := (hspacing m hmBase').2
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  have hsub : R k.val ⊆ I := by
    rw [← hrun.1]
    exact greedy_remainders_subset hrun (Nat.zero_le _) k.isLt.le
  have hjI : j ∈ I := hsub (hrun.2.2 k).1
  have hqj := (hq j hjI).1
  have hclock' (i : ℕ) (hi : i ∈ I) : q i ^ (2 - p.val) * r i ^ p.val = (2 : ℝ) ^ (-(i : ℝ)) :=
    (hclock i hi).trans (intrinsicTime_eq_rpow i)
  have hnear : (∑ i ∈ block.filter near, q i) ≤ (2 * (m : ℝ) - 1) * q j :=
    Boundary.Internal.Selection.near_index_sum_le (block.filter near) q j m hmpos (q j)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i hi => (hrun.2.2 k).2.1 i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
      hqj.le
  let far := block.filter (fun i => ¬ near i)
  let distance (i : ℕ) := (i - j) + (j - i)
  let d : ℝ := |p.val - 2|
  let C : ℝ := Λ ^ (p.val / d)
  have hside (i : ℕ) (hi : i ∈ far) :
      (2 < p.val ∧ i < j ∧ r i < Λ * r j) ∨ (p.val < 2 ∧ j < i ∧ r j / Λ < r i) := by
    obtain ⟨hib, hni⟩ := Finset.mem_filter.mp hi
    have hremove := (Finset.mem_filter.mp hib).2
    unfold RemovesTrial at hremove
    exact hremove.resolve_left hni
  have hgap (i : ℕ) (hi : i ∈ far) : m ≤ distance i := by
    have hni : ¬ (i < j + m ∧ j < i + m) := (Finset.mem_filter.mp hi).2
    dsimp only [distance]
    omega
  have hinj : Set.InjOn distance (↑far : Set ℕ) := by
    intro i hi l hl hil
    dsimp only [distance] at hil
    rcases hside i hi with ⟨hp, hij, _⟩ | ⟨hp, hji, _⟩
    · have hlj := ((hside l hl).resolve_right (fun h => (not_lt_of_ge hp.le) h.1)).2.1
      omega
    · have hjl := ((hside l hl).resolve_left (fun h => (not_lt_of_ge hp.le) h.1)).2.1
      omega
  have hweight (i : ℕ) (hi : i ∈ far) : q i ≤ C * (2 : ℝ) ^ (-(distance i : ℝ) / d) * q j := by
    have hiI : i ∈ I := hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    rcases hside i hi with ⟨hp, hij, hrad⟩ | ⟨hp, hji, hrad⟩
    · have hd : d = p.val - 2 := abs_of_pos (sub_pos.mpr hp)
      have hdist : distance i = j - i := by dsimp only [distance]; omega
      simpa only [C, hd, hdist] using
        (Analysis.Internal.Selection.degenerate_assignment_weight p.val Λ (q i) (q j) (r i) (r j)
          i j hp hΛpos (hq i hiI).1 hqj (hr i hiI) (hr j hjI) hij (hclock' i hiI) (hclock' j hjI) hrad).le
    · have hd : d = 2 - p.val := by
        dsimp only [d]
        rw [abs_of_neg (sub_neg.mpr hp), neg_sub]
      have hdist : distance i = i - j := by dsimp only [distance]; omega
      rw [div_eq_inv_mul] at hrad
      simpa only [C, hd, hdist] using
        (Analysis.Internal.Selection.singular_assignment_weight p.val Λ (q i) (q j) (r i) (r j)
          i j p.one_lt hp hΛpos (hq i hiI).1 hqj (hr i hiI) (hr j hjI) hji
          (hclock' i hiI) (hclock' j hjI) hrad).le
  have hfar : (∑ i ∈ far, q i) ≤ q j := by
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hp₂)
    calc
      (∑ i ∈ far, q i) ≤ C * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / d)) * q j :=
        Analysis.Internal.Selection.distance_tail_majorant far distance m hmpos hgap hinj q d C (q j)
          hd (Real.rpow_nonneg hΛpos.le _) hqj.le hweight
      _ ≤ q j := by simpa only [one_mul] using mul_le_mul_of_nonneg_right htail hqj.le
  refine ⟨hnear, ?_, hfar, ?_⟩
  · intro i hi hni
    have hdist : (distance i : ℝ) = |(i : ℝ) - j| := by
      rcases le_total i j with hij | hji
      · have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
        rw [show distance i = j - i by dsimp only [distance]; omega, Nat.cast_sub hij,
          abs_of_nonpos (sub_nonpos.mpr hij'), neg_sub]
      · have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
        rw [show distance i = i - j by dsimp only [distance]; omega, Nat.cast_sub hji,
          abs_of_nonneg (sub_nonneg.mpr hji')]
    simpa only [hdist] using hweight i (Finset.mem_filter.mpr ⟨hi, hni⟩)
  · calc
      (∑ i ∈ block, q i) = (∑ i ∈ block.filter near, q i) + ∑ i ∈ far, q i :=
        (Finset.sum_filter_add_sum_filter_not block near q).symm
      _ ≤ (2 * (m : ℝ) - 1) * q j + q j := add_le_add hnear hfar
      _ = 2 * (m : ℝ) * q j := by rw [sub_mul, one_mul, sub_add_cancel]

set_option linter.unusedVariables false in
/-- In `eq:selection-gain`, summing the removed blocks gives the gain for the sorted choices. -/
theorem selectionGain (p : Exponent) (hp₂ : p.val ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ) (m₀ : ℕ) :
    ∃ M : ℕ, 0 < M ∧ m₀ ≤ M ∧ ∀ (m : ℕ), M ≤ m →
      ∀ (a : ℝ) (I : Finset ℕ) (q r : ℕ → ℝ)
        (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a) (hr : ∀ j ∈ I, 0 < r j)
        (hclock : ∀ j ∈ I, q j ^ (2 - p.val) * r j ^ p.val = intrinsicTime j),
      ∀ (N : ℕ) (pick : Fin N → ℕ) (R : ℕ → Finset ℕ),
        IsGreedyTrialRun p.val Λ m I q r N pick R → ∀ indices : Fin N → ℕ,
          StrictMono indices → Finset.univ.image indices = Finset.univ.image pick →
          (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ k : Fin N, q (indices k) := by
  classical
  obtain ⟨M, hM, hm₀, hbounds⟩ := removedIncrementBounds p hp₂ Λ hΛ m₀
  refine ⟨M, hM, hm₀, ?_⟩
  intro m hm a I q r hq hr hclock N pick R hrun indices hmono himage
  let remainingSum (k : ℕ) := ∑ i ∈ R k, q i
  let removed (k : Fin N) := (R k.val).filter (fun i => RemovesTrial p.val Λ m r (pick k) i)
  have hsplit (k : Fin N) :
      (∑ i ∈ removed k, q i) = remainingSum k.val - remainingSum (k.val + 1) := by
    have hnext : (R k.val).filter (fun i => ¬ RemovesTrial p.val Λ m r (pick k) i) =
        R (k.val + 1) := by
      ext i
      exact Finset.mem_filter.trans ((hrun.2.2 k).2.2 i).symm
    have hsum := Finset.sum_filter_add_sum_filter_not (R k.val)
      (fun i => RemovesTrial p.val Λ m r (pick k) i) q
    rw [hnext] at hsum
    exact eq_sub_of_add_eq hsum
  have htotal : (∑ k : Fin N, ∑ i ∈ removed k, q i) = ∑ i ∈ I, q i := by
    simp_rw [hsplit]
    rw [Fin.sum_univ_eq_sum_range (fun k => remainingSum k - remainingSum (k + 1)) N,
      Finset.sum_range_sub']
    simp only [remainingSum, hrun.1, hrun.2.1, Finset.sum_empty, sub_zero]
  have hpickInj : Set.InjOn pick (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) := by
    apply Finset.card_image_iff.mp
    rw [← himage, Finset.card_image_of_injective _ hmono.injective]
  have hselected : (∑ k : Fin N, q (pick k)) = ∑ k : Fin N, q (indices k) := by
    rw [← Finset.sum_image (f := q) hpickInj, ← himage, Finset.sum_image hmono.injective.injOn]
  have hle : (∑ j ∈ I, q j) ≤ 2 * (m : ℝ) * (∑ k : Fin N, q (indices k)) := by
    rw [← htotal, ← hselected, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (hbounds m hm a I q r hq hr hclock N pick R hrun k).2.2.2
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hM.trans_le hm
  rw [one_div, ← div_eq_inv_mul]
  apply (div_le_iff₀ (mul_pos (by norm_num) hmpos)).2
  rw [mul_comm]
  exact hle

set_option linter.unusedVariables false in
/-- In `lem:selection`, the same sorted choices satisfy nesting and retain the required increment. -/
theorem exists_sparseSelection (p : Exponent) (hp₂ : p.val ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ)
    (m₀ : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ ∀ (a : ℝ) (I : Finset ℕ) (q r : ℕ → ℝ)
      (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a) (hr : ∀ j ∈ I, 0 < r j)
      (hclock : ∀ j ∈ I, q j ^ (2 - p.val) * r j ^ p.val = intrinsicTime j),
      ∃ (N : ℕ) (indices : Fin N → ℕ), StrictMono indices ∧ (∀ k, indices k ∈ I) ∧
        (∀ u v : Fin N, v.val = u.val + 1 →
          m ≤ indices v - indices u ∧ r (indices v) ≤ Λ⁻¹ * r (indices u)) ∧
        (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ k : Fin N, q (indices k) := by
  obtain ⟨mBase, hmBase, _⟩ := exists_selectionSpacing p hp₂ Λ hΛ
  obtain ⟨mNest, _, hmNest, hnest⟩ := selectionNesting p hp₂ Λ hΛ (max m₀ mBase)
  obtain ⟨m, _, hm, hgain⟩ := selectionGain p hp₂ Λ hΛ mNest
  have hbase := hmNest.trans hm
  have hmpos := hmBase.trans_le ((le_max_right m₀ mBase).trans hbase)
  refine ⟨m, hmpos, (le_max_left m₀ mBase).trans hbase, ?_⟩
  intro a I q r hq hr hclock
  obtain ⟨N, pick, R, hrun, _⟩ := exists_greedyTrialRun p hp₂ Λ hΛ m hmpos a I q r hq hr hclock
  obtain ⟨indices, hmono, himage, hconsecutive⟩ := hnest m hm a I q r hq hr hclock N pick R hrun
  refine ⟨N, indices, hmono, ?_, hconsecutive,
    hgain m le_rfl a I q r hq hr hclock N pick R hrun indices hmono himage⟩
  intro k
  have hk := Finset.mem_image_of_mem indices (Finset.mem_univ k)
  rw [himage] at hk
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hk
  rw [← hl, ← hrun.1]
  exact greedy_remainders_subset hrun (Nat.zero_le _) l.isLt.le (hrun.2.2 l).1

/-- For `s:singular-locality`, the increments with radii at least a fixed `R` have finite sum. -/
theorem singularDiscardLargeRadii (p : Exponent) (hp₂ : p.val < 2) (R : ℝ) (hR : 0 < R)
    (q : {j : ℕ // 0 < j} → ℝ) (hq : ∀ j, 0 < q j) :
    (∀ j, R ≤ intrinsicRadius p j.val (q j) (hq j) →
      q j ≤ (intrinsicTime j.val / R ^ p.val) ^ (1 / (2 - p.val))) ∧
      Summable (fun j => if R ≤ intrinsicRadius p j.val (q j) (hq j) then q j else 0) := by
  let d : ℝ := 2 - p.val
  have hd : 0 < d := sub_pos.mpr hp₂
  have hbound (j : {j : ℕ // 0 < j}) (hj : R ≤ intrinsicRadius p j.val (q j) (hq j)) :
      q j ≤ (intrinsicTime j.val / R ^ p.val) ^ (1 / d) := by
    obtain ⟨_, _, hclock⟩ := Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val (q j) (hq j)
    have hpow : q j ^ d ≤ intrinsicTime j.val / R ^ p.val := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).2
      rw [← hclock]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hj p.pos.le)
        (Real.rpow_nonneg (hq j).le _)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (hq j).le d) hpow (one_div_pos.mpr hd).le
    rwa [← Real.rpow_mul (hq j).le, mul_one_div_cancel hd.ne', Real.rpow_one] at h
  refine ⟨hbound, ?_⟩
  have hseries : Summable (fun j : ℕ => (intrinsicTime j / R ^ p.val) ^ (1 / d)) := by
    let z : ℝ := (2 : ℝ) ^ (-1 / d)
    have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
    have hz₁ : z < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hd)
    have hterm (j : ℕ) : (intrinsicTime j / R ^ p.val) ^ (1 / d) = z ^ j / (R ^ p.val) ^ (1 / d) := by
      rw [intrinsicTime_eq_rpow, Real.div_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hR.le _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div, dyadic_eq_pow]
    simp only [hterm]
    exact (summable_geometric_of_lt_one hz.le hz₁).div_const _
  apply Summable.of_nonneg_of_le _ _ (hseries.comp_injective Subtype.val_injective)
  · intro j
    by_cases hj : R ≤ intrinsicRadius p j.val (q j) (hq j)
    · simpa only [if_pos hj] using (hq j).le
    · rw [if_neg hj]
  · intro j
    by_cases hj : R ≤ intrinsicRadius p j.val (q j) (hq j)
    · rw [if_pos hj]
      exact hbound j hj
    · rw [if_neg hj]
      have hs := (Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val (q j) (hq j)).1
      exact Real.rpow_nonneg (div_nonneg hs.le (Real.rpow_nonneg hR.le _)) _

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- The selected gap and radius factor give the strict degenerate fit in `eq:condenser-nesting`. -/
theorem condenserNesting (p : Exponent) (hp₂ : 2 < p.val)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 < a)
    (i j : {j : ℕ // 0 < j}) (qi qj : ℝ) (hi : 0 < qi ∧ qi ≤ a) (hj : 0 < qj ∧ qj ≤ a)
    (hm : 3 ≤ j.val - i.val)
    (hr : intrinsicRadius p j.val qj hj.1 ≤ (16 : ℝ)⁻¹ * intrinsicRadius p i.val qi hi.1) :
    closure (PParabolic.Coefficient.cylinder
      (PParabolic.Coefficient.CapacityDatum.ofBall
        (intrinsicCapacityData p Θ hΘ L hL a ha j qj hj.1 hj.2)).toReferenceCylinder) ⊆
      euclideanBall (L * intrinsicRadius p i.val qi hi.1) ×ˢ
        Ioo (-intrinsicTime i.val) (intrinsicTime i.val / 2) := by
  have hLpos : 0 < L := by linarith
  have hri := (Equation.Internal.Sufficiency.intrinsic_radius_identity p i.val qi hi.1).2.1
  have hsp : 8 * L * intrinsicRadius p j.val qj hj.1 < L * intrinsicRadius p i.val qi hi.1 := by
    calc
      _ ≤ 8 * L * ((16 : ℝ)⁻¹ * intrinsicRadius p i.val qi hi.1) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (L * intrinsicRadius p i.val qi hi.1) / 2 := by ring
      _ < _ := half_lt_self (mul_pos hLpos hri)
  have hfit := closure_intrinsicCylinder_subset_receiver (n := n) L L 1 (1 / 2)
    _ _ hsp (by decide : 0 < 3) hm (by norm_num) (by norm_num)
  change closure (euclideanBall (8 * L * intrinsicRadius p j.val qj hj.1) ×ˢ
    Ioo (-5 * intrinsicTime j.val) (intrinsicTime j.val)) ⊆ _
  simpa only [neg_one_mul, div_eq_mul_inv, one_mul, mul_comm ((2 : ℝ)⁻¹)] using hfit

/-- The dyadic times in `s:singular-locality` tend to zero. -/
private theorem tendsto_intrinsic_time_zero : Tendsto intrinsicTime atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- At fixed height the degenerate radii of `s:singular-locality` become uniformly small. -/
private theorem eventually_degenerate_radius_lt (p : Exponent) (hp : 2 < p.val)
    (a R : ℝ) (hR : 0 < R) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hfa : ∀ j, f j ≤ a) :
    ∀ᶠ j in atTop, (f j ^ (p.val - 2) * intrinsicTime j) ^ (1 / p.val) < R := by
  have hlim : Tendsto (fun j => a ^ (p.val - 2) * intrinsicTime j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_intrinsic_time_zero.const_mul (a ^ (p.val - 2))
  have hpow : Tendsto (fun j => (a ^ (p.val - 2) * intrinsicTime j) ^ (1 / p.val)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr p.pos).ne'] using
      (Real.continuousAt_rpow_const 0 (1 / p.val) (Or.inr (one_div_pos.mpr p.pos).le)).tendsto.comp hlim
  filter_upwards [hpow.eventually_lt_const hR] with j hj
  apply lt_of_le_of_lt _ hj
  have hs : 0 ≤ intrinsicTime j := by unfold intrinsicTime; positivity
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hf j) _) hs)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf j) (hfa j) (sub_nonneg.mpr hp.le)) hs)
    (one_div_pos.mpr p.pos).le

/-- In `s:singular-locality`, the total increment at radii at least the cutoff is finite. -/
private theorem summable_large_intrinsic_trials (p : Exponent) (hp : p.val < 2 ∨ 2 < p.val)
    (a R : ℝ) (hR : 0 < R) (q : {j : ℕ // 0 < j} → ℝ)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hfa : ∀ j, f j ≤ a)
    (hfq : ∀ j : {j : ℕ // 0 < j}, f j.val = q j) :
    Summable (fun j => if R ≤ (f j ^ (p.val - 2) * intrinsicTime j) ^ (1 / p.val)
      then f j else 0) := by
  classical
  rcases hp with hp | hp
  · let Q : {j : ℕ // 0 < j} → ℝ := fun j => if 0 < q j then q j else 1
    have hQ (j) : 0 < Q j := by
      dsimp only [Q]
      split_ifs with h
      · exact h
      · exact one_pos
    have hsum := (singularDiscardLargeRadii p hp R hR Q hQ).2
    let next : ℕ → {j : ℕ // 0 < j} := fun k => ⟨k + 1, Nat.succ_pos k⟩
    have hnext : Function.Injective next := fun _ _ h => Nat.add_right_cancel (congrArg Subtype.val h)
    apply (summable_nat_add_iff 1).1
    refine Summable.of_nonneg_of_le ?_ ?_ (hsum.comp_injective hnext)
    · intro k
      split_ifs
      · exact hf _
      · exact le_rfl
    intro k
    let j : {j : ℕ // 0 < j} := ⟨k + 1, Nat.succ_pos k⟩
    change (if R ≤ (f j.val ^ (p.val - 2) * intrinsicTime j.val) ^ (1 / p.val) then f j.val else 0) ≤
      if R ≤ intrinsicRadius p j.val (Q j) (hQ j) then Q j else 0
    rw [hfq j]
    by_cases h : 0 < q j
    · simp only [intrinsicRadius, Q, if_pos h, le_refl]
    · have hzero : q j = 0 := (not_lt.mp h).antisymm (hfq j ▸ hf j.val)
      rw [hzero]
      split_ifs <;> first | exact (hQ j).le | exact le_rfl
  · obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_degenerate_radius_lt p hp a R hR f hf hfa)
    refine summable_of_ne_finset_zero (s := Finset.range J) fun j hj => ?_
    rw [if_neg (not_le.mpr (hJ j (by simpa only [Finset.mem_range, not_lt] using hj)))]

/-- Removing early, zero, and large-radius trials preserves the unbounded sums in `s:singular-locality`. -/
private theorem exists_large_local_trial_family (f r : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hdiv : Tendsto (fun N => ∑ j ∈ Finset.range N, f j) atTop atTop)
    (J : ℕ) (R S : ℝ) (hcut : Summable (fun j => if R ≤ r j then f j else 0)) :
    ∃ I : Finset ℕ, (∀ j ∈ I, J ≤ j ∧ 0 < f j ∧ r j < R) ∧ S < ∑ j ∈ I, f j := by
  classical
  let early : ℕ → ℝ := fun j => if j < J then f j else 0
  let large : ℕ → ℝ := fun j => if R ≤ r j then f j else 0
  let keep : ℕ → Prop := fun j => J ≤ j ∧ 0 < f j ∧ r j < R
  let lost : ℕ → ℝ := fun j => if keep j then 0 else f j
  have hearly : Summable early :=
    summable_of_ne_finset_zero (s := Finset.range J) fun j hj => if_neg (by simpa using hj)
  have hlost : Summable lost := by
    apply Summable.of_nonneg_of_le _ _ (hearly.add hcut)
    · intro j
      dsimp only [lost]
      split_ifs <;> first | exact hf j | exact le_rfl
    · intro j
      change lost j ≤ early j + large j
      have he : 0 ≤ early j := by dsimp only [early]; split_ifs <;> first | exact hf j | exact le_rfl
      have hl : 0 ≤ large j := by dsimp only [large]; split_ifs <;> first | exact hf j | exact le_rfl
      by_cases h : keep j
      · simpa only [lost, if_pos h] using add_nonneg he hl
      rw [show lost j = f j from if_neg h]
      by_cases hj : j < J
      · simpa only [early, if_pos hj] using le_add_of_nonneg_right (a := f j) hl
      by_cases hr : R ≤ r j
      · simpa only [large, if_pos hr] using le_add_of_nonneg_left (a := f j) he
      have hz : f j = 0 := (not_lt.mp (fun hpos => h ⟨Nat.le_of_not_gt hj, hpos, lt_of_not_ge hr⟩)).antisymm (hf j)
      rw [hz]
      exact add_nonneg he hl
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop (S + ∑' j, lost j)).exists
  let I := (Finset.range N).filter keep
  have hdecomp : (∑ j ∈ Finset.range N, f j) = (∑ j ∈ I, f j) + ∑ j ∈ Finset.range N, lost j := by
    rw [show (∑ j ∈ I, f j) = ∑ j ∈ Finset.range N, if keep j then f j else 0 from
      Finset.sum_filter _ _, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : keep j
    · simp only [lost, if_pos h, add_zero]
    · simp only [lost, if_neg h, zero_add]
  have hbound := hlost.sum_le_tsum (Finset.range N) (fun j _ => by
    dsimp only [lost]
    split_ifs <;> first | exact hf j | exact le_rfl)
  rw [hdecomp] at hN
  exact ⟨I, fun j hj => (Finset.mem_filter.mp hj).2, by linarith only [hN, hbound]⟩

set_option linter.unusedVariables false in
/-- The selected chain in `s:singular-locality` fits any neighborhood and has arbitrarily large gain. -/
theorem intrinsicLocality (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (w : IntrinsicConstants) (a : ℝ) (ha : 0 < a)
    (q : {j : ℕ // 0 < j} → ℝ) (hq : ∀ j, 0 < q j → q j ≤ a) (hqn : ∀ j, 0 ≤ q j)
    (hdiv : DivergesWienerSeries q) (U : Set (Space n × ℝ)) (hU : U ∈ (𝓝 (0 : Space n × ℝ)))
    (J₀ : ℕ) (B : ℝ) :
    ∃ (N : ℕ) (indices : Fin N → {j : ℕ // 0 < j}) (hi : ∀ k, 0 < q (indices k)),
      StrictMono indices ∧ (∀ k, J₀ ≤ (indices k).val) ∧ B < (∑ k : Fin N, q (indices k)) ∧
        let d := fun k => PParabolic.Coefficient.CapacityDatum.ofBall
          (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha (indices k) (q (indices k))
            (hi k) (hq _ (hi k)));
        (∀ k, closure (cylinder (d k).toReferenceCylinder) ⊆ U) ∧
          ∀ u v : Fin N, v.val = u.val + 1 →
            let s := intrinsicTime (indices u).val;
            let r := intrinsicRadius p (indices u).val (q (indices u)) (hi u);
            (2 < p.val → closure (cylinder (d v).toReferenceCylinder) ⊆
              euclideanBall (w.L * r) ×ˢ Ioo (-s) (s / 2)) ∧
            (p.val < 2 → closure (cylinder (d v).toReferenceCylinder) ⊆
              euclideanBall r ×ˢ Ioo (-w.η * s) (w.η * s)) := by
  classical
  have hpRange : p.val < 2 ∨ 2 < p.val := hp.imp And.right id
  have hp₂ : p.val ≠ 2 := hpRange.elim ne_of_lt ne_of_gt
  have hL : 0 < w.L := by linarith [w.four_lt_L]
  have hRef : 0 < 8 * w.L := by positivity
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let R : ℝ := ε / (8 * w.L)
  have hR : 0 < R := div_pos hε hRef
  obtain ⟨Jtime, hJtime⟩ := eventually_atTop.1
    (tendsto_intrinsic_time_zero.eventually_lt_const (div_pos hε (by norm_num : (0 : ℝ) < 5)))
  let J := max J₀ Jtime
  let f : ℕ → ℝ := fun j => if hj : 0 < j then q ⟨j, hj⟩ else 0
  let radius : ℕ → ℝ := fun j => (f j ^ (p.val - 2) * intrinsicTime j) ^ (1 / p.val)
  have hfq (j : {j : ℕ // 0 < j}) : f j.val = q j := dif_pos j.property
  have hf (j : ℕ) : 0 ≤ f j := by
    by_cases hj : 0 < j
    · exact (hfq ⟨j, hj⟩).symm ▸ hqn ⟨j, hj⟩
    · rw [show f j = 0 from dif_neg hj]
  have hfa (j : ℕ) : f j ≤ a := by
    by_cases hj : 0 < j
    · rw [hfq ⟨j, hj⟩]
      by_cases hpos : 0 < q ⟨j, hj⟩
      · exact hq _ hpos
      · exact (not_lt.mp hpos).trans ha.le
    · rw [show f j = 0 from dif_neg hj]
      exact ha.le
  have hfdiv := (divergesWienerSeries_iff_tendsto_prototype (fun j => (hfq j).symm)).mp hdiv
  have hcut : Summable (fun j => if R ≤ radius j then f j else 0) :=
    summable_large_intrinsic_trials p hpRange a R hR q f hf hfa hfq
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (tendsto_intrinsic_time_zero.eventually_lt_const (div_pos w.η_pos (by norm_num : (0 : ℝ) < 5)))
  let Λ : ℝ := 16 * w.L
  have hΛ₁ : 1 < Λ := by dsimp only [Λ]; linarith [w.four_lt_L]
  obtain ⟨m, hm, hmMin, hselect⟩ := exists_sparseSelection p hp₂ Λ hΛ₁ (max 3 M)
  obtain ⟨I, hI, hsum⟩ := exists_large_local_trial_family f radius hf hfdiv J R (2 * (m : ℝ) * B) hcut
  have htrial (j) (hj : j ∈ I) : 0 < f j ∧ f j ≤ a := ⟨(hI j hj).2.1, hfa j⟩
  have hgeometry (j) (hj : j ∈ I) :=
    Equation.Internal.Sufficiency.intrinsic_radius_identity p j (f j) (htrial j hj).1
  obtain ⟨N, pick, hmono, hmem, hpair, hgain⟩ :=
    hselect a I f radius htrial (fun j hj => (hgeometry j hj).2.1)
      (fun j hj => (hgeometry j hj).2.2)
  have hpickPos (k : Fin N) : 0 < pick k := by
    by_contra! hz
    have := (htrial _ (hmem k)).1
    rw [show f (pick k) = 0 from dif_neg (not_lt.mpr hz)] at this
    exact (lt_irrefl _ this)
  let indices : Fin N → {j : ℕ // 0 < j} := fun k => ⟨pick k, hpickPos k⟩
  have hi (k : Fin N) : 0 < q (indices k) := hfq (indices k) ▸ (htrial _ (hmem k)).1
  have hrad (k : Fin N) :
      radius (pick k) = intrinsicRadius p (indices k).val (q (indices k)) (hi k) := by
    dsimp only [intrinsicRadius, radius]
    rw [← hfq (indices k)]
  have hsGain : B < ∑ k : Fin N, f (pick k) := by
    simpa only [one_mul] using selected_weight_exceeds hm I f pick 1 B zero_le_one hgain
      (by simpa only [one_mul] using hsum)
  refine ⟨N, indices, hi, fun _ _ h => hmono h, fun k => (le_max_left _ _).trans (hI _ (hmem k)).1,
    by simpa only [← hfq] using hsGain, ?_, ?_⟩
  · intro k
    let s := intrinsicTime (pick k)
    let r := intrinsicRadius p (indices k).val (q (indices k)) (hi k)
    have hrfit : r < R := by
      dsimp only [r]
      rw [← hrad k]
      exact (hI _ (hmem k)).2.2
    have hspace : 8 * w.L * r < ε := by
      simpa only [mul_comm] using (lt_div_iff₀ hRef).mp hrfit
    have hs : 0 < s := (hgeometry _ (hmem k)).1
    have htime : s * 5 < ε := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp
      (hJtime _ ((le_max_right _ _).trans (hI _ (hmem k)).1))
    change closure (euclideanBall (8 * w.L * r) ×ˢ Ioo (-5 * s) s) ⊆ U
    have hclosed : closure (euclideanBall (n := n) (8 * w.L * r) ×ˢ Ioo (-5 * s) s) ⊆
        {x | spatialLength x ≤ 8 * w.L * r} ×ˢ Icc (-5 * s) s :=
      closure_minimal (fun _ hz => ⟨(show spatialLength _ < _ from hz.1).le, Ioo_subset_Icc_self hz.2⟩)
        ((isClosed_le Analysis.continuous_spatialLength continuous_const).prod isClosed_Icc)
    intro z hz
    obtain ⟨hx, ht₁, ht₂⟩ := hclosed hz
    apply hball
    change z ∈ Metric.ball ((0 : Space n), (0 : ℝ)) ε
    rw [← ball_prod_same]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      apply (pi_norm_lt_iff hε).2
      intro i
      have hlen : ‖HilbertVec.ofVec z.1‖ < ε :=
        (Analysis.spatialLength_eq_norm z.1) ▸ (show spatialLength z.1 ≤ _ from hx).trans_lt hspace
      exact (PiLp.norm_apply_le (HilbertVec.ofVec z.1) i).trans_lt hlen
    · simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using
        (show -ε < z.2 ∧ z.2 < ε from ⟨by linarith, by linarith⟩)
  · intro u v huv
    obtain ⟨hgap, hshrink⟩ := hpair u v huv
    have hru : 0 < radius (pick u) := (hgeometry _ (hmem u)).2.1
    have hΛ₁₆ : (16 : ℝ) ≤ Λ := by dsimp only [Λ]; linarith [w.four_lt_L]
    have hinv : Λ⁻¹ ≤ (16 : ℝ)⁻¹ :=
      (inv_le_inv₀ (zero_lt_one.trans hΛ₁) (by norm_num)).2 hΛ₁₆
    have hshrink₁₆ := hshrink.trans (mul_le_mul_of_nonneg_right hinv hru.le)
    rw [hrad u, hrad v] at hshrink₁₆
    refine ⟨fun hpdeg => condenserNesting p hpdeg Θ hΘ w.L w.four_lt_L a ha (indices u) (indices v)
      _ _ ⟨hi u, hq _ (hi u)⟩ ⟨hi v, hq _ (hi v)⟩
      ((le_max_left _ _).trans (hmMin.trans hgap)) hshrink₁₆, ?_⟩
    intro _
    have hsp : 8 * w.L * radius (pick v) < radius (pick u) := by
      calc
        _ ≤ 8 * w.L * (Λ⁻¹ * radius (pick u)) := mul_le_mul_of_nonneg_left hshrink hRef.le
        _ = radius (pick u) / 2 := by dsimp only [Λ]; field_simp [hL.ne']; ring
        _ < _ := half_lt_self hru
    have ht : (2 : ℝ)⁻¹ ^ m < w.η / 5 := hM m ((le_max_right _ _).trans hmMin)
    have ht₁ : 5 * (2 : ℝ)⁻¹ ^ m < w.η := by
      simpa only [mul_comm] using (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp ht
    have ht₂ : (2 : ℝ)⁻¹ ^ m < w.η := ht.trans (by linarith [w.η_pos])
    rw [hrad u, hrad v] at hsp
    change closure (euclideanBall (8 * w.L * intrinsicRadius p (indices v).val
      (q (indices v)) (hi v)) ×ˢ Ioo (-5 * intrinsicTime (indices v).val) (intrinsicTime (indices v).val)) ⊆ _
    have hfit := closure_intrinsicCylinder_subset_receiver (n := n) w.L 1 w.η w.η _ _
      (by rw [one_mul]; exact hsp) hm hgap ht₁ ht₂
    simpa only [one_mul] using hfit

end PParabolic.Coefficient.Internal
