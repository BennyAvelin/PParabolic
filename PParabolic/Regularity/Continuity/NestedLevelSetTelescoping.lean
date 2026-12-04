/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace Wiener.Resolutivity.Regularity

/-- Finite nested level differences give the telescoping estimate. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.nested_level_telescoping {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A : ℕ → Set α) (J : ℕ) (p C : ℝ)
    (hp : 1 < p) (hC : 0 < C) (_hJ : 0 < J)
    (hmeas : ∀ j ≤ J, MeasurableSet (A j))
    (hnest : ∀ j < J, A (j+1) ⊆ A j)
    (hstep : ∀ j < J, (μ.real (A (j+1))) ^ (p / (p-1)) ≤
      C * (μ.real univ) ^ (1 / (p-1)) * μ.real (A j \ A (j+1))) :
    (J : ℝ) * (μ.real (A J)) ^ (p / (p-1)) ≤
      C * (μ.real univ) ^ (p / (p-1)) := by
  have hinc : ∀ j ≤ J, ∀ i ≤ j, A j ⊆ A i := by
    intro j hj
    induction j with
    | zero =>
      intro i hi
      have : i = 0 := by omega
      subst i
      exact Subset.rfl
    | succ j ih =>
      intro i hi
      by_cases he : i = j+1
      · subst i
        exact Subset.rfl
      · have hij : i ≤ j := by omega
        exact (hnest j (by omega)).trans (ih (by omega) i hij)
  have hpq : 0 ≤ p / (p-1) := div_nonneg (by linarith) (by linarith)
  have hQ : 0 ≤ μ.real univ := measureReal_nonneg
  have hK : 0 ≤ C * (μ.real univ) ^ (1 / (p-1)) :=
    mul_nonneg hC.le (Real.rpow_nonneg hQ _)
  have hs : ∀ j ∈ Finset.range J,
      (μ.real (A J)) ^ (p / (p-1)) ≤
      C * (μ.real univ) ^ (1 / (p-1)) * μ.real (A j \ A (j+1)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hmono : μ.real (A J) ≤ μ.real (A (j+1)) :=
      measureReal_mono (hinc J le_rfl (j+1) (by omega))
    exact (Real.rpow_le_rpow measureReal_nonneg hmono hpq).trans (hstep j hj')
  have hsum := Finset.sum_le_sum hs
  have htel : (∑ j ∈ Finset.range J, μ.real (A j \ A (j+1))) =
      μ.real (A 0) - μ.real (A J) := by
    calc
      _ = ∑ j ∈ Finset.range J, (μ.real (A j) - μ.real (A (j+1))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [measureReal_sdiff (hnest j hj') (hmeas (j+1) (by omega))]
      _ = _ := Finset.sum_range_sub' _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, htel] at hsum
  have hA0 : μ.real (A 0) ≤ μ.real univ := measureReal_mono (subset_univ _)
  have hbound : μ.real (A 0) - μ.real (A J) ≤ μ.real univ := by
    have hz : 0 ≤ μ.real (A J) := measureReal_nonneg
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbound hK
  have hpow : (μ.real univ) ^ (1 / (p-1)) * μ.real univ =
      (μ.real univ) ^ (p / (p-1)) := by
    by_cases hz : μ.real univ = 0
    · rw [hz, mul_zero, Real.zero_rpow (by positivity : p / (p-1) ≠ 0)]
    · have hpos : 0 < μ.real univ := lt_of_le_of_ne hQ (Ne.symm hz)
      calc
        _ = (μ.real univ) ^ (1 / (p-1) + 1) := by
          rw [Real.rpow_add hpos, Real.rpow_one]
        _ = _ := by
          congr 1
          field_simp [show p - 1 ≠ 0 by linarith]
          ring
  calc
    _ ≤ C * (μ.real univ) ^ (1 / (p-1)) * (μ.real (A 0) - μ.real (A J)) := hsum
    _ ≤ C * (μ.real univ) ^ (1 / (p-1)) * μ.real univ := hmul
    _ = _ := by rw [mul_assoc, hpow]

/-- Normalize a positive-power estimate by the measure of the whole space. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.normalize_level_power {p C q x : ℝ} {J : ℕ} (hp : 1 < p) (_hC : 0 < C)
    (hq : 0 < q) (hx : 0 ≤ x) (hJ : 0 < J)
    (h : (J : ℝ) * x ^ (p / (p-1)) ≤ C * q ^ (p / (p-1))) :
    x / q ≤ (C / J) ^ ((p-1) / p) := by
  let r : ℝ := p / (p-1)
  let β : ℝ := (p-1) / p
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hb : 0 < β := div_pos (by linarith) (by linarith)
  have hj : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hqr : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hbound : (x / q) ^ r ≤ C / J := by
    rw [Real.div_rpow hx hq.le]
    apply (div_le_div_iff₀ hqr hj).2
    simpa only [mul_comm] using h
  have hpower := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hx hq.le) r)
    hbound hb.le
  have hexp : r * β = 1 := by
    dsimp [r, β]
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
  rw [← Real.rpow_mul (div_nonneg hx hq.le), hexp, Real.rpow_one] at hpower
  exact hpower

/-- A level count chosen before the measure space makes the normalized bound small. -/
private theorem exists_level_count {p C ν : ℝ} (hp : 1 < p) (hC : 0 < C) (hν : 0 < ν) :
    ∃ J : ℕ, 0 < J ∧ C * ν ^ (-(p / (p-1))) ≤ J ∧
      (C / J) ^ ((p-1) / p) ≤ ν := by
  let r : ℝ := p / (p-1)
  let β : ℝ := (p-1) / p
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hb : 0 < β := div_pos (by linarith) (by linarith)
  have hνr : 0 < ν ^ r := Real.rpow_pos_of_pos hν r
  obtain ⟨J, hJ⟩ := exists_nat_gt (C / ν ^ r)
  have hJpos : 0 < J := by
    have hc : 0 < C / ν ^ r := div_pos hC hνr
    exact_mod_cast (lt_trans hc hJ)
  refine ⟨J, hJpos, ?_, ?_⟩
  · simpa only [Real.rpow_neg hν.le, div_eq_mul_inv, r] using hJ.le
  have hbound : C / J ≤ ν ^ r := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hJpos)).2
    have hj := (div_lt_iff₀ hνr).1 hJ
    nlinarith
  have hpower := Real.rpow_le_rpow (div_nonneg hC.le (Nat.cast_nonneg J)) hbound hb.le
  have hexp : r * β = 1 := by
    dsimp [r, β]
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
  rw [← Real.rpow_mul hν.le, hexp, Real.rpow_one] at hpower
  exact hpower

/-- The level estimate and the uniform choice of a level count. -/
private theorem telescoping_level_sets {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A : ℕ → Set α) (J : ℕ) (p C : ℝ)
    (hp : 1 < p) (hC : 0 < C) (hJ : 0 < J) (hq : 0 < μ.real univ)
    (hmeas : ∀ j ≤ J, MeasurableSet (A j))
    (hnest : ∀ j < J, A (j+1) ⊆ A j)
    (hstep : ∀ j < J, (μ.real (A (j+1))) ^ (p / (p-1)) ≤
      C * (μ.real univ) ^ (1 / (p-1)) * μ.real (A j \ A (j+1))) :
    ((J : ℝ) * (μ.real (A J)) ^ (p / (p-1)) ≤
      C * (μ.real univ) ^ (p / (p-1))) ∧
    (μ.real (A J) / μ.real univ ≤ (C / J) ^ ((p-1) / p)) ∧
    ∀ ν : ℝ, 0 < ν → ∃ K : ℕ, 0 < K ∧ C * ν ^ (-(p / (p-1))) ≤ K ∧
      ∀ (β : Type*) [MeasurableSpace β] (κ : Measure β) [IsFiniteMeasure κ]
        (B : ℕ → Set β), 0 < κ.real univ →
        (∀ j ≤ K, MeasurableSet (B j)) →
        (∀ j < K, B (j+1) ⊆ B j) →
        (∀ j < K, (κ.real (B (j+1))) ^ (p / (p-1)) ≤
          C * (κ.real univ) ^ (1 / (p-1)) * κ.real (B j \ B (j+1))) →
        κ.real (B K) ≤ ν * κ.real univ := by
  have ht := PParabolic.Regularity.Internal.Resolutivity.Regularity.nested_level_telescoping μ A J p C hp hC hJ hmeas hnest hstep
  refine ⟨ht, PParabolic.Regularity.Internal.Resolutivity.Regularity.normalize_level_power hp hC hq measureReal_nonneg hJ ht, ?_⟩
  intro ν hν
  obtain ⟨K, hK, hlarge, hsmall⟩ := exists_level_count hp hC hν
  refine ⟨K, hK, hlarge, ?_⟩
  intro β _ κ _ B hq' hm hn hs
  have ht' := PParabolic.Regularity.Internal.Resolutivity.Regularity.nested_level_telescoping κ B K p C hp hC hK hm hn hs
  have hr := PParabolic.Regularity.Internal.Resolutivity.Regularity.normalize_level_power hp hC hq' measureReal_nonneg hK ht'
  exact (div_le_iff₀ hq').1 (hr.trans hsmall)

/-- Nested consecutive differences are pairwise disjoint on the source index range. -/
private theorem nested_differences_disjoint {α : Type*} (A : ℕ → Set α) (J : ℕ)
    (hnest : ∀ j < J, A (j+1) ⊆ A j) :
    (↑(Finset.range J) : Set ℕ).PairwiseDisjoint (fun j => A j \ A (j+1)) := by
  have hinc : ∀ j ≤ J, ∀ i ≤ j, A j ⊆ A i := by
    intro j hj
    induction j with
    | zero =>
      intro i hi
      have : i = 0 := by omega
      subst i
      exact Subset.rfl
    | succ j ih =>
      intro i hi
      by_cases he : i = j+1
      · subst i
        exact Subset.rfl
      · exact (hnest j (by omega)).trans (ih (by omega) i (by omega))
  intro i hi j hj hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with hij' | hij'
  · exact hx.2 (hinc j (by omega) (i+1) (by omega) hy.1)
  · exact hy.2 (hinc i (by omega) (j+1) (by omega) hx.1)

/-- Source estimate with the level count fixed before the measure space and sets. -/
private theorem telescoping_level_sets_uniform (p C : ℝ) (hp : 1 < p) (hC : 0 < C) :
    (∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (A : ℕ → Set α) (J : ℕ), 0 < J → 0 < μ.real univ →
      (∀ j ≤ J, MeasurableSet (A j)) →
      (∀ j < J, A (j+1) ⊆ A j) →
      (∀ j < J, (μ.real (A (j+1))) ^ (p / (p-1)) ≤
        C * (μ.real univ) ^ (1 / (p-1)) * μ.real (A j \ A (j+1))) →
      ((↑(Finset.range J) : Set ℕ).PairwiseDisjoint (fun j => A j \ A (j+1))) ∧
      (∀ j < J, μ.real (A J) ≤ μ.real (A (j+1))) ∧
      ((J : ℝ) * (μ.real (A J)) ^ (p / (p-1)) ≤
        C * (μ.real univ) ^ (p / (p-1))) ∧
      μ.real (A J) / μ.real univ ≤ (C / J) ^ ((p-1) / p)) ∧
    (∀ ν : ℝ, 0 < ν → ∃ K : ℕ, 0 < K ∧ C * ν ^ (-(p / (p-1))) ≤ K ∧
      ∀ (β : Type*) [MeasurableSpace β] (κ : Measure β) [IsFiniteMeasure κ]
        (B : ℕ → Set β), 0 < κ.real univ →
        (∀ j ≤ K, MeasurableSet (B j)) →
        (∀ j < K, B (j+1) ⊆ B j) →
        (∀ j < K, (κ.real (B (j+1))) ^ (p / (p-1)) ≤
          C * (κ.real univ) ^ (1 / (p-1)) * κ.real (B j \ B (j+1))) →
        κ.real (B K) ≤ ν * κ.real univ) := by
  constructor
  · intro α _ μ _ A J hJ hq hm hn hs
    have ht := PParabolic.Regularity.Internal.Resolutivity.Regularity.nested_level_telescoping μ A J p C hp hC hJ hm hn hs
    have hinc : ∀ j ≤ J, ∀ i ≤ j, A j ⊆ A i := by
      intro j hj
      induction j with
      | zero =>
        intro i hi
        have : i = 0 := by omega
        subst i
        exact Subset.rfl
      | succ j ih =>
        intro i hi
        by_cases he : i = j+1
        · subst i
          exact Subset.rfl
        · have hij : i ≤ j := by omega
          exact (hn j (by omega)).trans (ih (by omega) i hij)
    exact ⟨nested_differences_disjoint A J hn,
      (fun j hj => measureReal_mono (hinc J le_rfl (j+1) (by omega))), ht,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.normalize_level_power hp hC hq measureReal_nonneg hJ ht⟩
  · intro ν hν
    obtain ⟨K, hK, hlarge, hsmall⟩ := exists_level_count hp hC hν
    refine ⟨K, hK, hlarge, ?_⟩
    intro β _ κ _ B hq hm hn hs
    have ht := PParabolic.Regularity.Internal.Resolutivity.Regularity.nested_level_telescoping κ B K p C hp hC hK hm hn hs
    have hr := PParabolic.Regularity.Internal.Resolutivity.Regularity.normalize_level_power hp hC hq measureReal_nonneg hK ht
    exact (div_le_iff₀ hq).1 (hr.trans hsmall)
end Wiener.Resolutivity.Regularity
