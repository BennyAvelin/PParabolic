/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.IterationExcess
import PParabolic.Boundary.Necessity.IntrinsicTail
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


public section
noncomputable section
namespace Wiener.Necessity

open MeasureTheory Set Filter
open Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology BigOperators

private theorem iteration_zero_levels_monotone {K : ℕ} (n p Ctheta : ℝ) (a : ℤ)
    (b r : Fin K → ℝ) (hCtheta : 0 < Ctheta)
    (_hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i) :
    Monotone (PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p 0 Ctheta a b r) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [PParabolic.Capacity.Internal.Necessity.intrinsicLevels_succ]
  apply le_add_of_nonneg_right
  have hM : 0 ≤ PParabolic.Capacity.Internal.Necessity.previousMass n 0 b r i := by
    unfold PParabolic.Capacity.Internal.Necessity.previousMass PParabolic.Capacity.Internal.Necessity.preceding
    split <;> simp
  have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (a + i.val)
  have hri := hr i
  positivity

private theorem iteration_zero_levels_telescope {K : ℕ} (n p Ctheta : ℝ) (a : ℤ)
    (b r : Fin K → ℝ) (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < p + n * (p - 2))
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i)
    (hintr : ∀ i, r i ^ p = b i ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime (a + i.val))
    (m : Fin (K + 1)) :
    PParabolic.Capacity.Internal.Necessity.intrinsicLevels n p 0 Ctheta a b r m =
      Ctheta * (2 : ℝ) ^ (1 / (2 - p)) * Fin.partialSum b m := by
  induction m using Fin.induction with
  | zero => rw [PParabolic.Capacity.Internal.Necessity.intrinsicLevels_zero, Fin.partialSum_zero]; ring
  | succ i ih =>
    have hM : PParabolic.Capacity.Internal.Necessity.previousMass n 0 b r i = 0 := by
      unfold PParabolic.Capacity.Internal.Necessity.previousMass PParabolic.Capacity.Internal.Necessity.preceding
      split <;> simp
    rw [PParabolic.Capacity.Internal.Necessity.intrinsicLevels_succ, ih, hM,
      Real.zero_rpow (ne_of_gt (div_pos hp0 hlam)), zero_mul, zero_add,
      PParabolic.Capacity.Internal.Necessity.intrinsic_level_cancel p (b i) (r i) (PParabolic.Capacity.Necessity.dyadicTime (a + i.val)) hp2
        (hb i) (hr i) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _) (hintr i), Fin.partialSum_succ]
    ring

private theorem iteration_zero_sequence_formula
    (n N : ℕ) (p Ctheta : ℝ) (b r : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp2 : p < 2) (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j)
    (hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j)
    (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) :
    PParabolic.Boundary.Necessity.intrinsicSequence n N p 0 Ctheta b r ⟨j, by omega⟩ =
      Ctheta * (2 : ℝ) ^ (1 / (2 - p)) *
        ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k := by
  let K := PParabolic.Capacity.Internal.Necessity.sourceCount N j
  let B : Fin K → ℝ := fun i => b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  let R : Fin K → ℝ := fun i => r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  have hB : ∀ i, 0 < B i := fun i => hb _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N j hj i).1
  have hR : ∀ i, 0 < R i := fun i => hr _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N j hj i).1
  have hBR : ∀ i, R i ^ p = B i ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime ((N : ℤ) - 1 + i.val) :=
    fun i => hintr _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N j hj i).1
  obtain ⟨i,hi,_⟩ := PParabolic.Capacity.Internal.Necessity.source_index_bijective N j hj j hj le_rfl
  have hpos : PParabolic.Capacity.Internal.Necessity.originalPosition N j hj ⟨j, by omega⟩ = i.succ := by
    apply Fin.ext
    have h := PParabolic.Capacity.Internal.Necessity.originalPosition_cast N j hj ⟨j, by omega⟩
    dsimp only at h
    simp only [Fin.val_succ]
    unfold PParabolic.Capacity.Internal.Necessity.sourceIndex at hi
    omega
  calc
    _ = PParabolic.Capacity.Internal.Necessity.intrinsicLevels (n : ℝ) p 0 Ctheta ((N : ℤ) - 1) B R
          (PParabolic.Capacity.Internal.Necessity.originalPosition N j hj ⟨j, by omega⟩) :=
      PParabolic.Boundary.Internal.Necessity.intrinsicSequence_prefix n N p 0 Ctheta b r j hj ⟨j, by omega⟩
    _ = Ctheta * (2 : ℝ) ^ (1 / (2 - p)) * Fin.partialSum B i.succ := by
      rw [hpos]
      exact iteration_zero_levels_telescope (n : ℝ) p Ctheta _ B R
        (PParabolic.Capacity.Internal.Necessity.source_exponent_pos n p hn hpc) hp2 (PParabolic.Capacity.Internal.Necessity.lambda_pos n p hn hpc) hB hR hBR i.succ
    _ = _ := by
      rw [show Fin.partialSum B i.succ =
        ∑ k ∈ Finset.Icc ((N : ℤ) - 1) (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val), b k from
          PParabolic.Capacity.Internal.Necessity.partialSum_integer_succ ((N : ℤ) - 1) b i, hi]

private theorem iteration_zero_sequence_monotone
    (n N : ℕ) (p Ctheta : ℝ) (b r : ℤ → ℝ)
    (hCtheta : 0 < Ctheta)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j) :
    Monotone (PParabolic.Boundary.Necessity.intrinsicSequence n N p 0 Ctheta b r) := by
  intro j k hjk
  let J := max ((N : ℤ) - 1) k.val
  have hJ : (N : ℤ) - 1 ≤ J := le_max_left _ _
  have hkJ : k.val ≤ J := le_max_right _ _
  have hjJ : j.val ≤ J := le_trans hjk hkJ
  let K := PParabolic.Capacity.Internal.Necessity.sourceCount N J
  let B : Fin K → ℝ := fun i => b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  let R : Fin K → ℝ := fun i => r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  have hB : ∀ i, 0 < B i := fun i => hb _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).1
  have hR : ∀ i, 0 < R i := fun i => hr _ (PParabolic.Capacity.Internal.Necessity.source_index_mem N J hJ i).1
  let x : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} := ⟨j.val,j.property,hjJ⟩
  let y : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} := ⟨k.val,k.property,hkJ⟩
  have hxy : x ≤ y := hjk
  have hp := PParabolic.Capacity.Internal.Necessity.originalPosition_monotone N J hJ hxy
  calc
    PParabolic.Boundary.Necessity.intrinsicSequence n N p 0 Ctheta b r j =
        PParabolic.Capacity.Internal.Necessity.intrinsicLevels (n : ℝ) p 0 Ctheta ((N : ℤ) - 1) B R
          (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ x) := PParabolic.Boundary.Internal.Necessity.intrinsicSequence_prefix n N p 0 Ctheta b r J hJ x
    _ ≤ PParabolic.Capacity.Internal.Necessity.intrinsicLevels (n : ℝ) p 0 Ctheta ((N : ℤ) - 1) B R
          (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ y) :=
      iteration_zero_levels_monotone (n : ℝ) p Ctheta _ B R hCtheta hB hR hp
    _ = PParabolic.Boundary.Necessity.intrinsicSequence n N p 0 Ctheta b r k :=
      (PParabolic.Boundary.Internal.Necessity.intrinsicSequence_prefix n N p 0 Ctheta b r J hJ y).symm


private theorem iteration_recurrence_nonneg
    (n N : ℕ) (p C0 Ctheta : ℝ) (b r : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp : p < 2) (hC0 : 0 ≤ C0) (hCtheta : 0 < Ctheta)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j)
    (hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j) :
    let c := PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Ctheta b r
    c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧ Monotone c ∧
      (∀ j, 0 ≤ c j) ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Ctheta *
          ((if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
            (p / (p + n * (p - 2))) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / (p + n * (p - 2))) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p) ^ (1 / (2 - p)))) ∧
      (∀ (J : ℤ) (_hJ : (N : ℤ) - 1 ≤ J) (j : ℤ)
        (_hj0 : (N : ℤ) - 1 ≤ j) (_hj1 : j ≤ J),
        c ⟨j, by omega⟩ ≤
          Ctheta * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) := by
  by_cases hpos : 0 < C0
  · exact PParabolic.Boundary.Internal.Necessity.infinite_intrinsic_recurrence_original n N p C0 Ctheta b r
      hn hpc hp hpos hCtheta hb hr hintr
  · have hz : C0 = 0 := le_antisymm (le_of_not_gt hpos) hC0
    subst C0
    let c := PParabolic.Boundary.Necessity.intrinsicSequence n N p 0 Ctheta b r
    have hmono : Monotone c := iteration_zero_sequence_monotone n N p Ctheta b r hCtheta hb hr
    have hexp : (0 : ℝ) ^ (p / (p + n * (p - 2))) = 0 :=
      Real.zero_rpow (ne_of_gt (div_pos (PParabolic.Capacity.Internal.Necessity.source_exponent_pos n p hn hpc) (PParabolic.Capacity.Internal.Necessity.lambda_pos n p hn hpc)))
    refine ⟨PParabolic.Boundary.Internal.Necessity.intrinsicSequence_zero n N p 0 Ctheta b r, hmono, ?_, ?_, ?_⟩
    · intro j
      have h := hmono (show (⟨(N : ℤ) - 2, by omega⟩ :
        {j : ℤ // (N : ℤ) - 2 ≤ j}) ≤ j from j.property)
      rw [show c ⟨(N : ℤ) - 2, by omega⟩ = 0 from
        PParabolic.Boundary.Internal.Necessity.intrinsicSequence_zero n N p 0 Ctheta b r] at h
      exact h
    · intro j hj
      simpa only [PParabolic.Boundary.Internal.Necessity.intrinsicIncrement] using PParabolic.Boundary.Internal.Necessity.intrinsicSequence_step n N p 0 Ctheta b r j hj
    · intro J hJ j hj hjJ
      rw [iteration_zero_sequence_formula n N p Ctheta b r hn hpc hp hb hr hintr j hj, hexp]
      simp only [zero_add]
      exact le_rfl

private theorem iteration_tail_nonneg
    (n N : ℕ) (p C0 Ctheta : ℝ) (b r : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp : p < 2) (hC0 : 0 ≤ C0) (hCtheta : 0 < Ctheta)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j)
    (hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j)
    (hsum : Summable (fun j : {j : ℤ // (N : ℤ) - 1 ≤ j} => b j.val)) :
    let c := PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Ctheta b r
    c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧ Monotone c ∧
      (∀ j, 0 ≤ c j) ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Ctheta *
          ((if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
            (p / (p + n * (p - 2))) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / (p + n * (p - 2))) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p) ^ (1 / (2 - p)))) ∧
      (∀ (J : ℤ) (_hJ : (N : ℤ) - 1 ≤ J) (j : ℤ)
        (_hj0 : (N : ℤ) - 1 ≤ j) (_hj1 : j ≤ J),
        c ⟨j, by omega⟩ ≤
          Ctheta * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) ∧
      (∀ j : ℤ, (N : ℤ) - 1 ≤ j →
        (∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) ≤
          ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val) ∧
      ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ ≤
          Ctheta * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val := by
  classical
  obtain ⟨hc0, hmono, hnonneg, hstep, hfinite⟩ :=
    iteration_recurrence_nonneg n N p C0 Ctheta b r hn hpc hp hC0 hCtheta hb hr hintr
  have htail (j : ℤ) :
      (∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) ≤
        ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val := by
    let s := (Finset.Icc ((N : ℤ) - 1) j).subtype (fun k => (N : ℤ) - 1 ≤ k)
    have heq : (∑ k ∈ s, b k.val) = ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k := by
      exact Finset.sum_subtype_of_mem b (fun k hk => (Finset.mem_Icc.mp hk).1)
    rw [← heq]
    exact hsum.sum_le_tsum s (fun k _ => (hb k.val k.property).le)
  refine ⟨hc0, hmono, hnonneg, hstep, hfinite, fun j _ => htail j, ?_⟩
  intro j hj
  exact (hfinite j hj j hj le_rfl).trans
    (mul_le_mul_of_nonneg_left (htail j)
      (mul_nonneg hCtheta.le (add_nonneg (Real.rpow_nonneg hC0 _)
        (Real.rpow_nonneg (by norm_num) _))))


private theorem iteration_budget_nonneg {n : ℕ} (p C0 : ℝ) (b : ℤ → ℝ) (j : ℤ)
    (hb : 0 < b j) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        0 ≤ f (y.1,y.2.val))
    (hbudget : (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤
      C0 * b j * (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j) ^ (n : ℝ)) : 0 ≤ C0 := by
  have hm : 0 ≤ ∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) :=
    integral_nonneg_of_ae hf
  have hr : 0 < PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j := PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b j) j hb
  have hfactor : 0 < b j * (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j) ^ (n : ℝ) :=
    mul_pos hb (Real.rpow_pos_of_pos hr _)
  have hproduct : 0 ≤ C0 * (b j * (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j) ^ (n : ℝ)) := by
    nlinarith only [hm,hbudget]
  exact (mul_nonneg_iff_of_pos_right hfactor).mp hproduct


private theorem iteration_source_time_strict (j : ℤ) :
    PParabolic.Boundary.Necessity.iterationTime j < PParabolic.Boundary.Necessity.iterationTime (j + 1) := by
  have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities (j + 1)
  have hidx : (j + 1 : ℤ) - 1 = j := by omega
  rw [hidx] at hid
  rw [hid.1, hid.2.1]
  nlinarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j + 1)]

private theorem iteration_source_previous_strict (j : ℤ) :
    PParabolic.Boundary.Necessity.iterationTime (j - 1) < PParabolic.Boundary.Necessity.iterationTime j := by
  have h := iteration_source_time_strict (j - 1)
  have hidx : j - 1 + 1 = j := by omega
  rw [hidx] at h
  exact h

private theorem iteration_source_energy_exponent (n : ℕ) (p : PParabolic.Exponent)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) :
    2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
      2 * (n : ℝ) / ((n : ℝ) + 1) :=
    (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
  exact hcmp.trans hpc

/-- One source-cylinder step from its actual finite-horizon path and energy data. -/
private theorem iteration_local_cylinder_step
    (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (hC0 : 0 ≤ C0)
    (b : ℤ → ℝ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j) :
    let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    let Ctheta : ℝ := Classical.choose hstep
    let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
    let Mbar : ℤ → ℝ := fun j =>
      if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
    let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
      PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
    ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j)
      (u f : PParabolic.Space n × ℝ → ℝ)
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (r j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j))
      (z : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (r j)))
      (d : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (r j))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (r j)))
      (hEnergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (r j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (r j))
        (iteration_source_energy_exponent n p hn hpc) P z d)
      (hEquation : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (r j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (r j))
        (iteration_source_energy_exponent n p hn hpc)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) =>
          f (y.1, y.2.val)) z d)
      (hInitialRep :
        (P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r j))]
          fun x => u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)))
      (hTerminalRep :
        (P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r j))]
          fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j))
      (H F : ℝ)
      (hPbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r j)),
          0 ≤ P.interior t x ∧ P.interior t x ≤ H)
      (hfmeas : AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) =>
          f (y.1, y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)))
      (hfbnd : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        |f (y.1, y.2.val)| ≤ F)
      (_hfnonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        0 ≤ f (y.1, y.2.val))
      (_hMassBudget : (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (r j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤
          C0 * b j * r j ^ (n : ℝ))
      (_hpreviousLevel : 0 ≤ c ⟨j - 1, by omega⟩)
      (_hpreviousExcess : (∫ x in PParabolic.euclideanBall (n := n) (r j),
        max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) ≤ Mbar (j - 1))
      (_hRadius : r (j + 1) ≤ theta * r j),
      let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
      let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r j),
        max ((P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) x -
            c ⟨j - 1, by omega⟩) 0
      let cplus : ℝ := c ⟨j - 1, by omega⟩ + Ctheta *
        ((2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p.val) ^ (1 / (2 - p.val)))
      ((∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (r j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤ Mbar j) ∧
      (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
        max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0) ≤
        ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) ∧
      cplus ≤ c ⟨j, by omega⟩ ∧
      (H ≤ c ⟨j - 1, by omega⟩ →
        (∫ x in PParabolic.euclideanBall (n := n) (r j),
          max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) = 0) := by
  classical
  dsimp only
  intro j hj u f P z d hEnergy hEquation hInitialRep hTerminalRep H F hPbound
    hfmeas hfbnd _hfnonneg _hMassBudget _hpreviousLevel _hpreviousExcess _hRadius
  let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
  have htheta1 : theta < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    n hn p hpc hp2 theta htheta0 htheta1
  let Ctheta : ℝ := Classical.choose hstep
  have hCtheta : 0 < Ctheta := (Classical.choose_spec hstep).1
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
  let Mbar : ℤ → ℝ := fun j =>
    if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
  let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
    PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
  have hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j := by
    intro j hj
    exact PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (b j) j (hb j hj)
  have hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p.val = b j ^ (p.val - 2) * PParabolic.Capacity.Necessity.dyadicTime j := by
    intro j hj
    exact PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val (b j) j p.pos (hb j hj)
  obtain ⟨hc0, hmono, _hnonneg, hrecurrence, _hprefix⟩ :=
    iteration_recurrence_nonneg n N p.val C0 Ctheta b r
      hn hpc hp2 hC0 hCtheta hb hr hintr
  have hMbar : ∀ j, (N : ℤ) - 1 ≤ j → Mbar j = C0 * b j * r j ^ (n : ℝ) := by
    intro j hj
    have hjne : j ≠ (N : ℤ) - 2 := by omega
    simp [Mbar, hjne]
  have hMbarEq : Mbar (j - 1) =
      (if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) := by
    have hcond : j - 1 = (N : ℤ) - 2 ↔ j = (N : ℤ) - 1 := by omega
    simp [Mbar, hcond]
  have hrecurrenceAt := hrecurrence j hj
  let R : ℝ := r j
  let S : ℝ := 2 * PParabolic.Capacity.Necessity.dyadicTime j
  let tb : ℝ := PParabolic.Boundary.Necessity.iterationTime (j - 1)
  have hS : 0 < S := by dsimp [S]; exact mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)
  have htbs : tb + S = PParabolic.Boundary.Necessity.iterationTime j := by
    dsimp [tb, S]
    rw [(PParabolic.Boundary.Internal.Necessity.iteration_time_identities j).1, (PParabolic.Boundary.Internal.Necessity.iteration_time_identities j).2.1]
    ring
  have hbt : tb < tb + S := lt_add_of_pos_right tb hS
  have hR : 0 < R := by dsimp [R]; exact hr j hj
  let u0 : PParabolic.Space n → ℝ := P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
  have hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) := Lp.memLp _
  have hinitial : (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0 :=
    Eventually.of_forall fun _ => rfl
  have hboundLocal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure tb (tb + S),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        0 ≤ P.interior t x ∧ P.interior t x ≤ H := by
    simpa only [R, r, tb, S] using hPbound
  have hfmeasLocal : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) => f (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) := by
    simpa only [R, r, tb, S] using hfmeas
  have hfbndLocal' : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S),
      |f (y.1, y.2.val)| ≤ F := by
    simpa only [R, r, tb, S] using hfbnd
  have hfbndLocal : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S),
      ‖f (y.1, y.2.val)‖ ≤ F := by
    filter_upwards [hfbndLocal'] with y hy
    simpa only [Real.norm_eq_abs] using hy
  have hμtime : IsFiniteMeasure
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) tb (tb + S)
  let fwindow : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) → ℝ := fun y => f (y.1, y.2.val)
  have hfint : Integrable fwindow
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) := by
    exact @Integrable.of_bound (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time tb (tb + S)) ℝ _ inferInstance
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) hμtime
      fwindow hfmeasLocal F (by simpa only [fwindow] using hfbndLocal)
  have hf0local : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S),
      0 ≤ fwindow y := by
    simpa only [fwindow, R, r, tb, S] using _hfnonneg
  have hE0 : (∫ x in PParabolic.euclideanBall (n := n) R,
      max (u0 x - c ⟨j - 1, by omega⟩) 0) ≤ Mbar (j - 1) := by
    have hInitialRep' : (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        fun x => u (x, tb) := by
      simpa only [tb, S, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using hInitialRep
    calc
      _ = ∫ x in PParabolic.euclideanBall (n := n) R,
          max (u (x, tb) - c ⟨j - 1, by omega⟩) 0 := by
            apply integral_congr_ae
            filter_upwards [hInitialRep'] with x hx
            rw [show u0 x = P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x by rfl, hx]
      _ ≤ Mbar (j - 1) := by simpa only [tb, R] using _hpreviousExcess
  have hMbarNonneg : 0 ≤ Mbar (j - 1) := by
    by_cases hfirst : j = (N : ℤ) - 1
    · have hcond : j - 1 = (N : ℤ) - 2 := by omega
      simp [Mbar, hcond]
    · rw [hMbarEq, if_neg hfirst]
      have hbprev := hb (j - 1) (by omega)
      have hrprev := hr (j - 1) (by omega)
      positivity
  have hE0nonneg : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) R,
      max (u0 x - c ⟨j - 1, by omega⟩) 0 := by
    apply integral_nonneg_of_ae
    exact Eventually.of_forall fun _ => le_max_right _ _
  have hlambda : 0 < p.val + (n : ℝ) * (p.val - 2) :=
    PParabolic.Capacity.Internal.Necessity.lambda_pos n p.val hn hpc
  have halpha : 0 < p.val / (p.val + (n : ℝ) * (p.val - 2)) :=
    div_pos p.pos hlambda
  have hpow := Real.rpow_le_rpow hE0nonneg hE0 halpha.le
  have hcoef : 0 ≤ S ^ (-(n : ℝ) / (p.val + (n : ℝ) * (p.val - 2))) :=
    Real.rpow_nonneg hS.le _
  have hfirstTerm :
      S ^ (-(n : ℝ) / (p.val + (n : ℝ) * (p.val - 2))) *
          (∫ x in PParabolic.euclideanBall (n := n) R,
            max (u0 x - c ⟨j - 1, by omega⟩) 0) ^
            (p.val / (p.val + (n : ℝ) * (p.val - 2))) ≤
      S ^ (-(n : ℝ) / (p.val + (n : ℝ) * (p.val - 2))) *
        Mbar (j - 1) ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) :=
    mul_le_mul_of_nonneg_left hpow hcoef
  have hfirstTermSource :
      S ^ (-(n : ℝ) / (p.val + (n : ℝ) * (p.val - 2))) *
          (∫ x in PParabolic.euclideanBall (n := n) R,
            max (u0 x - c ⟨j - 1, by omega⟩) 0) ^
            (p.val / (p.val + (n : ℝ) * (p.val - 2))) ≤
        (if j = (N : ℤ) - 1 then 0 else
          C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
          (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) /
            ((n : ℝ) * (p.val - 2) + p.val)) := by
    calc
      _ ≤ S ^ (-(n : ℝ) / (p.val + (n : ℝ) * (p.val - 2))) *
          Mbar (j - 1) ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) := hfirstTerm
      _ = _ := by
        rw [hMbarEq]
        simp [S, add_comm, mul_comm]
  let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let cplus : ℝ := c ⟨j - 1, by omega⟩ + Ctheta *
    (S ^ (-(n : ℝ) / lambda) *
        (∫ x in PParabolic.euclideanBall (n := n) R,
          max (u0 x - c ⟨j - 1, by omega⟩) 0) ^
          (p.val / lambda) +
      (S / R ^ p.val) ^ (1 / (2 - p.val)))
  have hcplusLe : cplus ≤ c ⟨j, by omega⟩ := by
    dsimp [cplus, c, lambda]
    rw [hrecurrenceAt]
    have heqExp : p.val + (n : ℝ) * (p.val - 2) =
        (n : ℝ) * (p.val - 2) + p.val := by ring
    rw [heqExp]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hCtheta.le
    have hsource := hfirstTermSource
    simp_rw [heqExp] at hsource
    have hsource' :
        S ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) *
          (∫ x in PParabolic.euclideanBall (n := n) R,
            max (u0 x - c ⟨j - 1, by omega⟩) 0) ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) ≤
          (if j = (N : ℤ) - 1 then 0 else
            C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) := by
      simpa only [c] using hsource
    calc
      _ ≤ _ := add_le_add_left hsource'
        ((S / R ^ p.val) ^ (1 / (2 - p.val)))
      _ = _ := by
        simp [S, R, r]
  have hStepEstimate := (Classical.choose_spec hstep).2.1
  have hEstimate := hStepEstimate R tb S (c ⟨j - 1, by omega⟩) H hR hS
    _hpreviousLevel u0 hu0 P z d fwindow hEnergy hEquation hinitial
      hboundLocal hfint hf0local
  have hcontract :
      (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
        max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) ≤
        ∫ y, fwindow y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) R) tb (tb + S) := by
    simpa only [lambda, cplus, fwindow, Ctheta] using hEstimate.1
  have hballsmall : PParabolic.euclideanBall (n := n) (r (j + 1)) ⊆
      PParabolic.euclideanBall (n := n) (theta * R) := by
    intro x hx
    have hrad' : r (j + 1) ≤ theta * R := by simpa only [R] using _hRadius
    exact hx.trans_le hrad'
  have hballtheta : PParabolic.euclideanBall (n := n) (theta * R) ⊆
      PParabolic.euclideanBall (n := n) R := by
    intro x hx
    have hthetaR : theta * R < R := by
      calc
        theta * R < 1 * R := mul_lt_mul_of_pos_right htheta1 hR
        _ = R := one_mul R
    exact hx.trans hthetaR
  let μR := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  let μtheta := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R))
  let μsmall := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1)))
  have hμRfinite : IsFiniteMeasure μR :=
    isFiniteMeasure_restrict.mpr
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  let cLp : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) :=
    @Lp.const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite (c ⟨j, by omega⟩)
  let cplusLp : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) :=
    @Lp.const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite cplus
  have hconst : (cLp : PParabolic.Space n → ℝ) =ᵐ[μR] fun _ => c ⟨j, by omega⟩ :=
    @Lp.coeFn_const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite (c ⟨j, by omega⟩)
  have hconstPlus : (cplusLp : PParabolic.Space n → ℝ) =ᵐ[μR] fun _ => cplus :=
    @Lp.coeFn_const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite cplus
  have hterminalC :
      (fun x => max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0) =ᵐ[μR]
        fun x => max ((P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cLp) x) 0 := by
    filter_upwards [Lp.coeFn_sub (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) cLp, hconst] with x hsub hc
    rw [hsub, ← hc]
    rfl
  have hterminalCplus :
      (fun x => max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) =ᵐ[μR]
        fun x => max ((P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cplusLp) x) 0 := by
    filter_upwards [Lp.coeFn_sub (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) cplusLp, hconstPlus]
      with x hsub hc
    rw [hsub, ← hc]
    rfl
  have hIntC := @PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable n
    (PParabolic.euclideanBall (n := n) R) hμRfinite (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cLp)
  have hIntCplus := @PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable n
    (PParabolic.euclideanBall (n := n) R) hμRfinite (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cplusLp)
  have hmeasureSmall : μsmall ≤ μR := by
    change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1))) ≤ μR
    exact Measure.restrict_mono (hballsmall.trans hballtheta) le_rfl
  have hmeasureTheta : μtheta ≤ μR := by
    change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R)) ≤ μR
    exact Measure.restrict_mono hballtheta le_rfl
  have hIntCsmall : Integrable
      (fun x => max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0) μsmall := by
    exact (hIntC.congr hterminalC.symm).mono_measure hmeasureSmall
  have hIntCplusTheta : Integrable
      (fun x => max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) μtheta := by
    exact (hIntCplus.congr hterminalCplus.symm).mono_measure hmeasureTheta
  have hpoint : ∀ᵐ x ∂μsmall,
      max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0 ≤
      max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 := by
    apply Eventually.of_forall
    intro x
    exact max_le_max_right 0
      (sub_le_sub_left hcplusLe (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x))
  have hnonnegPlus : ∀ᵐ x ∂μtheta,
      0 ≤ max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 :=
    Eventually.of_forall fun _ => le_max_right _ _
  have hmeasure : μsmall ≤ μtheta := Measure.restrict_mono hballsmall le_rfl
  have hcompareDomain :
      (∫ x, max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0 ∂μsmall) ≤
      ∫ x, max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μtheta := by
    calc
      _ ≤ ∫ x, max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μsmall :=
        integral_mono_ae hIntCsmall
          (hIntCplusTheta.mono_measure hmeasure) hpoint
      _ ≤ ∫ x, max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μtheta :=
        integral_mono_measure hmeasure hnonnegPlus hIntCplusTheta
  have hterminalRep' :
      (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j) := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val] using hTerminalRep
  have hterminalRepSmall :
      (fun x => max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0) =ᵐ[μsmall]
        fun x => max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0 := by
    have hmeasureSmall' : μsmall ≤ PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) :=
      Measure.restrict_mono (hballsmall.trans hballtheta) le_rfl
    filter_upwards [ae_mono hmeasureSmall' hterminalRep'] with x hx
    rw [hx]
  have hcurrentMass :
      (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (r j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤ Mbar j := by
    rw [hMbar j hj]
    simpa only [R, r, tb, S] using _hMassBudget
  refine ⟨hcurrentMass, ?_, ?_, ?_⟩
  · calc
    (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
      max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0) =
        ∫ x, max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0 ∂μsmall := by
          rw [← integral_congr_ae hterminalRepSmall]
    _ ≤ ∫ x, max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μtheta := hcompareDomain
    _ ≤ ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) R) tb (tb + S) := hcontract
    _ = ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) := by
            rfl
  · simpa only [lambda, cplus, R, S, u0] using hcplusLe
  · intro hHc
    have hintervalBound := PParabolic.FunctionSpaces.Evolution.HPath.interval_of_ae hbt
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) P H hboundLocal
    have hsourceBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        u (x, tb) ≤ H := by
      filter_upwards [hintervalBound (PParabolic.FunctionSpaces.Evolution.initialTime hbt), hInitialRep] with x hx hrep
      rw [← hrep]
      exact hx.2
    calc
      _ = ∫ x in PParabolic.euclideanBall (n := n) R, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hsourceBound] with x hx
        rw [max_eq_right (sub_nonpos.mpr (le_trans hx hHc))]
      _ = 0 := by simp

/-- The source iteration estimate, using one finite-cylinder energy path for
each source interval.  No path through time zero is part of the input. -/
private theorem iteration_excess_from_local_cylinders
    (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (b : ℤ → ℝ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hbratio : ∀ j, (N : ℤ) - 1 ≤ j →
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * b j ≤ b (j + 1) ∧
      b (j + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * b j)
    (u f : PParabolic.Space n × ℝ → ℝ) (H F : ℝ)
    (P : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j))
    (z : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n)
          (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (d : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (hEnergy : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc) (P j hj) (z j hj) (d j hj))
    (hEquation : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
        (z j hj) (d j hj))
    (hInitialRep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ((P j hj) (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)))
    (hTerminalRep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ((P j hj) (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j))
    (htrace : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n)
        (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1)) ((N : ℤ) - 1))),
      u (x, PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2)) = 0)
    (hPbound : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n)
            (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)),
          0 ≤ (P j hj).interior t x ∧ (P j hj).interior t x ≤ H)
    (hfmeas : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)))
    (hfbnd : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        |f (y.1, y.2.val)| ≤ F)
    (hfnonneg : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        0 ≤ f (y.1, y.2.val))
    (hMassBudget : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤
        C0 * b j * (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j) ^ (n : ℝ)) :
    let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    ∃ Ctheta : ℝ, Ctheta = Classical.choose hstep ∧
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
      let Mbar : ℤ → ℝ := fun j =>
        if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
      let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
        PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
      let Mass : ℤ → ℝ := fun j =>
        ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)
      (Mbar ((N : ℤ) - 2) = 0 ∧
        c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧
        (∫ x in PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1)),
          max (u (x, PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2)) -
            c ⟨(N : ℤ) - 2, by omega⟩) 0) = 0 ∧
        Mass ((N : ℤ) - 1) ≤ Mbar ((N : ℤ) - 1) ∧
        r (N : ℤ) ≤ theta * r ((N : ℤ) - 1)) ∧
      ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
          max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0) ≤ Mass j := by
  classical
  have hC0 : 0 ≤ C0 := iteration_budget_nonneg p.val C0 b ((N : ℤ) - 1)
    (hb _ (by omega)) f (hfnonneg _ (by omega)) (hMassBudget _ (by omega))
  let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
  have htheta1 : theta < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    n hn p hpc hp2 theta htheta0 htheta1
  let Ctheta : ℝ := Classical.choose hstep
  have hCtheta : 0 < Ctheta := (Classical.choose_spec hstep).1
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
  let Mbar : ℤ → ℝ := fun j =>
    if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
  let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
    PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
  let Mass : ℤ → ℝ := fun j =>
    ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall (n := n) (r j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)
  have hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j := by
    intro j hj
    exact PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (b j) j (hb j hj)
  have hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p.val = b j ^ (p.val - 2) * PParabolic.Capacity.Necessity.dyadicTime j := by
    intro j hj
    exact PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val (b j) j p.pos (hb j hj)
  obtain ⟨hc0, hmono, _hcNonneg, hrecurrence, _hprefix⟩ :=
    iteration_recurrence_nonneg n N p.val C0 Ctheta b r
      hn hpc hp2 hC0 hCtheta hb hr hintr
  have hc0c : c ⟨(N : ℤ) - 2, by omega⟩ = 0 := by
    simpa only [c] using hc0
  have hMbar0 : Mbar ((N : ℤ) - 2) = 0 := by simp [Mbar]
  have hMbar : ∀ j, (N : ℤ) - 1 ≤ j →
      Mbar j = C0 * b j * r j ^ (n : ℝ) := by
    intro j hj
    have hjne : j ≠ (N : ℤ) - 2 := by omega
    simp [Mbar, hjne]
  have hcNonneg : ∀ (j : ℤ) (hj : (N : ℤ) - 2 ≤ j), 0 ≤ c ⟨j, hj⟩ := by
    intro j hj
    have hbase : c ⟨(N : ℤ) - 2, by omega⟩ ≤ c ⟨j, hj⟩ := by
      apply hmono
      exact show (⟨(N : ℤ) - 2, by omega⟩ :
          {j : ℤ // (N : ℤ) - 2 ≤ j}) ≤ ⟨j, hj⟩ from by
        change (N : ℤ) - 2 ≤ j
        exact hj
    change PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
        ⟨(N : ℤ) - 2, by omega⟩ ≤
      PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r ⟨j, hj⟩ at hbase
    rw [hc0] at hbase
    exact hbase
  have hbaseSourceZero :
      (∫ x in PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1)),
        max (u (x, PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2)) -
          c ⟨(N : ℤ) - 2, by omega⟩) 0) = 0 := by
    calc
      _ = ∫ x in PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1)), (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [htrace] with x hx
        rw [hx, hc0c]
        simp
      _ = 0 := by simp
  let bShift : ℕ → ℝ := fun k => b ((N : ℤ) - 1 + (k : ℤ))
  have hbShift : ∀ k, 0 < bShift k := by
    intro k
    apply hb
    omega
  have hratioShift : ∀ k,
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * bShift k ≤ bShift (k + 1) ∧
      bShift (k + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * bShift k := by
    intro k
    have h := hbratio ((N : ℤ) - 1 + (k : ℤ)) (by omega)
    have hk : ((N : ℤ) - 1 + (k : ℤ)) + 1 =
        (N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    change (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) *
        b ((N : ℤ) - 1 + (k : ℤ)) ≤
        b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) ∧
      b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ *
          b ((N : ℤ) - 1 + (k : ℤ))
    rw [← hk]
    exact h
  have hrShift := PParabolic.Boundary.Internal.Necessity.intrinsic_radius_ratio_bounds ((N : ℤ) - 1) p.val p.pos hp2
    bShift hbShift hratioShift
  have hradStep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      r (j + 1) ≤ theta * r j := by
    intro j hj
    let k : ℕ := (j - ((N : ℤ) - 1)).toNat
    have hk : (N : ℤ) - 1 + (k : ℤ) = j := by
      dsimp [k]
      omega
    have hk1 : (N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = j + 1 := by
      omega
    have hratio :
        PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)))
            ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) /
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + (k : ℤ)))
            ((N : ℤ) - 1 + (k : ℤ)) ≤
          (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val)) := by
      simpa only [bShift, Nat.cast_add, Nat.cast_one] using (hrShift.1 k).2
    rw [hk, hk1] at hratio
    have hθeq : (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val)) = theta := rfl
    rw [hθeq] at hratio
    change r (j + 1) / r j ≤ theta at hratio
    exact (div_le_iff₀ (hr j hj)).mp hratio
  have hMain : ∀ k : ℕ,
      (∫ x in PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1 + (k : ℤ) + 1)),
        max (u (x, PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 1 + (k : ℤ))) -
          c ⟨(N : ℤ) - 1 + (k : ℤ), by omega⟩) 0) ≤
      Mass ((N : ℤ) - 1 + (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
        let j : ℤ := (N : ℤ) - 1
        have hj : (N : ℤ) - 1 ≤ j := by simp [j]
        have htimeIndex : j - 1 = (N : ℤ) - 2 := by omega
        have hcprev : c ⟨j - 1, by omega⟩ = 0 := by
          simpa only [htimeIndex] using hc0c
        have hbaseExcess : (∫ x in PParabolic.euclideanBall (n := n) (r j),
            max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) = 0 := by
          simpa only [j, htimeIndex, r] using hbaseSourceZero
        have hprevLevel : 0 ≤ c ⟨j - 1, by omega⟩ := by rw [hcprev]
        have hprev : (∫ x in PParabolic.euclideanBall (n := n) (r j),
            max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) ≤
            Mbar (j - 1) := by
          have hMbarBase : Mbar (j - 1) = 0 := by
            simpa only [htimeIndex] using hMbar0
          rw [hbaseExcess, hMbarBase]
        have hstepAt := iteration_local_cylinder_step n N p C0 hn hpc hp2 hC0
          b hb j hj u f (P j hj) (z j hj) (d j hj) (hEnergy j hj)
          (hEquation j hj) (hInitialRep j hj) (hTerminalRep j hj) H F
          (hPbound j hj) (hfmeas j hj) (hfbnd j hj) (hfnonneg j hj)
          (hMassBudget j hj) hprevLevel hprev (hradStep j hj)
        simpa only [j, Mass, Nat.cast_zero, add_zero, r] using hstepAt.2.1
    | succ k ih =>
        let j : ℤ := (N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)
        have hj : (N : ℤ) - 1 ≤ j := by simp [j]; omega
        have hprevIndex : j - 1 = (N : ℤ) - 1 + (k : ℤ) := by
          simp [j]
          omega
        have hprevMass : (∫ x in PParabolic.euclideanBall (n := n) (r j),
            max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) ≤
            Mass (j - 1) := by
          have hballIndex : (N : ℤ) - 1 + (k : ℤ) + 1 = j := by
            simp [j]
            omega
          have htimeIndex' : j - 1 = (N : ℤ) - 1 + (k : ℤ) := hprevIndex
          simpa only [j, hballIndex, htimeIndex'] using ih
        have hbudgetPrev : Mass (j - 1) ≤ Mbar (j - 1) := by
          have hraw := hMassBudget (j - 1) (by omega)
          calc
            Mass (j - 1) ≤ C0 * b (j - 1) * r (j - 1) ^ (n : ℝ) := by
              simpa only [Mass, r] using hraw
            _ = Mbar (j - 1) := (hMbar (j - 1) (by omega)).symm
        have hprev : (∫ x in PParabolic.euclideanBall (n := n) (r j),
            max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) ≤
            Mbar (j - 1) := by
          exact hprevMass.trans hbudgetPrev
        have hprevLevel : 0 ≤ c ⟨j - 1, by omega⟩ := hcNonneg (j - 1) (by omega)
        have hstepAt := iteration_local_cylinder_step n N p C0 hn hpc hp2 hC0
          b hb j hj u f (P j hj) (z j hj) (d j hj) (hEnergy j hj)
          (hEquation j hj) (hInitialRep j hj) (hTerminalRep j hj) H F
          (hPbound j hj) (hfmeas j hj) (hfbnd j hj) (hfnonneg j hj)
          (hMassBudget j hj) hprevLevel hprev (hradStep j hj)
        convert hstepAt.2.1 using 1
  refine ⟨Ctheta, rfl, ?_⟩
  dsimp only [r, Mbar, c, Mass]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [Mbar] using hMbar0
  · simpa only [c] using hc0c
  · simpa only [r, c] using hbaseSourceZero
  · have hfirstRaw := hMassBudget ((N : ℤ) - 1) (by omega)
    calc
      Mass ((N : ℤ) - 1) ≤ C0 * b ((N : ℤ) - 1) * r ((N : ℤ) - 1) ^ (n : ℝ) := by
        simpa only [Mass, r] using hfirstRaw
      _ = Mbar ((N : ℤ) - 1) := (hMbar ((N : ℤ) - 1) (by omega)).symm
  · have hfirstRadius := hradStep ((N : ℤ) - 1) (by omega)
    have hidx : (N : ℤ) - 1 + 1 = N := by omega
    rw [hidx] at hfirstRadius
    exact hfirstRadius
  intro j hj
  let k : ℕ := (j - ((N : ℤ) - 1)).toNat
  have hk : (N : ℤ) - 1 + (k : ℤ) = j := by
    dsimp [k]
    omega
  simpa only [Mass, r, hk] using hMain k

/-- The displayed inductive step, with the preceding excess bound as the
induction hypothesis and all energy data restricted to the current cylinder. -/
private theorem iteration_inductive_step_from_local_data
    (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (b : ℤ → ℝ)
    (hb : ∀ k, (N : ℤ) - 1 ≤ k → 0 < b k)
    (hbratio : ∀ k, (N : ℤ) - 1 ≤ k →
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * b k ≤ b (k + 1) ∧
      b (k + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * b k)
    (j : ℤ) (hj : (N : ℤ) ≤ j)
    (u f : PParabolic.Space n × ℝ → ℝ) (H F : ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j))
    (z : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
      PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (d : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (hEnergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hpc) P z d)
    (hEquation : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hpc)
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val)) z d)
    (hInitialRep :
      (P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)))
    (hTerminalRep :
      (P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j))
    (hPbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)),
        0 ≤ P.interior t x ∧ P.interior t x ≤ H)
    (hfmeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)))
    (hfbnd : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        |f (y.1, y.2.val)| ≤ F)
    (hfnonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        0 ≤ f (y.1, y.2.val))
    (hMassBudget : ∀ (k : ℤ) (_hk : (N : ℤ) - 1 ≤ k),
      (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b k) k))
        (PParabolic.Boundary.Necessity.iterationTime (k - 1)) (PParabolic.Boundary.Necessity.iterationTime (k - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime k)) ≤
        C0 * b k * (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b k) k) ^ (n : ℝ))
    (Ctheta : ℝ)
    (hCtheta : Ctheta = Classical.choose
      (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
        n hn p hpc hp2 ((2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val)))
        (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos)))))
    (hprev : (∫ x in PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j),
      max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) -
        PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b
          (fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b k) k) ⟨j - 1, by omega⟩) 0) ≤
      ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b (j - 1)) (j - 1)))
        (PParabolic.Boundary.Necessity.iterationTime ((j - 1) - 1))
        (PParabolic.Boundary.Necessity.iterationTime ((j - 1) - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime (j - 1))) :
    let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    ∃ Ctheta : ℝ, Ctheta = Classical.choose hstep ∧
      let r : ℤ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b k) k
      let Mbar : ℤ → ℝ := fun k =>
        if k = (N : ℤ) - 2 then 0 else C0 * b k * r k ^ (n : ℝ)
      let c : {k : ℤ // (N : ℤ) - 2 ≤ k} → ℝ :=
        PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
      let Mass : ℤ → ℝ := fun k =>
        ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (r k))
          (PParabolic.Boundary.Necessity.iterationTime (k - 1)) (PParabolic.Boundary.Necessity.iterationTime (k - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime k)
      let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
      let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r j),
        max ((P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) x -
            c ⟨j - 1, by omega⟩) 0
      let cplus : ℝ := c ⟨j - 1, by omega⟩ + Ctheta *
        ((2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p.val) ^ (1 / (2 - p.val)))
      ((∫ x in PParabolic.euclideanBall (n := n) (r j),
        max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) ≤ Mass (j - 1) ∧
       Mass (j - 1) ≤ Mbar (j - 1) ∧
       cplus ≤ c ⟨j, by omega⟩ ∧
       r (j + 1) ≤ theta * r j ∧
       (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
        max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0) ≤ Mass j ∧
       (H ≤ c ⟨j - 1, by omega⟩ →
        (∫ x in PParabolic.euclideanBall (n := n) (r j),
          max (u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)) - c ⟨j - 1, by omega⟩) 0) = 0)) := by
  classical
  have hC0 : 0 ≤ C0 := iteration_budget_nonneg p.val C0 b j
    (hb j (by omega)) f hfnonneg (hMassBudget j (by omega))
  let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
  have htheta1 : theta < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    n hn p hpc hp2 theta htheta0 htheta1
  have hCthetaEq : Ctheta = Classical.choose hstep := by
    simpa only [theta, htheta0, htheta1] using hCtheta
  subst Ctheta
  let Ctheta : ℝ := Classical.choose hstep
  have hCtheta : 0 < Ctheta := (Classical.choose_spec hstep).1
  let r : ℤ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b k) k
  let Mbar : ℤ → ℝ := fun k =>
    if k = (N : ℤ) - 2 then 0 else C0 * b k * r k ^ (n : ℝ)
  let c : {k : ℤ // (N : ℤ) - 2 ≤ k} → ℝ :=
    PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
  let Mass : ℤ → ℝ := fun k =>
    ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall (n := n) (r k))
      (PParabolic.Boundary.Necessity.iterationTime (k - 1)) (PParabolic.Boundary.Necessity.iterationTime (k - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime k)
  have hr : ∀ k, (N : ℤ) - 1 ≤ k → 0 < r k := by
    intro k hk
    exact PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (b k) k (hb k hk)
  have hintr : ∀ k, (N : ℤ) - 1 ≤ k →
      r k ^ p.val = b k ^ (p.val - 2) * PParabolic.Capacity.Necessity.dyadicTime k := by
    intro k hk
    exact PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val (b k) k p.pos (hb k hk)
  obtain ⟨hc0, hmono, _hcpos, _hrecurrence, _hprefix⟩ :=
    iteration_recurrence_nonneg n N p.val C0 Ctheta b r
      hn hpc hp2 hC0 hCtheta hb hr hintr
  have hMbar : ∀ k, (N : ℤ) - 1 ≤ k →
      Mbar k = C0 * b k * r k ^ (n : ℝ) := by
    intro k hk
    have hkne : k ≠ (N : ℤ) - 2 := by omega
    simp [Mbar, hkne]
  have hcNonneg : 0 ≤ c ⟨j - 1, by omega⟩ := by
    have hbase : c ⟨(N : ℤ) - 2, by omega⟩ ≤ c ⟨j - 1, by omega⟩ := by
      apply hmono
      change (N : ℤ) - 2 ≤ j - 1
      omega
    change PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
        ⟨(N : ℤ) - 2, by omega⟩ ≤
      PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r ⟨j - 1, by omega⟩ at hbase
    rw [hc0] at hbase
    exact hbase
  let bShift : ℕ → ℝ := fun k => b ((N : ℤ) - 1 + (k : ℤ))
  have hbShift : ∀ k, 0 < bShift k := by intro k; apply hb; omega
  have hratioShift : ∀ k,
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * bShift k ≤ bShift (k + 1) ∧
      bShift (k + 1) ≤ ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * bShift k := by
    intro k
    have hh := hbratio ((N : ℤ) - 1 + (k : ℤ)) (by omega)
    have hk : ((N : ℤ) - 1 + (k : ℤ)) + 1 =
        (N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    change (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) *
        b ((N : ℤ) - 1 + (k : ℤ)) ≤ b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) ∧
      b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * b ((N : ℤ) - 1 + (k : ℤ))
    rw [← hk]
    exact hh
  have hrShift := PParabolic.Boundary.Internal.Necessity.intrinsic_radius_ratio_bounds ((N : ℤ) - 1) p.val p.pos hp2
    bShift hbShift hratioShift
  let k : ℕ := (j - ((N : ℤ) - 1)).toNat
  have hk : (N : ℤ) - 1 + (k : ℤ) = j := by dsimp [k]; omega
  have hk1 : (N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = j + 1 := by omega
  have hratio :
      PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)))
          ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) /
        PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + (k : ℤ)))
          ((N : ℤ) - 1 + (k : ℤ)) ≤ (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val)) := by
    simpa only [bShift, Nat.cast_add, Nat.cast_one] using (hrShift.1 k).2
  rw [hk, hk1] at hratio
  have hthetaEq : (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val)) = theta := rfl
  rw [hthetaEq] at hratio
  change r (j + 1) / r j ≤ theta at hratio
  have hjCurrent : (N : ℤ) - 1 ≤ j := by omega
  have hRadius : r (j + 1) ≤ theta * r j :=
    (div_le_iff₀ (hr j hjCurrent)).mp hratio
  have hMassPrev : Mass (j - 1) ≤ Mbar (j - 1) := by
    have hraw := hMassBudget (j - 1) (by omega)
    calc
      Mass (j - 1) ≤ C0 * b (j - 1) * r (j - 1) ^ (n : ℝ) := by
        simpa only [Mass, r] using hraw
      _ = Mbar (j - 1) := (hMbar (j - 1) (by omega)).symm
  have hprevMbar := hprev.trans hMassPrev
  have hStep := iteration_local_cylinder_step n N p C0 hn hpc hp2 hC0
    b hb j hjCurrent u f P z d hEnergy hEquation hInitialRep hTerminalRep H F
    hPbound hfmeas hfbnd hfnonneg (hMassBudget j (by omega)) hcNonneg
    hprevMbar hRadius
  refine ⟨Ctheta, rfl, ?_⟩
  dsimp only [r, Mbar, c, Mass]
  refine ⟨hprev, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Mbar] using hMassPrev
  · exact hStep.2.2.1
  · exact hRadius
  · exact hStep.2.1
  · exact hStep.2.2.2


private theorem iteration_dyadic_nat (k : ℕ) :
    PParabolic.Capacity.Necessity.dyadicTime (k : ℤ) = (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [PParabolic.Capacity.Necessity.dyadicTime]
  | succ k ih =>
      have h := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor ((k + 1 : ℕ) : ℤ)
      have hi : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hi, ih] at h
      rw [pow_succ]
      linarith

private theorem iteration_time_nat_tendsto :
    Tendsto (fun k : ℕ => PParabolic.Boundary.Necessity.iterationTime (k : ℤ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ => PParabolic.Capacity.Necessity.dyadicTime (k : ℤ)) atTop (𝓝 0) := by
    simpa only [iteration_dyadic_nat] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  simpa only [PParabolic.Boundary.Necessity.iterationTime, mul_zero] using hs.const_mul (-2)

private theorem iteration_ae_le_open {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (v : PParabolic.Space n → ℝ) (c : ℝ) (hv : ContinuousOn v D)
    (hae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v x ≤ c) :
    ∀ x ∈ D, v x ≤ c := by
  have he : (fun x => max (v x - c) 0) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
    filter_upwards [hae] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  have hc : ContinuousOn (fun x => max (v x - c) 0) D :=
    continuous_max.continuousOn.comp ((hv.sub continuousOn_const).prodMk continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hh := Measure.eqOn_open_of_ae_eq he hD hc continuousOn_const
  intro x hx
  have h := le_max_left (v x - c) 0
  have hz : max (v x - c) 0 = 0 := hh hx
  rw [hz] at h
  linarith


private theorem iteration_time_mono_local (j k : ℤ) (hjk : j ≤ k) :
    PParabolic.Boundary.Necessity.iterationTime j ≤ PParabolic.Boundary.Necessity.iterationTime k := by
  have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hdyad : PParabolic.Capacity.Necessity.dyadicTime k ≤ PParabolic.Capacity.Necessity.dyadicTime j := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hcast)
  unfold PParabolic.Boundary.Necessity.iterationTime
  linarith

private theorem iteration_time_int_tendsto : Tendsto PParabolic.Boundary.Necessity.iterationTime atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hevent : ∀ᶠ k : ℕ in atTop, a < PParabolic.Boundary.Necessity.iterationTime (k : ℤ) :=
      (tendsto_order.1 iteration_time_nat_tendsto).1 a ha
    obtain ⟨K,hK⟩ := eventually_atTop.1 hevent
    refine eventually_atTop.2 ⟨(K : ℤ), ?_⟩
    intro j hj
    exact (hK K le_rfl).trans_le (iteration_time_mono_local (K : ℤ) j hj)
  · intro a ha
    apply Eventually.of_forall
    intro j
    have hj : PParabolic.Boundary.Necessity.iterationTime j < 0 := by
      unfold PParabolic.Boundary.Necessity.iterationTime
      nlinarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j]
    exact hj.trans ha

private theorem iteration_source_mass_eventually_zero {n : ℕ} (N : ℕ) (p : ℝ) (b : ℤ → ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hzero : ∀ (j : ℤ), (N : ℤ) - 1 ≤ j →
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        -δ < y.2.val → f (y.1,y.2.val) = 0) :
    ∃ J : ℤ, ∀ j : ℤ, J ≤ j → (N : ℤ) - 1 ≤ j →
      (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) = 0 := by
  have hevent : ∀ᶠ k : ℕ in atTop, -δ < PParabolic.Boundary.Necessity.iterationTime (k : ℤ) :=
    (tendsto_order.1 iteration_time_nat_tendsto).1 (-δ) (by linarith)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hevent
  refine ⟨(K : ℤ) + 1, ?_⟩
  intro j hj hjN
  have htprev : -δ < PParabolic.Boundary.Necessity.iterationTime (j - 1) :=
    (hK K le_rfl).trans_le (iteration_time_mono_local (K : ℤ) (j - 1) (by omega))
  apply integral_eq_zero_of_ae
  filter_upwards [hzero j hjN] with y hy
  exact hy (htprev.trans y.2.property.1)


private theorem iteration_positive_integrable {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : Bornology.IsBounded D) (v : PParabolic.FunctionSpaces.ValueLp D) (u : PParabolic.Space n → ℝ)
    (hrep : (v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u) (c : ℝ) :
    Integrable (fun x => max (u x - c) 0) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let w : PParabolic.FunctionSpaces.ValueLp D := @Lp.const (PParabolic.Space n) ℝ _ 2 μ inferInstance hμ c
  have hw : (w : PParabolic.Space n → ℝ) =ᵐ[μ] fun _ => c :=
    @Lp.coeFn_const (PParabolic.Space n) ℝ _ 2 μ inferInstance hμ c
  have heq : (fun x => max (u x - c) 0) =ᵐ[μ]
      fun x => max ((v - w) x) 0 := by
    filter_upwards [hrep, Lp.coeFn_sub v w, hw] with x hv hs hc
    rw [← hv, hs]
    simp only [Pi.sub_apply, hc]
  have hi := @PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable n D hμ (v - w)
  exact hi.congr heq.symm

private theorem iteration_ae_of_excess_zero {n : ℕ} (D : Set (PParabolic.Space n))
    (u : PParabolic.Space n → ℝ) (c : ℝ)
    (hi : Integrable (fun x => max (u x - c) 0) (PParabolic.FunctionSpaces.spatialMeasure D))
    (hle : (∫ x in D, max (u x - c) 0) ≤ 0) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u x ≤ c := by
  have hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ max (u x - c) 0 :=
    Eventually.of_forall fun _ => le_max_right _ _
  have hz : (∫ x in D, max (u x - c) 0) = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  filter_upwards [hae] with x hx
  have hh := le_max_left (u x - c) 0
  rw [hx] at hh
  exact sub_nonpos.mp hh


theorem _root_.PParabolic.Boundary.Internal.Necessity.iteration_nested_balls_source
    (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (b : ℤ → ℝ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hbratio : ∀ j, (N : ℤ) - 1 ≤ j →
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * b j ≤ b (j + 1) ∧
      b (j + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * b j)
    (u f : PParabolic.Space n × ℝ → ℝ) (H F : ℝ)
    (P : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j))
    (z : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n)
          (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (d : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (hEnergy : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc) (P j hj) (z j hj) (d j hj))
    (hEquation : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
        (z j hj) (d j hj))
    (hInitialRep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ((P j hj) (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)))
    (hTerminalRep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ((P j hj) (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j))
    (htrace : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n)
        (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1)) ((N : ℤ) - 1))),
      u (x, PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2)) = 0)
    (hPbound : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n)
            (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)),
          0 ≤ (P j hj).interior t x ∧ (P j hj).interior t x ≤ H)
    (hfmeas : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)))
    (hfbnd : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        |f (y.1, y.2.val)| ≤ F)
    (hfnonneg : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        0 ≤ f (y.1, y.2.val))
    (hMassBudget : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤
        C0 * b j * (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j) ^ (n : ℝ))
    (hsum : Summable (fun j : {j : ℤ // (N : ℤ) - 1 ≤ j} => b j.val)) :
    let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    ∃ Ctheta : ℝ, Ctheta = Classical.choose hstep ∧
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
      let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
        PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
      let Mass : ℤ → ℝ := fun j =>
        ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)
      let C : ℝ := Ctheta * (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) +
        (2 : ℝ) ^ (1 / (2 - p.val)))
      c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧ Monotone c ∧
      (∀ j, 0 ≤ c j) ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
          max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0) ≤ Mass j) ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ ≤ C * ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val) ∧
      (∀ j : ℤ, PParabolic.Boundary.Necessity.iterationTime j < PParabolic.Boundary.Necessity.iterationTime (j + 1)) ∧
      Tendsto PParabolic.Boundary.Necessity.iterationTime atTop (𝓝 0) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℤ), (N : ℤ) - 1 ≤ j →
        ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
            -δ < y.2.val → f (y.1,y.2.val) = 0) →
        (∃ (J : ℤ) (hJN : (N : ℤ) - 1 ≤ J), ∀ (j : ℤ) (hj : J ≤ j),
          Mass j = 0 ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1))),
            u (x, PParabolic.Boundary.Necessity.iterationTime j) ≤ c ⟨j, by omega⟩)) ∧
        ((∃ D : Set (PParabolic.Space n × ℝ), IsOpen D ∧ (0,0) ∈ D ∧ ContinuousOn u D) →
          (∃ (J : ℤ) (hJN : (N : ℤ) - 1 ≤ J), ∀ (j : ℤ) (hj : J ≤ j),
            u (0, PParabolic.Boundary.Necessity.iterationTime j) ≤ c ⟨j, by omega⟩) ∧
          u (0,0) ≤ C * ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val)) := by
  classical
  have hC0 : 0 ≤ C0 := Wiener.Necessity.iteration_budget_nonneg p.val C0 b ((N : ℤ) - 1)
    (hb _ (by omega)) f (hfnonneg _ (by omega)) (hMassBudget _ (by omega))
  let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
  have htheta1 : theta < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    n hn p hpc hp2 theta htheta0 htheta1
  let Ctheta : ℝ := Classical.choose hstep
  have hCtheta : 0 < Ctheta := (Classical.choose_spec hstep).1
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
  let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
    PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
  let Mass : ℤ → ℝ := fun j =>
    ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall (n := n) (r j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)
  let C : ℝ := Ctheta * (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) +
    (2 : ℝ) ^ (1 / (2 - p.val)))
  have hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j := by
    intro j hj
    exact PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (b j) j (hb j hj)
  have hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p.val = b j ^ (p.val - 2) * PParabolic.Capacity.Necessity.dyadicTime j := by
    intro j hj
    exact PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val (b j) j p.pos (hb j hj)
  obtain ⟨hc0, hmono, hnonneg, _hrec, _hfinite, _hsums, hlevel⟩ :=
    Wiener.Necessity.iteration_tail_nonneg n N p.val C0 Ctheta b r
      hn hpc hp2 hC0 hCtheta hb hr hintr hsum
  obtain ⟨Cx, hCx, _hbase, hexcess⟩ :=
    Wiener.Necessity.iteration_excess_from_local_cylinders n N p C0 hn hpc hp2 b hb hbratio
      u f H F P z d hEnergy hEquation hInitialRep hTerminalRep htrace hPbound
      hfmeas hfbnd hfnonneg hMassBudget
  have hCx' : Cx = Ctheta := by simpa only [Ctheta, hstep, theta, htheta0, htheta1] using hCx
  subst Cx
  have hexcess' : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
        max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0) ≤ Mass j := by
    simpa only [r,c,Mass] using hexcess
  refine ⟨Ctheta, rfl, ?_⟩
  dsimp only [r,c,Mass,C]
  refine ⟨hc0,hmono,hnonneg,hexcess',?_,Wiener.Necessity.iteration_source_time_strict,
    Wiener.Necessity.iteration_time_int_tendsto,?_⟩
  · simpa only [c,C] using hlevel
  · intro hvanish
    obtain ⟨δ,hδ,hzero⟩ := hvanish
    obtain ⟨Jmass,hMassZero⟩ := Wiener.Necessity.iteration_source_mass_eventually_zero N p.val b f δ hδ hzero
    have hmassAE : ∀ (j : ℤ) (hjN : (N : ℤ) - 1 ≤ j), Jmass ≤ j →
        Mass j = 0 ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1))),
          u (x, PParabolic.Boundary.Necessity.iterationTime j) ≤ c ⟨j, by omega⟩) := by
      intro j hjN hjmass
      have hmass : Mass j = 0 := by
        simpa only [Mass,r] using hMassZero j hjmass hjN
      have hjnext : (N : ℤ) - 1 ≤ j + 1 := by omega
      let v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (r (j + 1))) :=
        (P (j + 1) hjnext) (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j + 1 - 1))
          (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j + 1)))))
      have hrep : (v : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1)))]
          fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j) := by
        have hh := hInitialRep (j + 1) hjnext
        simpa only [v,r, add_sub_cancel_right] using hh
      have hint := Wiener.Necessity.iteration_positive_integrable
        (PParabolic.euclideanBall (n := n) (r (j + 1)))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (r (j + 1))) v
        (fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j)) hrep (c ⟨j, by omega⟩)
      have hzeroExcess : (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
          max (u (x, PParabolic.Boundary.Necessity.iterationTime j) - c ⟨j, by omega⟩) 0) ≤ 0 := by
        calc
          _ ≤ Mass j := hexcess' j hjN
          _ = 0 := hmass
      have hae := Wiener.Necessity.iteration_ae_of_excess_zero
        (PParabolic.euclideanBall (n := n) (r (j + 1))) (fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j))
        (c ⟨j, by omega⟩) hint hzeroExcess
      exact ⟨hmass,hae⟩
    let J0 : ℤ := max Jmass ((N : ℤ) - 1)
    have hJ0N : (N : ℤ) - 1 ≤ J0 := le_max_right _ _
    have hJ0M : Jmass ≤ J0 := le_max_left _ _
    refine ⟨⟨J0,hJ0N,?_⟩, ?_⟩
    · intro j hj
      exact hmassAE j (hJ0N.trans hj) (hJ0M.trans hj)
    · intro hcontinuous
      obtain ⟨D,hDo,h0,hcont⟩ := hcontinuous
      let Ftime : ℝ → PParabolic.Space n × ℝ := fun t => (0,t)
      have hFtime : Continuous Ftime := continuous_const.prodMk continuous_id
      have hopen : IsOpen (Ftime ⁻¹' D) := hDo.preimage hFtime
      have htime0 : (0 : ℝ) ∈ Ftime ⁻¹' D := h0
      obtain ⟨K,hK⟩ := eventually_atTop.1
        (Wiener.Necessity.iteration_time_nat_tendsto.eventually (hopen.mem_nhds htime0))
      let J : ℤ := max J0 (K : ℤ)
      have hJN : (N : ℤ) - 1 ≤ J := hJ0N.trans (le_max_left _ _)
      have hJM : Jmass ≤ J := hJ0M.trans (le_max_left _ _)
      have hJK : (K : ℤ) ≤ J := le_max_right _ _
      have htail : ∀ (j : ℤ) (hj : J ≤ j),
          u (0, PParabolic.Boundary.Necessity.iterationTime j) ≤ c ⟨j, by omega⟩ := by
        intro j hj
        have hjN : (N : ℤ) - 1 ≤ j := hJN.trans hj
        have hj0 : 0 ≤ j := by have := hJK.trans hj; omega
        have hjNat : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
        have hk : K ≤ j.toNat := by have := hJK.trans hj; omega
        have hDj : (0, PParabolic.Boundary.Necessity.iterationTime j) ∈ D := by
          have hh := hK j.toNat hk
          simpa only [Ftime, Set.mem_preimage, hjNat] using hh
        have hae := (hmassAE j hjN (hJM.trans hj)).2
        have hjnext : (N : ℤ) - 1 ≤ j + 1 := by omega
        let S : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) (r (j + 1)) ∩
          (fun x : PParabolic.Space n => (x, PParabolic.Boundary.Necessity.iterationTime j)) ⁻¹' D
        have hSopen : IsOpen S := (PParabolic.Analysis.isOpen_euclideanBall (n := n) (r (j + 1))).inter
          (hDo.preimage (continuous_id.prodMk continuous_const))
        have hScont : ContinuousOn (fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j)) S :=
          hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => hx.2)
        have hSae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure S,
            u (x, PParabolic.Boundary.Necessity.iterationTime j) ≤ c ⟨j, by omega⟩ :=
          hae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
        have hSzero : (0 : PParabolic.Space n) ∈ S := by
          constructor
          · change PParabolic.spatialLength (0 : PParabolic.Space n) < r (j + 1)
            simpa [PParabolic.spatialLength] using hr (j + 1) hjnext
          · exact hDj
        exact Wiener.Necessity.iteration_ae_le_open S hSopen _ _ hScont hSae 0 hSzero
      have hpoint : u (0,0) ≤ C * ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val := by
        have hcontAt : ContinuousAt u (0,0) := hcont.continuousAt (hDo.mem_nhds h0)
        have hpair : Tendsto (fun k : ℕ => ((0 : PParabolic.Space n), PParabolic.Boundary.Necessity.iterationTime (k : ℤ)))
            atTop (𝓝 ((0 : PParabolic.Space n), (0 : ℝ))) := by
          simpa only [nhds_prod_eq] using
            (tendsto_const_nhds.prodMk Wiener.Necessity.iteration_time_nat_tendsto)
        have hlim : Tendsto (fun k : ℕ => u (0, PParabolic.Boundary.Necessity.iterationTime (k : ℤ))) atTop
            (𝓝 (u (0,0))) := hcontAt.tendsto.comp hpair
        apply le_of_tendsto hlim
        obtain ⟨K',hK'⟩ := exists_nat_gt J
        filter_upwards [eventually_ge_atTop K'] with k hk
        have hj : J ≤ (k : ℤ) := le_trans hK'.le (by exact_mod_cast hk)
        have hn' : (N : ℤ) - 1 ≤ (k : ℤ) := hJN.trans hj
        exact (htail (k : ℤ) hj).trans (hlevel (k : ℤ) hn')
      refine ⟨⟨J,hJN,?_⟩, ?_⟩
      · exact htail
      · simpa only [C] using hpoint

private theorem iteration_source_free_tail
    (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (b : ℤ → ℝ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hbratio : ∀ j, (N : ℤ) - 1 ≤ j →
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * b j ≤ b (j + 1) ∧
      b (j + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * b j)
    (u f : PParabolic.Space n × ℝ → ℝ) (H F : ℝ)
    (P : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j))
    (z : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n)
          (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (d : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)))
    (hEnergy : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc) (P j hj) (z j hj) (d j hj))
    (hEquation : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
        (z j hj) (d j hj))
    (hInitialRep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ((P j hj) (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime (j - 1)))
    (hTerminalRep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ((P j hj) (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right (PParabolic.Boundary.Necessity.iterationTime (j - 1))
        (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)))) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))]
        fun x => u (x, PParabolic.Boundary.Necessity.iterationTime j))
    (htrace : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n)
        (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1)) ((N : ℤ) - 1))),
      u (x, PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2)) = 0)
    (hPbound : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n)
            (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j)),
          0 ≤ (P j hj).interior t x ∧ (P j hj).interior t x ≤ H)
    (hfmeas : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)))
    (hfbnd : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        |f (y.1, y.2.val)| ≤ F)
    (hfnonneg : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        0 ≤ f (y.1, y.2.val))
    (hMassBudget : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤
        C0 * b j * (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j) ^ (n : ℝ))
    (hsum : Summable (fun j : {j : ℤ // (N : ℤ) - 1 ≤ j} => b j.val)) :
    let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    ∃ Ctheta : ℝ, Ctheta = Classical.choose hstep ∧
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
      let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
        PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
      let Mass : ℤ → ℝ := fun j =>
        ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)
      let C : ℝ := Ctheta * (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) +
        (2 : ℝ) ^ (1 / (2 - p.val)))
      (∀ j : ℤ, PParabolic.Boundary.Necessity.iterationTime j < PParabolic.Boundary.Necessity.iterationTime (j + 1)) ∧
      Tendsto PParabolic.Boundary.Necessity.iterationTime atTop (𝓝 0) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℤ), (N : ℤ) - 1 ≤ j →
        ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
            -δ < y.2.val → f (y.1,y.2.val) = 0) →
        (∃ (J : ℤ) (hJN : (N : ℤ) - 1 ≤ J), ∀ (j : ℤ) (hj : J ≤ j),
          Mass j = 0 ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1))),
            u (x, PParabolic.Boundary.Necessity.iterationTime j) ≤ c ⟨j, by omega⟩)) ∧
        ((∃ D : Set (PParabolic.Space n × ℝ), IsOpen D ∧ (0,0) ∈ D ∧ ContinuousOn u D) →
          (∃ (J : ℤ) (hJN : (N : ℤ) - 1 ≤ J), ∀ (j : ℤ) (hj : J ≤ j),
            u (0, PParabolic.Boundary.Necessity.iterationTime j) ≤ c ⟨j, by omega⟩) ∧
          u (0,0) ≤ C * ∑' k : {k : ℤ // (N : ℤ) - 1 ≤ k}, b k.val)) := by
  obtain ⟨Ctheta,hCtheta,_hc0,_hmono,_hnonneg,_hexcess,_hlevel,htime,htend,htail⟩ :=
    PParabolic.Boundary.Internal.Necessity.iteration_nested_balls_source n N p C0 hn hpc hp2 b hb hbratio
      u f H F P z d hEnergy hEquation hInitialRep hTerminalRep htrace hPbound
      hfmeas hfbnd hfnonneg hMassBudget hsum
  exact ⟨Ctheta,hCtheta,htime,htend,htail⟩

end Wiener.Necessity
end
