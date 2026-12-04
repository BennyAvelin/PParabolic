/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


/-! The unique infinite intrinsic recurrence and its finite restrictions. -/
public section
namespace Wiener.Necessity

/-- The increment added when passing from integer index `j - 1` to `j`. -/
@[expose] noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.intrinsicIncrement (n N : ℕ) (p C0 Cθ : ℝ)
    (b r : ℤ → ℝ) (j : {j : ℤ // (N : ℤ) - 1 ≤ j}) : ℝ :=
  Cθ * ((if j.val = (N : ℤ) - 1 then 0
    else C0 * b (j.val - 1) * r (j.val - 1) ^ (n : ℝ)) ^
      (p / (p + n * (p - 2))) *
      (2 * PParabolic.Capacity.Necessity.dyadicTime j.val) ^ (-(n : ℝ) / (p + n * (p - 2))) +
    (2 * PParabolic.Capacity.Necessity.dyadicTime j.val / r j.val ^ p) ^ (1 / (2 - p)))

/-- The sequence starts at zero and uses the increment at integer index
`N - 1 + k` at position `k + 1`. -/
@[expose] noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat (n N : ℕ) (p C0 Cθ : ℝ)
    (b r : ℤ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat n N p C0 Cθ b r k +
      PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r
        ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩

/-- The sequence indexed by all integers `j ≥ N - 2`. -/
@[expose] noncomputable def _root_.PParabolic.Boundary.Necessity.intrinsicSequence (n N : ℕ) (p C0 Cθ : ℝ)
    (b r : ℤ → ℝ) (j : {j : ℤ // (N : ℤ) - 2 ≤ j}) : ℝ :=
  PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat n N p C0 Cθ b r (j.val - ((N : ℤ) - 2)).toNat

theorem _root_.PParabolic.Boundary.Internal.Necessity.intrinsicSequence_zero (n N : ℕ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ) :
    PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨(N : ℤ) - 2, by omega⟩ = 0 := by
  simp only [PParabolic.Boundary.Necessity.intrinsicSequence, sub_self, Int.toNat_zero, PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat]

theorem _root_.PParabolic.Boundary.Internal.Necessity.intrinsicSequence_step (n N : ℕ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) :
    PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨j, by omega⟩ =
      PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨j - 1, by omega⟩ +
        PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r ⟨j, hj⟩ := by
  let k := (j - ((N : ℤ) - 1)).toNat
  have hk : (k : ℤ) = j - ((N : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
  have hc : (j - ((N : ℤ) - 2)).toNat = k + 1 := by omega
  have hp : (j - 1 - ((N : ℤ) - 2)).toNat = k := by omega
  have hi : PParabolic.Capacity.Internal.Necessity.sourceIndex N k = j := by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega
  simp only [PParabolic.Boundary.Necessity.intrinsicSequence, hc, hp, PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat]
  congr 1
  congr 1
  exact Subtype.ext hi

/-- Assuming `hd0` and `hd`, the initial value and recurrence determine `d` on
all integers `j ≥ N - 2`. -/
private theorem intrinsicSequence_unique (n N : ℕ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (d : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ)
    (hd0 : d ⟨(N : ℤ) - 2, by omega⟩ = 0)
    (hd : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      d ⟨j, by omega⟩ = d ⟨j - 1, by omega⟩ +
        PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r ⟨j, hj⟩) :
    d = PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r := by
  funext j
  suffices ∀ k, ∀ x : {j : ℤ // (N : ℤ) - 2 ≤ j},
      (x.val - ((N : ℤ) - 2)).toNat = k →
      d x = PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r x by
    exact this _ j rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hc : ((x.val - ((N : ℤ) - 2)).toNat : ℤ) = x.val - ((N : ℤ) - 2) :=
      Int.toNat_of_nonneg (by have := x.property; omega)
    have he : x = ⟨(N : ℤ) - 2, by omega⟩ := by
      apply Subtype.ext
      change x.val = (N : ℤ) - 2
      omega
    rw [he, hd0, PParabolic.Boundary.Internal.Necessity.intrinsicSequence_zero]
  | succ k ih =>
    intro x hx
    have hc : ((x.val - ((N : ℤ) - 2)).toNat : ℤ) = x.val - ((N : ℤ) - 2) :=
      Int.toNat_of_nonneg (by have := x.property; omega)
    have hj : (N : ℤ) - 1 ≤ x.val := by omega
    let y : {j : ℤ // (N : ℤ) - 2 ≤ j} := ⟨x.val - 1, by omega⟩
    have hy : (y.val - ((N : ℤ) - 2)).toNat = k := by dsimp [y]; omega
    calc
      d x = d y + PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r ⟨x.val, hj⟩ := hd x.val hj
      _ = PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r y +
          PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r ⟨x.val, hj⟩ := by rw [ih y hy]
      _ = PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r x :=
        (PParabolic.Boundary.Internal.Necessity.intrinsicSequence_step n N p C0 Cθ b r x.val hj).symm

/-- On the interval from `N - 2` to `J`, the infinite sequence agrees with the
finite recurrence defined by `intrinsicLevels`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.intrinsicSequence_prefix (n N : ℕ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J)
    (j : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J}) :
    PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨j.val, j.property.1⟩ =
      PParabolic.Capacity.Internal.Necessity.intrinsicLevels (n : ℝ) p C0 Cθ ((N : ℤ) - 1)
        (fun i : Fin (PParabolic.Capacity.Internal.Necessity.sourceCount N J) => b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val))
        (fun i : Fin (PParabolic.Capacity.Internal.Necessity.sourceCount N J) => r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val))
        (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ j) := by
  let K := PParabolic.Capacity.Internal.Necessity.sourceCount N J
  let B : Fin K → ℝ := fun i => b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  let R : Fin K → ℝ := fun i => r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val)
  have h : ∀ m : Fin (K + 1),
      PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat n N p C0 Cθ b r m.val =
        PParabolic.Capacity.Internal.Necessity.intrinsicLevels (n : ℝ) p C0 Cθ ((N : ℤ) - 1) B R m := by
    intro m
    induction m using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hM : (if PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val = (N : ℤ) - 1 then 0
          else C0 * b (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val - 1) * r (PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val - 1) ^ (n : ℝ)) =
          PParabolic.Capacity.Internal.Necessity.previousMass (n : ℝ) C0 B R i := by
        unfold PParabolic.Capacity.Internal.Necessity.previousMass PParabolic.Capacity.Internal.Necessity.preceding
        simp only [Fin.val_castSucc]
        by_cases hi : 0 < i.val
        · have hj : PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val ≠ (N : ℤ) - 1 := by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega
          rw [if_neg hj, dif_pos hi]
          have he : PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val - 1 = PParabolic.Capacity.Internal.Necessity.sourceIndex N (i.val - 1) := by
            unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
            omega
          rw [he]
        · have hj : PParabolic.Capacity.Internal.Necessity.sourceIndex N i.val = (N : ℤ) - 1 := by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega
          rw [if_pos hj, dif_neg hi]
      rw [PParabolic.Capacity.Internal.Necessity.intrinsicLevels_succ]
      change PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat n N p C0 Cθ b r (i.val + 1) = _
      simp only [Fin.val_castSucc] at ih
      rw [PParabolic.Boundary.Internal.Necessity.intrinsicSequenceNat, ih]
      congr 1
      unfold PParabolic.Boundary.Internal.Necessity.intrinsicIncrement
      rw [hM]
      rfl
  exact h (PParabolic.Capacity.Internal.Necessity.originalPosition N J hJ j)

/-- Assuming `hJ`, the initial value `hd0`, and recurrence relation `hd`, every
finite recurrence witness is the restriction of `intrinsicSequence`. -/
private theorem intrinsicSequence_finite_unique (n N : ℕ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J)
    (d : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} → ℝ)
    (hd0 : d ⟨(N : ℤ) - 2, by omega⟩ = 0)
    (hd : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) (hjJ : j ≤ J),
      d ⟨j, by omega⟩ = d ⟨j - 1, by omega⟩ +
        PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r ⟨j, hj⟩) :
    d = fun j => PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨j.val, j.property.1⟩ := by
  funext j
  suffices ∀ k, ∀ x : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J},
      (x.val - ((N : ℤ) - 2)).toNat = k →
      d x = PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨x.val, x.property.1⟩ by
    exact this _ j rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hc : ((x.val - ((N : ℤ) - 2)).toNat : ℤ) = x.val - ((N : ℤ) - 2) :=
      Int.toNat_of_nonneg (by have := x.property; omega)
    have he : x = ⟨(N : ℤ) - 2, by omega⟩ := by
      apply Subtype.ext
      change x.val = (N : ℤ) - 2
      omega
    rw [he, hd0, PParabolic.Boundary.Internal.Necessity.intrinsicSequence_zero]
  | succ k ih =>
    intro x hx
    have hc : ((x.val - ((N : ℤ) - 2)).toNat : ℤ) = x.val - ((N : ℤ) - 2) :=
      Int.toNat_of_nonneg (by have := x.property; omega)
    have hj : (N : ℤ) - 1 ≤ x.val := by omega
    have hjJ := x.property.2
    let y : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} := ⟨x.val - 1, by omega⟩
    have hy : (y.val - ((N : ℤ) - 2)).toNat = k := by dsimp [y]; omega
    calc
      d x = d y + PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r ⟨x.val, hj⟩ := hd x.val hj hjJ
      _ = PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨y.val, y.property.1⟩ +
          PParabolic.Boundary.Internal.Necessity.intrinsicIncrement n N p C0 Cθ b r ⟨x.val, hj⟩ := by rw [ih y hy]
      _ = PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r ⟨x.val, x.property.1⟩ :=
        (PParabolic.Boundary.Internal.Necessity.intrinsicSequence_step n N p C0 Cθ b r x.val hj).symm

/-- Under the stated positivity and scale hypotheses, the sequence on all
integers `j ≥ N - 2` is nonnegative, monotone, satisfies the recurrence, and
obeys the sum bound on every finite interval. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.infinite_intrinsic_recurrence_original
    (n N : ℕ) (p C0 Cθ : ℝ) (b r : ℤ → ℝ)
    (hn : 2 ≤ n) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p)
    (hp : p < 2) (hC0 : 0 < C0) (hCθ : 0 < Cθ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j)
    (hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p = b j ^ (p - 2) * PParabolic.Capacity.Necessity.dyadicTime j) :
    let c := PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r
    c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧ Monotone c ∧
      (∀ j, 0 ≤ c j) ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Cθ *
          ((if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
            (p / (p + n * (p - 2))) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) / (p + n * (p - 2))) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p) ^ (1 / (2 - p)))) ∧
      (∀ (J : ℤ) (_hJ : (N : ℤ) - 1 ≤ J) (j : ℤ)
        (_hj0 : (N : ℤ) - 1 ≤ j) (_hj1 : j ≤ J),
        c ⟨j, by omega⟩ ≤
          Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
            ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k) := by
  let c := PParabolic.Boundary.Necessity.intrinsicSequence n N p C0 Cθ b r
  have hfinite : ∀ (J : ℤ) (hJ : (N : ℤ) - 1 ≤ J),
      ∃ d : {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J} → ℝ,
        d = (fun j => c ⟨j.val, j.property.1⟩) ∧ Monotone d ∧
        ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) (hjJ : j ≤ J),
          d ⟨j, by omega⟩ ≤
            Cθ * (C0 ^ (p / (p + n * (p - 2))) + (2 : ℝ) ^ (1 / (2 - p))) *
              ∑ k ∈ Finset.Icc ((N : ℤ) - 1) j, b k := by
    intro J hJ
    obtain ⟨d, hd0, hmono, hd⟩ := PParabolic.Capacity.Internal.Necessity.finite_intrinsic_recurrence_original n N J p C0 Cθ b r
      hn hpc hp hJ hC0 hCθ (fun j hj _ => hb j hj)
      (fun j hj _ => hr j hj) (fun j hj _ => hintr j hj)
    refine ⟨d, Wiener.Necessity.intrinsicSequence_finite_unique n N p C0 Cθ b r J hJ d hd0
      (fun j hj hjJ => (hd j hj hjJ).1), hmono, fun j hj hjJ => (hd j hj hjJ).2⟩
  have hmono : Monotone c := by
    intro j k hjk
    let J := max ((N : ℤ) - 1) k.val
    have hJ : (N : ℤ) - 1 ≤ J := le_max_left _ _
    have hkJ : k.val ≤ J := le_max_right _ _
    have hjJ : j.val ≤ J := le_trans hjk hkJ
    obtain ⟨d, he, hm, _⟩ := hfinite J hJ
    have hh := hm (show (⟨j.val, j.property, hjJ⟩ :
        {j : ℤ // (N : ℤ) - 2 ≤ j ∧ j ≤ J}) ≤ ⟨k.val, k.property, hkJ⟩ from hjk)
    rw [he] at hh
    exact hh
  refine ⟨PParabolic.Boundary.Internal.Necessity.intrinsicSequence_zero n N p C0 Cθ b r, hmono, ?_, ?_, ?_⟩
  · intro j
    have hh := hmono (show (⟨(N : ℤ) - 2, by omega⟩ :
      {j : ℤ // (N : ℤ) - 2 ≤ j}) ≤ j from j.property)
    rw [show c ⟨(N : ℤ) - 2, by omega⟩ = 0 from
      PParabolic.Boundary.Internal.Necessity.intrinsicSequence_zero n N p C0 Cθ b r] at hh
    exact hh
  · intro j hj
    exact PParabolic.Boundary.Internal.Necessity.intrinsicSequence_step n N p C0 Cθ b r j hj
  · intro J hJ j hj hjJ
    obtain ⟨d, he, _, hbnd⟩ := hfinite J hJ
    have hh := hbnd j hj hjJ
    rw [he] at hh
    exact hh

end Wiener.Necessity
