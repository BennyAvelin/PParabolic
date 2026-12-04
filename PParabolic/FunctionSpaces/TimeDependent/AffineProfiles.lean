/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.UniformPartition
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Continuous affine interpolation of arbitrary knots on the closed source interval.
The finite ramp sum agrees with the source affine formula on every closed cell. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace Wiener.Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem sum_jumps_before {K : ℕ} (u : Fin (K + 1) → E)
    (j : Fin (K + 1)) :
    (∑ i : Fin K, if i.val < j.val then u i.succ - u i.castSucc else 0) =
      u j - u 0 := by
  induction K with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp only [Fin.sum_univ_zero, sub_self]
  | succ K ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, sub_self]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        Nat.succ_lt_succ_iff]
      simp only [Fin.castSucc_succ]
      rw [ih (fun i => u i.succ) j]
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
      abel

/-- The literal clipped linear ramp for a single uniform cell. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : ℝ :=
  min (max (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) 0)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K

/-- Affine interpolation, defined on the entire closed interval by a finite ramp sum. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineProfile {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : E :=
  u 0 + ∑ k : Fin K, PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp hbt hK k t • (u k.succ - u k.castSucc)

private theorem uniformTime_mono {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) {i j : Fin (K + 1)} (hij : i.val ≤ j.val) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK i).val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hij) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le) _

private theorem uniformRamp_of_cell {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k i : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp hbt hK i t =
      if i.val < k.val then 1 else
        if i = k then (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) /
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K else 0 := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp
  by_cases hik : i.val < k.val
  · rw [if_pos hik]
    have hin : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK i.succ).val ≤
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val :=
      uniformTime_mono hbt hK (Nat.succ_le_of_lt hik)
    have hlen := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK i
    rw [max_eq_left (by linarith only [hin, hl, hlen, hh]),
      min_eq_right (by linarith only [hin, hl, hlen]), div_self (ne_of_gt hh)]
  · rw [if_neg hik]
    by_cases he : i = k
    · subst i
      rw [if_pos rfl, max_eq_left (sub_nonneg.mpr hl),
        min_eq_left (by linarith only [hr, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k])]
    · rw [if_neg he]
      have hki : k.val < i.val := by
        have hne : i.val ≠ k.val := fun h => he (Fin.ext h)
        omega
      have hin : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val ≤
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK i.castSucc).val :=
        uniformTime_mono hbt hK (Nat.succ_le_of_lt hki)
      rw [max_eq_right (by linarith only [hr, hin]), min_eq_left hh.le, zero_div]

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t =
      (1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
        u k.castSucc +
      ((t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
        u k.succ := by
  let θ := (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  have hsum : (∑ i : Fin K, PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp hbt hK i t • (u i.succ - u i.castSucc)) =
      (∑ i : Fin K, if i.val < k.val then u i.succ - u i.castSucc else 0) +
        θ • (u k.succ - u k.castSucc) := by
    have hs : (∑ i : Fin K, if k = i then θ • (u i.succ - u i.castSucc) else 0) =
        θ • (u k.succ - u k.castSucc) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Wiener.Evolution.uniformRamp_of_cell hbt hK k i t hl hr]
    by_cases hik : i.val < k.val
    · have hne : k ≠ i := by intro he; subst i; exact (Nat.lt_irrefl _ hik)
      simp only [hik, ↓reduceIte, one_smul, hne, add_zero]
    · by_cases he : i = k
      · subst i
        simp only [Nat.lt_irrefl, ↓reduceIte, zero_add, θ]
      · have hne : k ≠ i := Ne.symm he
        simp only [hik, he, hne, ↓reduceIte, zero_smul, add_zero]
  unfold PParabolic.FunctionSpaces.Internal.Evolution.affineProfile
  rw [hsum]
  have hj := Wiener.Evolution.sum_jumps_before u k.castSucc
  simp only [Fin.val_castSucc] at hj
  rw [hj]
  change u 0 + (u k.castSucc - u 0 + θ • (u k.succ - u k.castSucc)) =
    (1 - θ) • u k.castSucc + θ • u k.succ
  rw [sub_smul, one_smul, smul_sub]
  abel


private theorem exists_unit_cell (N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ ((N + 1 : ℕ) : ℝ)) :
    ∃ k : Fin (N + 1), (k.val : ℝ) ≤ x ∧ x ≤ (k.val : ℝ) + 1 := by
  induction N with
  | zero =>
    exact ⟨0, by simpa only [Fin.val_zero, Nat.cast_zero] using hx, by simpa only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_one] using hu⟩
  | succ N ih =>
    by_cases h : x ≤ ((N + 1 : ℕ) : ℝ)
    · obtain ⟨k, hk⟩ := ih h
      exact ⟨k.castSucc, hk⟩
    · refine ⟨Fin.last (N + 1), ?_, ?_⟩
      · exact (lt_of_not_ge h).le
      · simpa only [Fin.val_last, Nat.cast_add, Nat.cast_one] using hu

/-- Every time, including both endpoints, lies in a closed uniform cell. -/
private theorem exists_uniform_closed_cell {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ∃ k : Fin K, (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hx : 0 ≤ (t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K :=
    div_nonneg (sub_nonneg.mpr t.property.1) hh.le
  have hu : (t.val - b) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K ≤ (K : ℝ) := by
    rw [div_le_iff₀ hh, mul_comm, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count hK]
    exact sub_le_sub_right t.property.2 b
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  obtain ⟨k, hl, hr⟩ := exists_unit_cell N hx hu
  refine ⟨k, ?_, ?_⟩
  · have hmul := (le_div_iff₀ hh).mp hl
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc]
    linarith only [hmul]
  · have hmul := (div_le_iff₀ hh).mp hr
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith only [hmul]

private theorem continuous_uniformRamp {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k : Fin K) : Continuous (PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp hbt hK k) := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp
  exact (((continuous_subtype_val.sub continuous_const).max continuous_const).min
    continuous_const).div_const _

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) : Continuous (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u) := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.affineProfile
  exact continuous_const.add (continuous_finsetSum _ fun k _ =>
    (Wiener.Evolution.continuous_uniformRamp hbt hK k).smul continuous_const)

/-- The actual continuous path, with the literal ramp sum as its value function. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.affinePath {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) : ContinuousMap (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) E :=
  ⟨PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u, PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_knot {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) (j : Fin (K + 1)) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j) = u j := by
  have hh : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K ≠ 0 := ne_of_gt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)
  refine Fin.lastCases ?_ (fun k => ?_) j
  · let k : Fin K := ⟨K - 1, by omega⟩
    have hk : k.succ = Fin.last K := by apply Fin.ext; dsimp [k]; omega
    rw [← hk, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k _
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k).le le_rfl,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub, div_self hh]
    simp only [sub_self, zero_smul, one_smul, zero_add]
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k _ le_rfl
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k).le]
    simp only [sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_initial {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u 0 := by
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero hbt hK, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_knot]

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_terminal {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = u (Fin.last K) := by
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_last hbt hK, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_knot]

/-- A supplied uniform knot bound is preserved, with coefficient exactly one. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) {B : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ B) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t‖ ≤ B := by
  obtain ⟨k, hl, hr⟩ := Wiener.Evolution.exists_uniform_closed_cell hbt hK t
  let θ := (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
  have hθ1 : θ ≤ 1 := by
    apply (div_le_one (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)).mpr
    linarith only [hr, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k t hl hr]
  change ‖(1 - θ) • u k.castSucc + θ • u k.succ‖ ≤ B
  calc
    _ ≤ ‖(1 - θ) • u k.castSucc‖ + ‖θ • u k.succ‖ := norm_add_le _ _
    _ = (1 - θ) * ‖u k.castSucc‖ + θ * ‖u k.succ‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
        Real.norm_of_nonneg hθ]
    _ ≤ (1 - θ) * B + θ * B :=
      add_le_add (mul_le_mul_of_nonneg_left (hu _) (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left (hu _) hθ)
    _ = B := by ring

/-- If every node satisfies a predicate closed under addition and nonnegative
scalar multiplication, then the affine interpolant satisfies it at every point
of the closed time interval. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.mem_cone_affineProfile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) (P : E → Prop)
    (hsmul : ∀ (c : ℝ) (x : E), 0 ≤ c → P x → P (c • x))
    (hadd : ∀ x y : E, P x → P y → P (x + y))
    (hu : ∀ j, P (u j)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      P (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t) := by
  intro t
  obtain ⟨k, hl, hr⟩ := Wiener.Evolution.exists_uniform_closed_cell hbt hK t
  let θ := (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) /
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
  have hθ1 : θ ≤ 1 := by
    apply (div_le_one (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)).mpr
    linarith only [hr, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k t hl hr]
  apply hadd
  · exact hsmul _ _ (by linarith only [hθ1]) (hu k.castSucc)
  · exact hsmul _ _ hθ (hu k.succ)


/-- The additive formula for the affine profile on each closed uniform cell. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_left_add {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t = u k.castSucc +
      ((t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
        (u k.succ - u k.castSucc) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k t hl hr, sub_smul, one_smul, smul_sub]
  abel

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affinePath_eq_on_cell {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t =
      (1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
        u k.castSucc +
      ((t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
        u k.succ :=
  PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k t hl hr

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affinePath_knot {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) (j : Fin (K + 1)) :
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j) = u j :=
  PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_knot hbt hK u j

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affinePath_initial {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) :
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u 0 :=
  PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_initial hbt hK u

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affinePath_terminal {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) :
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = u (Fin.last K) :=
  PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_terminal hbt hK u

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_affinePath_le {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) {B : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ B) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t‖ ≤ B :=
  PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt hK u hu t


end Wiener.Evolution
end
