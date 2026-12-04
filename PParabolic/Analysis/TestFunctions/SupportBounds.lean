/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain

/-! Compact-support bounds and integral profiles for space-time tests. -/

public section

open MeasureTheory Set
open scoped Topology ContDiff

namespace PParabolic.Analysis

/-- A compactly supported space-time function vanishes above some time. -/
theorem exists_future_time_forall_eq_zero {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ) (b : ℝ) :
    ∃ T : ℝ, b < T ∧ ∀ x s, T ≤ s → φ (x, s) = 0 := by
  let K : Set ℝ := Prod.snd '' tsupport φ
  have hK : IsCompact K := hcφ.isCompact.image continuous_snd
  obtain ⟨M, hM⟩ := hK.bddAbove
  refine ⟨max b M + 1, ?_, ?_⟩
  · exact (le_max_left b M).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · intro x s hTs
    by_contra hφ
    have hmem : (x, s) ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hφ)
    have hsM : s ≤ M := hM ⟨(x, s), hmem, rfl⟩
    have hMs : M < s := (le_max_right b M).trans_lt (lt_add_of_pos_right _ zero_lt_one) |>.trans_le hTs
    exact (not_lt_of_ge hsM) hMs

/-- The spatial integral of the square of a compactly supported smooth test is a
continuous compactly supported function of time. -/
theorem exists_continuous_compactSupport_spatial_square_integral {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : tsupport v ⊆ D.carrier ×ˢ (Set.univ : Set ℝ)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ HasCompactSupport F ∧
      ∀ t, F t = ∫ x in D.carrier, v (x, t) ^ 2 := by
  let K : Set (PParabolic.Space n) := Prod.fst '' tsupport v
  let T : Set ℝ := Prod.snd '' tsupport v
  have hK : IsCompact K := hcv.isCompact.image continuous_fst
  have hT : IsCompact T := hcv.isCompact.image continuous_snd
  have hKD : K ⊆ D.carrier := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    exact (hsv hz).1
  let F : ℝ → ℝ := fun t => ∫ x in K, v (x, t) ^ 2
  have hFcont : Continuous F := by
    dsimp [F]
    exact continuous_parametric_integral_of_continuous
      (f := fun t x => v (x, t) ^ 2) (by fun_prop) hK
  have hFzero (t : ℝ) (ht : t ∉ T) : F t = 0 := by
    have hvzero (x : PParabolic.Space n) : v (x, t) = 0 := by
      by_contra hne
      have hmem : (x, t) ∈ tsupport v :=
        subset_tsupport v (Function.mem_support.mpr hne)
      exact ht ⟨(x, t), hmem, rfl⟩
    unfold F
    have hfun : (fun x : PParabolic.Space n => v (x, t) ^ 2) = fun _ => 0 := by
      funext x
      simp [hvzero x]
    rw [hfun, integral_zero]
  have hFc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hT (by
      intro t ht
      by_contra hnot
      exact ht (hFzero t hnot))
  refine ⟨F, hFcont, hFc, ?_⟩
  intro t
  have hKzero (x : PParabolic.Space n) (hx : x ∉ K) : v (x, t) ^ 2 = 0 := by
    by_contra hne
    have hvne : v (x, t) ≠ 0 := by
      intro hz
      simp [hz] at hne
    have hmem : (x, t) ∈ tsupport v :=
      subset_tsupport v (Function.mem_support.mpr hvne)
    exact hx ⟨(x, t), hmem, rfl⟩
  have hDzero (x : PParabolic.Space n) (hx : x ∉ D.carrier) : v (x, t) ^ 2 = 0 := by
    by_contra hne
    have hvne : v (x, t) ≠ 0 := by
      intro hz
      simp [hz] at hne
    have hmem : (x, t) ∈ tsupport v :=
      subset_tsupport v (Function.mem_support.mpr hvne)
    exact hx (hsv hmem).1
  calc
    F t = ∫ x, v (x, t) ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hKzero
    _ = ∫ x in D.carrier, v (x, t) ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hDzero).symm

/-- Compact support in `D.carrier ×ˢ Set.Ioo b S` lies uniformly above the bottom time `b`. -/
theorem exists_tsupport_subset_time_gt_of_subset_cylinder {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b S : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Ioo b S) :
    ∃ a : ℝ, b < a ∧ tsupport φ ⊆ Set.univ ×ˢ Set.Ioi a := by
  classical
  let K : Set ℝ := Prod.snd '' tsupport φ
  have hKcompact : IsCompact K := hcφ.isCompact.image continuous_snd
  by_cases hKempty : K = ∅
  · refine ⟨b + 1, by linarith, ?_⟩
    intro z hz
    have hzK : z.2 ∈ K := ⟨z, hz, rfl⟩
    simp [K, hKempty] at hzK
  · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    obtain ⟨m, hmK, hmin⟩ :=
      hKcompact.exists_isMinOn hKne continuous_id.continuousOn
    have hbm : b < m := by
      rcases hmK with ⟨z, hz, hzm⟩
      have hzb := (hsφ hz).2.1
      rw [← hzm]
      exact hzb
    let a := (b + m) / 2
    have hba : b < a := by dsimp [a]; linarith
    have ham : a < m := by dsimp [a]; linarith
    refine ⟨a, hba, ?_⟩
    intro z hz
    refine ⟨Set.mem_univ _, ?_⟩
    exact lt_of_lt_of_le ham (hmin ⟨z, hz, rfl⟩)

end PParabolic.Analysis
