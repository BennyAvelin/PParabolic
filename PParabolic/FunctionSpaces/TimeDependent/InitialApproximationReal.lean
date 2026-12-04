/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity

/-! Positive-real Euler recovery of arbitrary initial data. -/

public section

open Filter Set
open scoped Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

/-- (manuscript, `supp:lem:initial-approximation`): Choose one prescribed-error
family of Dirichlet approximants, its running energy maxima, and strictly
decreasing positive thresholds. -/
private theorem exists_recovery_sequence_and_step_thresholds
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (q0 : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ (v : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (B δ : ℕ → ℝ),
      (∀ m, ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (u := v m) hp - q0‖ ≤ 1 / ((m : ℝ) + 1)) ∧
      (∀ m, 1 ≤ B m) ∧
      (∀ m i, i ≤ m → ‖v i‖ ^ p.val ≤ B m) ∧
      (∀ m, 0 < δ m) ∧
      (∀ m, δ (m + 1) < δ m) ∧
      (∀ m, δ m * B m = 1 / ((m : ℝ) + 1)) ∧
      (∀ m, δ m ≤ 1 / ((m : ℝ) + 1)) := by
  classical
  let hp' : PParabolic.IsEnergyExponent n p :=
    hp
  obtain ⟨u, hu⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_seq_tendsto_toValueContinuousLinearMap
      (hn := hn) (ho := ho) (hb := hb) hp' q0
  have htail (m : ℕ) : ∃ N : ℕ, ∀ k ≥ N,
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp'
          (u k) - q0‖ < 1 / ((m : ℝ) + 1) := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hu)
      (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨N, ?_⟩
    intro k hk
    have hdist := hN k hk
    rwa [dist_eq_norm] at hdist
  choose N hN using htail
  let v : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun m => u (N m)
  have hv (m : ℕ) :
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (u := v m) hp - q0‖ ≤ 1 / ((m : ℝ) + 1) := by
    have hdist := (hN m (N m) le_rfl).le
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] at hdist
    simpa only [v] using hdist
  let B : ℕ → ℝ := Nat.rec (max 1 (‖v 0‖ ^ p.val))
    (fun m b => max b (‖v (m + 1)‖ ^ p.val))
  have hBzero : B 0 = max 1 (‖v 0‖ ^ p.val) := rfl
  have hBsucc (m : ℕ) : B (m + 1) = max (B m) (‖v (m + 1)‖ ^ p.val) := rfl
  have hBone (m : ℕ) : 1 ≤ B m := by
    induction m with
    | zero => rw [hBzero]; exact le_max_left _ _
    | succ m ih => rw [hBsucc]; exact le_trans ih (le_max_left _ _)
  have hBenergy (m i : ℕ) (hi : i ≤ m) : ‖v i‖ ^ p.val ≤ B m := by
    induction m with
    | zero =>
        have hzero : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        rw [hBzero]
        exact le_max_right _ _
    | succ m ih =>
        rw [hBsucc]
        rcases Nat.eq_or_lt_of_le hi with hEq | hLt
        · subst i
          exact le_max_right _ _
        · exact le_trans (ih (Nat.le_of_lt_succ hLt)) (le_max_left _ _)
  let δ : ℕ → ℝ := fun m => 1 / (((m : ℝ) + 1) * B m)
  have hδpos (m : ℕ) : 0 < δ m := by
    apply div_pos one_pos
    exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hBone m))
  have hδB (m : ℕ) : δ m * B m = 1 / ((m : ℝ) + 1) := by
    dsimp [δ]
    have hBm : B m ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hBone m))
    field_simp [hBm]
  have hδmono (m : ℕ) : δ (m + 1) < δ m := by
    have hBmono : B m ≤ B (m + 1) := by
      rw [hBsucc]
      exact le_max_left _ _
    have hden : ((m : ℝ) + 1) * B m < (((m + 1 : ℕ) : ℝ) + 1) * B (m + 1) := by
      calc
        ((m : ℝ) + 1) * B m ≤ ((m : ℝ) + 1) * B (m + 1) :=
          mul_le_mul_of_nonneg_left hBmono (by positivity)
        _ < (((m + 1 : ℕ) : ℝ) + 1) * B (m + 1) := by
          have hBpos : 0 < B (m + 1) :=
            lt_of_lt_of_le zero_lt_one (hBone (m + 1))
          exact mul_lt_mul_of_pos_right (by norm_num [Nat.cast_succ]) hBpos
    have hdenpos : 0 < ((m : ℝ) + 1) * B m :=
      mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hBone m))
    have hdenpos' : 0 < (((m + 1 : ℕ) : ℝ) + 1) * B (m + 1) :=
      mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hBone (m + 1)))
    have hrecip := one_div_lt_one_div_of_lt hdenpos hden
    simpa only [δ] using hrecip
  have hδle (m : ℕ) : δ m ≤ 1 / ((m : ℝ) + 1) := by
    calc
      δ m = δ m * 1 := by ring
      _ ≤ δ m * B m := mul_le_mul_of_nonneg_left (hBone m) (le_of_lt (hδpos m))
      _ = 1 / ((m : ℝ) + 1) := hδB m
  exact ⟨v, B, δ, hv, hBone, hBenergy, hδpos, hδmono, hδB, hδle⟩

/-- (manuscript, `supp:lem:initial-approximation`): Choose one initial
approximation for every positive real mesh, with vanishing weighted energy,
convergence in `H`, and the source's uniform bound including coarse meshes. -/
theorem exists_initial_recovery_family_of_step_size
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (q0 : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Tendsto
        (fun h => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (u := w h) hp)
        (𝓝[>] (0 : ℝ)) (𝓝 q0) ∧
      Tendsto (fun h => h * ‖w h‖ ^ p.val) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ h : ℝ, 0 < h →
        ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (u := w h) hp‖ ≤ ‖q0‖ + 1 := by
  classical
  obtain ⟨v, B, δ, hv, hB, henergy, hδpos, hδmono, hδB, hδle⟩ :=
    exists_recovery_sequence_and_step_thresholds hn p ho hb hp q0

  have hδantitone (i j : ℕ) (hij : i ≤ j) : δ j ≤ δ i := by
    induction j generalizing i with
    | zero =>
        have hi : i = 0 := Nat.eq_zero_of_le_zero hij
        subst i
        exact le_rfl
    | succ j ih =>
        rcases Nat.eq_or_lt_of_le hij with hEq | hlt
        · subst i
          exact le_rfl
        · exact (hδmono j).le.trans (ih i (Nat.le_of_lt_succ hlt))

  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun i => (hδpos i).le) hδle

  have hindex (x : {h : ℝ // 0 < h}) (hsmall : x.val ≤ δ 0) :
      ∃ k : ℕ, x.val ≤ δ k ∧ ∀ i, x.val ≤ δ i → i ≤ k := by
    let s : Set ℕ := {i | x.val ≤ δ i}
    have htail : ∀ᶠ i : ℕ in atTop, δ i < x.val :=
      hδlim.eventually (Iio_mem_nhds x.property)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htail
    have hsfinite : s.Finite := by
      apply (Set.finite_Iio N).subset
      intro i hi
      change x.val ≤ δ i at hi
      by_contra hnot
      have hNi : N ≤ i := Nat.le_of_not_lt hnot
      exact (not_lt_of_ge hi) (hN i hNi)
    have hzero : 0 ∈ s := by
      change x.val ≤ δ 0
      exact hsmall
    obtain ⟨k, hkmax⟩ := hsfinite.exists_maximal ⟨0, hzero⟩
    refine ⟨k, hkmax.1, ?_⟩
    intro i hi
    by_contra hnot
    have hki : k < i := Nat.lt_of_not_ge hnot
    have hik : i ≤ k := hkmax.2 hi hki.le
    exact (Nat.not_lt_of_ge hik) hki

  choose m hm using hindex

  let w : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun h =>
    if hh : 0 < h then
      if hsmall : h ≤ δ 0 then v (m ⟨h, hh⟩ hsmall) else v 0
    else v 0

  have hwsmall (h : ℝ) (hh : 0 < h) (hsmall : h ≤ δ 0) :
      w h = v (m ⟨h, hh⟩ hsmall) := by
    simp [w, hh, hsmall]

  have hwcoarse (h : ℝ) (hh : 0 < h) (hlarge : ¬ h ≤ δ 0) :
      w h = v 0 := by
    simp [w, hh, hlarge]

  have hnorm_bound (k : ℕ) :
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (u := v k) hp‖ ≤ ‖q0‖ + 1 := by
    let z := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (u := v k) hp
    have hrec : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith only [hk0]
      simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hden
    have herr : ‖z - q0‖ ≤ 1 := (hv k).trans hrec
    have htri := norm_add_le (z - q0) q0
    rw [sub_add_cancel] at htri
    dsimp only [z] at herr htri ⊢
    linarith only [herr, htri]

  have hvalue : Tendsto
      (fun h => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (u := w h) hp)
      (𝓝[>] (0 : ℝ)) (𝓝 q0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hrecip : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hrecip
    have hsmallEvent : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < δ N :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hδpos N))
    filter_upwards [self_mem_nhdsWithin, hsmallEvent] with h hh hlt
    change 0 < h at hh
    have hsmall : h ≤ δ 0 := by
      exact hlt.le.trans (hδantitone 0 N (Nat.zero_le N))
    let k := m ⟨h, hh⟩ hsmall
    have hkN : N ≤ k := (hm ⟨h, hh⟩ hsmall).2 N hlt.le
    have hrec : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hkNreal : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
      linarith only [hkNreal]
    rw [dist_eq_norm, hwsmall h hh hsmall]
    calc
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (u := v k) hp - q0‖ ≤ 1 / ((k : ℝ) + 1) := hv k
      _ ≤ 1 / ((N : ℝ) + 1) := hrec
      _ < ε := hN N le_rfl

  have henergy_tendsto : Tendsto (fun h => h * ‖w h‖ ^ p.val)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hrecip : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hrecip
    have hsmallEvent : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < δ N :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hδpos N))
    filter_upwards [self_mem_nhdsWithin, hsmallEvent] with h hh hlt
    change 0 < h at hh
    have hsmall : h ≤ δ 0 := by
      exact hlt.le.trans (hδantitone 0 N (Nat.zero_le N))
    let k := m ⟨h, hh⟩ hsmall
    have hkN : N ≤ k := (hm ⟨h, hh⟩ hsmall).2 N hlt.le
    have hrec : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hkNreal : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
      linarith only [hkNreal]
    have hwk : w h = v k := by simpa only [k] using hwsmall h hh hsmall
    rw [hwk]
    have hnonneg : 0 ≤ h * ‖v k‖ ^ p.val := mul_nonneg hh.le (by positivity)
    rw [dist_eq_norm]
    simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      h * ‖v k‖ ^ p.val ≤ δ k * B k := by
        calc
          h * ‖v k‖ ^ p.val ≤ δ k * ‖v k‖ ^ p.val :=
            mul_le_mul_of_nonneg_right (hm ⟨h, hh⟩ hsmall).1 (by positivity)
          _ ≤ δ k * B k :=
            mul_le_mul_of_nonneg_left (henergy k k le_rfl) (hδpos k).le
      _ = 1 / ((k : ℝ) + 1) := hδB k
      _ ≤ 1 / ((N : ℝ) + 1) := hrec
      _ < ε := hN N le_rfl

  refine ⟨w, hvalue, henergy_tendsto, ?_⟩
  intro h hh
  by_cases hsmall : h ≤ δ 0
  · rw [hwsmall h hh hsmall]
    exact hnorm_bound (m ⟨h, hh⟩ hsmall)
  · rw [hwcoarse h hh hsmall]
    exact hnorm_bound 0

end PParabolic.FunctionSpaces.Evolution

end
