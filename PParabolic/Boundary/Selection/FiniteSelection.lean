/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Selection.Charging
public import PParabolic.Boundary.Selection.Greedy
public import PParabolic.Analysis.Series.IntrinsicPower
import PParabolic.Boundary.Selection.LargestIncrementSelection
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection


/-! Ordinary complete finite weighted cylinder selection. -/
public section
open scoped BigOperators
namespace Wiener.Selection

/-- Radius eligibility is transitive on the positive-radius finite input. -/
private theorem radius_eligibility_trans (Λ : ℝ) (hΛ : 1 < Λ) (F : Finset ℕ) (r : ℕ → ℝ)
    (hr : ∀ i ∈ F, 0 < r i) :
    ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F,
      r j ≤ Λ⁻¹ * r i → r k ≤ Λ⁻¹ * r j → r k ≤ Λ⁻¹ * r i := by
  have hc : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ.le
  intro i _ j hj k _ hij hjk
  calc
    r k ≤ Λ⁻¹ * r j := hjk
    _ ≤ r j := mul_le_of_le_one_left (hr j hj).le hc
    _ ≤ Λ⁻¹ * r i := hij

/-- Combine the two exact losses without changing the retained fraction. -/
private theorem half_residue_gain (m : ℕ) (hm : 0 < m) (total residue selected : ℝ)
    (hres : (1 / (m : ℝ)) * total ≤ residue) (hhalf : residue ≤ 2 * selected) :
    (1 / (2 * (m : ℝ))) * total ≤ selected := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have heq : (1 / (2 * (m : ℝ))) * total = ((1 / (m : ℝ)) * total) / 2 := by
    field_simp
  rw [heq]
  linarith only [hres, hhalf]

/-- One spacing is chosen before the finite data; both real exponent branches use that witness. -/
private theorem uniform_spacing (p : ℝ) (hp_two : p ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ) (B : ℤ) :
    ∃ m : ℕ, 0 < m ∧ B < (m : ℤ) ∧
      (2 < p → Λ ^ (p / (p - 2)) *
        (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / (p - 2))) ^ (n + 1)) ≤ 1) ∧
      (p < 2 → Λ ^ (p / (2 - p)) *
        (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / (2 - p))) ^ (n + 1)) ≤ 1) := by
  have hΛ0 : 0 < Λ := lt_trans zero_lt_one hΛ
  by_cases hp2 : 2 < p
  · obtain ⟨m, hm, hB, _, heq, hsmall⟩ := PParabolic.Analysis.Internal.Selection.exists_source_spacing (p - 2)
      (Λ ^ (p / (p - 2))) (sub_pos.mpr hp2) (Real.rpow_pos_of_pos hΛ0 _) B
    refine ⟨m, hm, hB, ?_, ?_⟩
    · intro _
      have hs := heq.trans_le hsmall
      simpa only [PParabolic.Analysis.Internal.Selection.dyadic_term] using hs
    · intro h
      exact (lt_asymm hp2 h).elim
  · have hplt : p < 2 := lt_of_le_of_ne (le_of_not_gt hp2) hp_two
    obtain ⟨m, hm, hB, _, heq, hsmall⟩ := PParabolic.Analysis.Internal.Selection.exists_source_spacing (2 - p)
      (Λ ^ (p / (2 - p))) (sub_pos.mpr hplt) (Real.rpow_pos_of_pos hΛ0 _) B
    refine ⟨m, hm, hB, ?_, ?_⟩
    · intro h
      exact (hp2 h).elim
    · intro _
      have hs := heq.trans_le hsmall
      simpa only [PParabolic.Analysis.Internal.Selection.dyadic_term] using hs

/-- For `p > 2` and `Λ > 1`, assuming `hseries`, `hI`, `hq`, `hr`, and `hint`,
the backward selection gives a subset with separated indices, controlled radii,
and the stated lower bound on its total weight. -/
private theorem degenerate_selection (p Λ : ℝ) (hp : 2 < p) (hΛ : 1 < Λ)
    (m : ℕ) (hm : 0 < m)
    (hseries : Λ ^ (p / (p - 2)) *
      (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / (p - 2))) ^ (n + 1)) ≤ 1)
    (I : Finset ℕ) (q r : ℕ → ℝ) (hI : I.Nonempty)
    (hq : ∀ j ∈ I, 0 < q j) (hr : ∀ j ∈ I, 0 < r j)
    (hint : ∀ j ∈ I, (q j) ^ (2 - p) * (r j) ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    ∃ S : Finset ℕ, S ⊆ I ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → m ≤ j - i ∧ r j ≤ Λ⁻¹ * r i) ∧
      (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ j ∈ S, q j := by
  classical
  obtain ⟨ρ, _, _, hres⟩ := PParabolic.Boundary.Internal.Selection.nonempty_residue_pigeonhole m hm I hI q hq
  let F := I.filter (fun j => j % m = ρ)
  have hFI : F ⊆ I := Finset.filter_subset _ _
  have hmod : ∀ j ∈ F, j % m = ρ := fun j hj => (Finset.mem_filter.mp hj).2
  obtain ⟨S, hSF, hSR, hSA, _⟩ := PParabolic.Boundary.Internal.Selection.backward_greedy F (fun i j => r j ≤ Λ⁻¹ * r i)
    (radius_eligibility_trans Λ hΛ F r (fun j hj => hr j (hFI hj)))
  have hΛ0 : 0 < Λ := lt_trans zero_lt_one hΛ
  have hcover : ∀ k ∈ F, k ∉ S → ∃ i ∈ S, k < i ∧ r k < Λ * r i ∧
      ∀ j ∈ S, k < j → i ≤ j := by
    intro k hk hkS
    obtain ⟨i, hi, hki, hbad, hleast⟩ := hSA k hk hkS
    have hb := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hΛ0
    have heq : Λ * (Λ⁻¹ * r k) = r k := by field_simp
    rw [heq] at hb
    exact ⟨i, hi, hki, hb, hleast⟩
  have hhalf : (∑ j ∈ F, q j) ≤ 2 * ∑ j ∈ S, q j := by
    apply PParabolic.Boundary.Internal.Selection.charging_half F S hSF q
      (fun i k => k < i ∧ r k < Λ * r i ∧ ∀ j ∈ S, k < j → i ≤ j) hcover
    intro i hi D hD
    let g := fun k : {k // k ∈ F \ S} => (i - k.val) / m
    have hgap (k : {k // k ∈ F \ S}) (hk : k ∈ D) :
        0 < g k ∧ i - k.val = m * g k := by
      have hkF := (Finset.mem_sdiff.mp k.property).1
      obtain ⟨ℓ, hℓ, heq⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m k.val i hm (hD k hk).1
        ((hmod _ hkF).trans (hmod _ (hSF hi)).symm)
      dsimp only [g]
      rw [heq, Nat.mul_div_cancel_left _ hm]
      exact ⟨hℓ, rfl⟩
    apply PParabolic.Boundary.Internal.Selection.dyadic_block_sum D g (fun k hk => (hgap k hk).1) ?_ (fun k => q k.val)
      (p - 2) (Λ ^ (p / (p - 2))) (q i) m (sub_pos.mpr hp) hm
      (Real.rpow_nonneg hΛ0.le _) (hq i (hFI (hSF hi))).le ?_ hseries
    · intro k hk l hl heq
      apply Subtype.ext
      exact PParabolic.Boundary.Internal.Selection.backward_gap_injective m i hm
        ⟨(hD k hk).1, (hmod _ (Finset.mem_sdiff.mp k.property).1).trans (hmod _ (hSF hi)).symm⟩
        ⟨(hD l hl).1, (hmod _ (Finset.mem_sdiff.mp l.property).1).trans (hmod _ (hSF hi)).symm⟩ heq
    · intro k hk
      have hkI := hFI (Finset.mem_sdiff.mp k.property).1
      have hiI := hFI (hSF hi)
      have hw := PParabolic.Analysis.Internal.Selection.degenerate_assignment_weight p Λ (q k.val) (q i) (r k.val) (r i) k.val i
        hp hΛ0 (hq _ hkI) (hq _ hiI) (hr _ hkI) (hr _ hiI) (hD k hk).1
        (hint _ hkI) (hint _ hiI) (hD k hk).2.1
      rw [(hgap k hk).2] at hw
      exact hw.le
  refine ⟨S, hSF.trans hFI, ?_, half_residue_gain m hm _ _ _ hres hhalf⟩
  intro i hi j hj hij
  obtain ⟨ℓ, hℓ, hgap⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m i j hm hij
    ((hmod _ (hSF hi)).trans (hmod _ (hSF hj)).symm)
  refine ⟨?_, hSR i hi j hj hij⟩
  rw [hgap]
  exact Nat.le_mul_of_pos_right m hℓ

/-- For `1 < p < 2` and `Λ > 1`, assuming `hseries`, `hI`, `hq`, `hr`, and
`hint`, the forward selection gives a subset with separated indices, controlled
radii, and the stated lower bound on its total weight. -/
private theorem singular_selection (p Λ : ℝ) (hp : 1 < p) (hp2 : p < 2) (hΛ : 1 < Λ)
    (m : ℕ) (hm : 0 < m)
    (hseries : Λ ^ (p / (2 - p)) *
      (∑' n : ℕ, ((2 : ℝ) ^ (-(m : ℝ) / (2 - p))) ^ (n + 1)) ≤ 1)
    (I : Finset ℕ) (q r : ℕ → ℝ) (hI : I.Nonempty)
    (hq : ∀ j ∈ I, 0 < q j) (hr : ∀ j ∈ I, 0 < r j)
    (hint : ∀ j ∈ I, (q j) ^ (2 - p) * (r j) ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    ∃ S : Finset ℕ, S ⊆ I ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → m ≤ j - i ∧ r j ≤ Λ⁻¹ * r i) ∧
      (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ j ∈ S, q j := by
  classical
  obtain ⟨ρ, _, _, hres⟩ := PParabolic.Boundary.Internal.Selection.nonempty_residue_pigeonhole m hm I hI q hq
  let F := I.filter (fun j => j % m = ρ)
  have hFI : F ⊆ I := Finset.filter_subset _ _
  have hmod : ∀ j ∈ F, j % m = ρ := fun j hj => (Finset.mem_filter.mp hj).2
  obtain ⟨S, hSF, hSR, hSA, _⟩ := PParabolic.Boundary.Internal.Selection.forward_greedy F (fun i j => r j ≤ Λ⁻¹ * r i)
    (radius_eligibility_trans Λ hΛ F r (fun j hj => hr j (hFI hj)))
  have hΛ0 : 0 < Λ := lt_trans zero_lt_one hΛ
  have hcover : ∀ k ∈ F, k ∉ S → ∃ i ∈ S, i < k ∧ Λ⁻¹ * r i < r k ∧
      ∀ j ∈ S, j < k → j ≤ i := by
    intro k hk hkS
    obtain ⟨i, hi, hik, hbad, hgreatest⟩ := hSA k hk hkS
    exact ⟨i, hi, hik, lt_of_not_ge hbad, hgreatest⟩
  have hhalf : (∑ j ∈ F, q j) ≤ 2 * ∑ j ∈ S, q j := by
    apply PParabolic.Boundary.Internal.Selection.charging_half F S hSF q
      (fun i k => i < k ∧ Λ⁻¹ * r i < r k ∧ ∀ j ∈ S, j < k → j ≤ i) hcover
    intro i hi D hD
    let g := fun k : {k // k ∈ F \ S} => (k.val - i) / m
    have hgap (k : {k // k ∈ F \ S}) (hk : k ∈ D) :
        0 < g k ∧ k.val - i = m * g k := by
      have hkF := (Finset.mem_sdiff.mp k.property).1
      obtain ⟨ℓ, hℓ, heq⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m i k.val hm (hD k hk).1
        ((hmod _ (hSF hi)).trans (hmod _ hkF).symm)
      dsimp only [g]
      rw [heq, Nat.mul_div_cancel_left _ hm]
      exact ⟨hℓ, rfl⟩
    apply PParabolic.Boundary.Internal.Selection.dyadic_block_sum D g (fun k hk => (hgap k hk).1) ?_ (fun k => q k.val)
      (2 - p) (Λ ^ (p / (2 - p))) (q i) m (sub_pos.mpr hp2) hm
      (Real.rpow_nonneg hΛ0.le _) (hq i (hFI (hSF hi))).le ?_ hseries
    · intro k hk l hl heq
      apply Subtype.ext
      exact PParabolic.Boundary.Internal.Selection.forward_gap_injective m i hm
        ⟨(hD k hk).1, (hmod _ (Finset.mem_sdiff.mp k.property).1).trans (hmod _ (hSF hi)).symm⟩
        ⟨(hD l hl).1, (hmod _ (Finset.mem_sdiff.mp l.property).1).trans (hmod _ (hSF hi)).symm⟩ heq
    · intro k hk
      have hkI := hFI (Finset.mem_sdiff.mp k.property).1
      have hiI := hFI (hSF hi)
      have hw := PParabolic.Analysis.Internal.Selection.singular_assignment_weight p Λ (q k.val) (q i) (r k.val) (r i) k.val i
        hp hp2 hΛ0 (hq _ hkI) (hq _ hiI) (hr _ hkI) (hr _ hiI) (hD k hk).1
        (hint _ hkI) (hint _ hiI) (hD k hk).2.1
      rw [(hgap k hk).2] at hw
      exact hw.le
  refine ⟨S, hSF.trans hFI, ?_, half_residue_gain m hm _ _ _ hres hhalf⟩
  intro i hi j hj hij
  obtain ⟨ℓ, hℓ, hgap⟩ := PParabolic.Boundary.Internal.Selection.residue_gap m i j hm hij
    ((hmod _ (hSF hi)).trans (hmod _ (hSF hj)).symm)
  refine ⟨?_, hSR i hi j hj hij⟩
  rw [hgap]
  exact Nat.le_mul_of_pos_right m hℓ

/-- Convert the selected finite set into the exact consecutive-index conclusion. -/
private theorem enumerate_nested_selection (m : ℕ) (Λ : ℝ) (I S : Finset ℕ) (q r : ℕ → ℝ)
    (hSI : S ⊆ I)
    (hnest : ∀ i ∈ S, ∀ j ∈ S, i < j → m ≤ j - i ∧ r j ≤ Λ⁻¹ * r i)
    (hgain : (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ j ∈ S, q j) :
    ∃ (N : ℕ) (indices : Fin N → ℕ),
      StrictMono indices ∧
      (∀ k, indices k ∈ I) ∧
      (∀ u v : Fin N, v.val = u.val + 1 →
        m ≤ indices v - indices u ∧ r (indices v) ≤ Λ⁻¹ * r (indices u)) ∧
      (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ k : Fin N, q (indices k) := by
  obtain ⟨N, indices, hmono, hmem, hsum⟩ := PParabolic.Boundary.Internal.Selection.enumerate_selection S q
  refine ⟨N, indices, hmono, fun k => hSI (hmem k), ?_, ?_⟩
  · intro u v huv
    have huvlt : u < v := by change u.val < v.val; omega
    exact hnest _ (hmem u) _ (hmem v) (hmono huvlt)
  · rw [hsum]
    exact hgain

/-- The empty input admits the empty strictly increasing enumeration. -/
private theorem empty_selection (m : ℕ) (Λ : ℝ) (q r : ℕ → ℝ) :
    ∃ (N : ℕ) (indices : Fin N → ℕ),
      StrictMono indices ∧
      (∀ k, indices k ∈ (∅ : Finset ℕ)) ∧
      (∀ u v : Fin N, v.val = u.val + 1 →
        m ≤ indices v - indices u ∧ r (indices v) ≤ Λ⁻¹ * r (indices u)) ∧
      (1 / (2 * (m : ℝ))) * (∑ j ∈ (∅ : Finset ℕ), q j) ≤
        ∑ k : Fin N, q (indices k) := by
  refine ⟨0, Fin.elim0, ?_, ?_, ?_, ?_⟩
  · intro u
    exact Fin.elim0 u
  · intro k
    exact Fin.elim0 k
  · intro u
    exact Fin.elim0 u
  · simp only [Finset.sum_empty, mul_zero, Fin.sum_univ_zero, le_refl]

/-- The largest-increment selection in `lem:selection` uses one spacing above the prescribed
bound with `Λ ^ p ≤ 2 ^ m` and the dyadic tail bound for the applicable exponent range. -/
private theorem tail_uniform_spacing (p : ℝ) (hp_two : p ≠ 2) (Λ : ℝ) (hΛ : 1 < Λ) (B : ℤ) :
    ∃ m : ℕ, 0 < m ∧ B < (m : ℤ) ∧ Λ ^ p ≤ (2 : ℝ) ^ (m : ℝ) ∧
      (2 < p → Λ ^ (p / (p - 2)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (p - 2))) ≤ 1) ∧
      (p < 2 → Λ ^ (p / (2 - p)) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / (2 - p))) ≤ 1) := by
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  by_cases hp2 : 2 < p
  · have hd : 0 < p - 2 := sub_pos.mpr hp2
    obtain ⟨m, hm, hB, _, htail⟩ :=
      PParabolic.Analysis.Internal.Selection.exists_tail_spacing (p - 2) (Λ ^ (p / (p - 2)))
        hd (Real.rpow_pos_of_pos hΛpos _) B
    have hpow := PParabolic.Analysis.Internal.Selection.rpow_le_two_rpow_of_tail_spacing
      (p - 2) p Λ hd hΛpos m htail
    exact ⟨m, hm, hB, hpow, fun _ => htail, fun h => (lt_asymm hp2 h).elim⟩
  · have hplt : p < 2 := lt_of_le_of_ne (le_of_not_gt hp2) hp_two
    have hd : 0 < 2 - p := sub_pos.mpr hplt
    obtain ⟨m, hm, hB, _, htail⟩ :=
      PParabolic.Analysis.Internal.Selection.exists_tail_spacing (2 - p) (Λ ^ (p / (2 - p)))
        hd (Real.rpow_pos_of_pos hΛpos _) B
    have hpow := PParabolic.Analysis.Internal.Selection.rpow_le_two_rpow_of_tail_spacing
      (2 - p) p Λ hd hΛpos m htail
    exact ⟨m, hm, hB, hpow, fun h => (hp2 h).elim, fun _ => htail⟩

/-- In `lem:selection`, charging the input total by `2m` times the selected total
gives the retained fraction `1 / (2m)`. -/
private theorem doubled_spacing_gain (m : ℕ) (hm : 0 < m) (total selected : ℝ)
    (h : total ≤ 2 * (m : ℝ) * selected) :
    (1 / (2 * (m : ℝ))) * total ≤ selected := by
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ (mul_pos zero_lt_two hmpos)).2 (h.trans_eq (mul_comm _ selected))

/-- For `p > 1`, `p ≠ 2`, and `Λ > 1`, one can choose a positive integer
spacing larger than `lowerBound` that gives the stated selection for every
finite input satisfying the positivity and scaling conditions, in both exponent
regimes. -/
theorem _root_.PParabolic.exists_sparse_intrinsic_selection
    (p : ℝ) (hp : 1 < p) (hp_two : p ≠ 2)
    (Λ : ℝ) (hΛ : 1 < Λ) (lowerBound : ℤ) :
    ∃ m : ℕ, 0 < m ∧ lowerBound < (m : ℤ) ∧
      ∀ (a : ℝ) (I : Finset ℕ) (q r : ℕ → ℝ),
        (∀ j ∈ I, 0 < q j ∧ q j ≤ a) →
        (∀ j ∈ I, 0 < r j) →
        (∀ j ∈ I, (q j) ^ (2 - p) * (r j) ^ p =
          (2 : ℝ) ^ (-(j : ℝ))) →
        ∃ (N : ℕ) (indices : Fin N → ℕ),
          StrictMono indices ∧
          (∀ k, indices k ∈ I) ∧
          (∀ u v : Fin N, v.val = u.val + 1 →
            m ≤ indices v - indices u ∧
            r (indices v) ≤ Λ⁻¹ * r (indices u)) ∧
          (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤
            ∑ k : Fin N, q (indices k) := by
  obtain ⟨m, hm, hB, hpow, hdeg, hsing⟩ :=
    Wiener.Selection.tail_uniform_spacing p hp_two Λ hΛ lowerBound
  refine ⟨m, hm, hB, ?_⟩
  intro a I q r hq hr hint
  by_cases hp2 : 2 < p
  · obtain ⟨S, hSI, hnest, hgain⟩ :=
      PParabolic.Boundary.Internal.Selection.degenerate_largest_selection p Λ hp2 hΛ m hm
        (hdeg hp2) hpow I q r (fun j hj => (hq j hj).1) hr hint
    exact Wiener.Selection.enumerate_nested_selection m Λ I S q r hSI hnest
      (Wiener.Selection.doubled_spacing_gain m hm _ _ hgain)
  · have hplt : p < 2 := lt_of_le_of_ne (le_of_not_gt hp2) hp_two
    obtain ⟨S, hSI, hnest, hgain⟩ :=
      PParabolic.Boundary.Internal.Selection.singular_largest_selection p Λ hp hplt hΛ m hm
        (hsing hplt) hpow I q r (fun j hj => (hq j hj).1) hr hint
    exact Wiener.Selection.enumerate_nested_selection m Λ I S q r hSI hnest
      (Wiener.Selection.doubled_spacing_gain m hm _ _ hgain)

end Wiener.Selection
