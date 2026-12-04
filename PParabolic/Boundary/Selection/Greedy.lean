/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection


/-! Finite ordered greedy selection, including the terminal discarded block. -/
public section
namespace Wiener.Selection

/-- Assuming `htrans` makes `R` transitive on `F`, forward greedy selection
assigns each discarded point to the greatest earlier selected index, where
eligibility fails. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.forward_greedy {α : Type*} [LinearOrder α] (F : Finset α) (R : α → α → Prop)
    (htrans : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, R i j → R j k → R i k) :
    ∃ S : Finset α, S ⊆ F ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → R i j) ∧
      (∀ k ∈ F, k ∉ S → ∃ i ∈ S, i < k ∧ ¬ R i k ∧
        ∀ j ∈ S, j < k → j ≤ i) ∧
      (∀ h : F.Nonempty, F.min' h ∈ S) := by
  classical
  revert htrans
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro htrans
    by_cases hF : F.Nonempty
    · let i := F.min' hF
      have hi : i ∈ F := F.min'_mem hF
      have hmin : ∀ k ∈ F, i ≤ k := fun k hk => F.min'_le k hk
      let E := F.filter (fun k => i < k ∧ R i k)
      have hEF : E ⊆ F := Finset.filter_subset _ _
      have hiE : i ∉ E := by simp only [E, Finset.mem_filter, lt_self_iff_false, false_and,
        and_false, not_false_eq_true]
      have hproper : E ⊂ F := Finset.ssubset_iff_subset_ne.mpr
        ⟨hEF, fun heq => hiE (heq.symm ▸ hi)⟩
      obtain ⟨T, hTE, hTR, hTA, hTmin⟩ := ih E hproper
        (fun a ha b hb c hc => htrans a (hEF ha) b (hEF hb) c (hEF hc))
      have hiT : i ∉ T := fun h => hiE (hTE h)
      refine ⟨insert i T, Finset.insert_subset hi (hTE.trans hEF), ?_, ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (lt_irrefl _ hab).elim
          · exact (Finset.mem_filter.mp (hTE hb)).2.2
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · have : i < a := (Finset.mem_filter.mp (hTE ha)).2.1
            exact (lt_asymm hab this).elim
          · exact hTR a ha b hb hab
      · intro k hk hkS
        have hki : i < k := lt_of_le_of_ne (hmin k hk) (by
          intro heq
          exact hkS (heq ▸ Finset.mem_insert_self i T))
        have hkT : k ∉ T := fun h => hkS (Finset.mem_insert_of_mem h)
        by_cases hkE : k ∈ E
        · obtain ⟨a, ha, hak, hR, hgreat⟩ := hTA k hkE hkT
          refine ⟨a, Finset.mem_insert_of_mem ha, hak, hR, ?_⟩
          intro b hb hbk
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (Finset.mem_filter.mp (hTE ha)).2.1.le
          · exact hgreat b hb hbk
        · have hnotR : ¬ R i k := fun h => hkE (Finset.mem_filter.mpr ⟨hk, hki, h⟩)
          let P := (insert i T).filter (· < k)
          have hP : P.Nonempty := ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_insert_self _ _, hki⟩⟩
          let a := P.max' hP
          have haP : a ∈ P := P.max'_mem hP
          have haS : a ∈ insert i T := (Finset.mem_filter.mp haP).1
          have hak : a < k := (Finset.mem_filter.mp haP).2
          refine ⟨a, haS, hak, ?_, ?_⟩
          · intro hakR
            rcases Finset.mem_insert.mp haS with hai | ha
            · exact hnotR (hai ▸ hakR)
            · exact hnotR (htrans i hi a (hEF (hTE ha)) k hk
                (Finset.mem_filter.mp (hTE ha)).2.2 hakR)
          · intro b hb hbk
            exact P.le_max' b (Finset.mem_filter.mpr ⟨hb, hbk⟩)
      · intro _
        exact Finset.mem_insert_self _ _
    · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      subst F
      refine ⟨∅, Finset.Subset.refl _, ?_, ?_, ?_⟩
      · simp only [Finset.notMem_empty, false_implies, implies_true]
      · simp only [Finset.notMem_empty, false_implies, implies_true]
      · intro h
        exact (Finset.not_nonempty_empty h).elim

/-- Assuming `htrans` makes `R` transitive on `F`, backward greedy selection is
forward selection in the reversed finite order. Each unselected point is
assigned to the least selected index above it, including the initial block. -/
theorem _root_.PParabolic.Boundary.Internal.Selection.backward_greedy {α : Type*} [LinearOrder α] (F : Finset α) (R : α → α → Prop)
    (htrans : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, R i j → R j k → R i k) :
    ∃ S : Finset α, S ⊆ F ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → R i j) ∧
      (∀ k ∈ F, k ∉ S → ∃ j ∈ S, k < j ∧ ¬ R k j ∧
        ∀ i ∈ S, k < i → j ≤ i) ∧
      (∀ h : F.Nonempty, F.max' h ∈ S) := by
  obtain ⟨S, hSF, hSR, hSA, hSmax⟩ :=
    PParabolic.Boundary.Internal.Selection.forward_greedy (α := OrderDual α) F (fun i j => R j i)
      (fun i hi j hj k hk hij hjk => htrans k hk j hj i hi hjk hij)
  refine ⟨S, hSF, ?_, hSA, hSmax⟩
  intro i hi j hj hij
  exact hSR j hj i hi hij

/-- Assuming `hgreati` and `hgreatj` make `i` and `j` greatest selected indices
below `k`, they are equal. -/
private theorem selected_predecessor_unique {α : Type*} [LinearOrder α] (S : Finset α) (k i j : α)
    (hi : i ∈ S) (hik : i < k) (hgreati : ∀ a ∈ S, a < k → a ≤ i)
    (hj : j ∈ S) (hjk : j < k) (hgreatj : ∀ a ∈ S, a < k → a ≤ j) : i = j := by
  exact le_antisymm (hgreatj i hi hik) (hgreati j hj hjk)

/-- Assuming `hleasti` and `hleastj` make `i` and `j` least selected indices
above `k`, they are equal. -/
private theorem selected_successor_unique {α : Type*} [LinearOrder α] (S : Finset α) (k i j : α)
    (hi : i ∈ S) (hki : k < i) (hleasti : ∀ a ∈ S, k < a → i ≤ a)
    (hj : j ∈ S) (hkj : k < j) (hleastj : ∀ a ∈ S, k < a → j ≤ a) : i = j := by
  exact selected_predecessor_unique (α := OrderDual α) S k i j hi hki hleasti hj hkj hleastj

/-- The nearest-neighbor specification really enforces the least eligible next choice. -/
private theorem forward_greedy_next {α : Type*} [LinearOrder α] (F S : Finset α)
    (R : α → α → Prop)
    (hR : ∀ i ∈ S, ∀ j ∈ S, i < j → R i j)
    (hA : ∀ k ∈ F, k ∉ S → ∃ i ∈ S, i < k ∧ ¬ R i k ∧
      ∀ j ∈ S, j < k → j ≤ i)
    (i j : α) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
    (hnext : ∀ k ∈ S, i < k → j ≤ k) :
    R i j ∧ ∀ k ∈ F, i < k → R i k → j ≤ k := by
  refine ⟨hR i hi j hj hij, ?_⟩
  intro k hk hik hikR
  by_contra hkj
  have hkj' : k < j := lt_of_not_ge hkj
  by_cases hkS : k ∈ S
  · exact (not_le_of_gt hkj') (hnext k hkS hik)
  · obtain ⟨a, ha, hak, hanot, hgreat⟩ := hA k hk hkS
    have hia : i ≤ a := hgreat i hi hik
    have hai : a ≤ i := by
      by_contra h
      have hja := hnext a ha (lt_of_not_ge h)
      exact (not_le_of_gt (lt_trans hak hkj')) hja
    have heq : a = i := le_antisymm hai hia
    exact hanot (heq ▸ hikR)

/-- At the last selected point there is no eligible later candidate. -/
private theorem forward_greedy_stop {α : Type*} [LinearOrder α] (F S : Finset α)
    (R : α → α → Prop)
    (hA : ∀ k ∈ F, k ∉ S → ∃ i ∈ S, i < k ∧ ¬ R i k ∧
      ∀ j ∈ S, j < k → j ≤ i)
    (i : α) (hi : i ∈ S) (hlast : ∀ j ∈ S, j ≤ i) :
    ∀ k ∈ F, i < k → ¬ R i k := by
  intro k hk hik hikR
  have hkS : k ∉ S := fun hkS => (not_le_of_gt hik) (hlast k hkS)
  obtain ⟨a, ha, _, hanot, hgreat⟩ := hA k hk hkS
  have heq : a = i := le_antisymm (hlast a ha) (hgreat i hi hik)
  exact hanot (heq ▸ hikR)

/-- The backward specification chooses the greatest earlier eligible index. -/
private theorem backward_greedy_next {α : Type*} [LinearOrder α] (F S : Finset α)
    (R : α → α → Prop)
    (hR : ∀ i ∈ S, ∀ j ∈ S, i < j → R i j)
    (hA : ∀ k ∈ F, k ∉ S → ∃ j ∈ S, k < j ∧ ¬ R k j ∧
      ∀ i ∈ S, k < i → j ≤ i)
    (i j : α) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
    (hprev : ∀ k ∈ S, k < j → k ≤ i) :
    R i j ∧ ∀ k ∈ F, k < j → R k j → k ≤ i := by
  exact forward_greedy_next (α := OrderDual α) F S (fun i j => R j i)
    (fun a ha b hb hab => hR b hb a ha hab) hA j i hj hi hij hprev

/-- At the first selected point there is no eligible earlier candidate. -/
private theorem backward_greedy_stop {α : Type*} [LinearOrder α] (F S : Finset α)
    (R : α → α → Prop)
    (hA : ∀ k ∈ F, k ∉ S → ∃ j ∈ S, k < j ∧ ¬ R k j ∧
      ∀ i ∈ S, k < i → j ≤ i)
    (j : α) (hj : j ∈ S) (hfirst : ∀ i ∈ S, j ≤ i) :
    ∀ k ∈ F, k < j → ¬ R k j := by
  exact forward_greedy_stop (α := OrderDual α) F S (fun i j => R j i) hA j hj hfirst

end Wiener.Selection
