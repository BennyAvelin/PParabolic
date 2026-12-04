/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Supersolutions.Classes

import PParabolic.Boundary.Necessity.MonotoneSupremum
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.Supersolutions.ConstantFutureExtension

/-! EReal exhaustion and gluing for continuous-obstacle reductions. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD

theorem continuous_reduction_restricted_tails {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (Ω : ℕ → Set (Space n × ℝ)) (hopen : ∀ i, IsOpen (Ω i)) (hnest : Monotone Ω)
    (Ψ : Space n × ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (u : ℕ → Space n × ℝ → EReal)
    (hmajor : ∀ k, u k ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ)
    (hupper : ∀ k z, z ∈ Ω k → u k z ≤ (a : EReal))
    (hmin : ∀ k v, v ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ →
      ∀ z ∈ Ω k, u k z ≤ v z) :
    (∀ i j, i ≤ j → ∀ z ∈ Ω i, u i z ≤ u j z) ∧
      ∀ i, IsSuperparabolic p (Ω i) (fun z => ⨆ j : ℕ, u (i + j) z) := by
  constructor
  · intro i j hij z hz
    have hv : u j ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω i) Ψ := by
      refine ⟨PParabolic.IsSuperparabolic.restrict_open (hmajor j).1 (hopen i) (hnest hij), ?_⟩
      intro y hy
      have hyj : y ∈ Ω j := hnest hij hy
      exact ⟨(hmajor j).2 y hyj |>.1, (hmajor j).2 y hyj |>.2⟩
    exact hmin i (u j) hv z hz
  · intro i
    have hsuper (j : ℕ) : IsSuperparabolic p (Ω i) (u (i + j)) := by
      exact PParabolic.IsSuperparabolic.restrict_open (hmajor (i + j)).1 (hopen i)
        (hnest (Nat.le_add_right i j))
    have hmono (j : ℕ) (z : Space n × ℝ) (hz : z ∈ Ω i) :
        u (i + j) z ≤ u (i + (j + 1)) z := by
      have hzi : z ∈ Ω (i + j) := hnest (Nat.le_add_right i j) hz
      have hnext : u (i + (j + 1)) ∈
          Supersolutions.Comparison.pointwiseMajorants p (Ω (i + j)) Ψ := by
        refine ⟨PParabolic.IsSuperparabolic.restrict_open (hmajor (i + (j + 1))).1
          (hopen (i + j)) (hnest (Nat.le_succ (i + j))), ?_⟩
        intro y hy
        have hy' : y ∈ Ω (i + (j + 1)) := hnest (Nat.le_succ (i + j)) hy
        exact ⟨(hmajor (i + (j + 1))).2 y hy' |>.1,
          (hmajor (i + (j + 1))).2 y hy' |>.2⟩
      exact hmin (i + j) (u (i + (j + 1))) hnext z hzi
    have hbound (j : ℕ) (z : Space n × ℝ) (hz : z ∈ Ω i) :
        (0 : EReal) ≤ u (i + j) z ∧ u (i + j) z ≤ (a : EReal) := by
      have hzj : z ∈ Ω (i + j) := hnest (Nat.le_add_right i j) hz
      exact ⟨((hmajor (i + j)).2 z hzj).1, hupper (i + j) z hzj⟩
    exact (PParabolic.Boundary.Internal.Necessity.bounded_pointwise_increasing_supremum_source
      hn p hp (Ω i) (hopen i) (fun j z => u (i + j) z) a ha hsuper hmono hbound).1


theorem continuous_reduction_exhaustion_glue {n : ℕ} (p : Exponent)
    (Ω : ℕ → Set (Space n × ℝ)) (hopen : ∀ i, IsOpen (Ω i)) (hnest : Monotone Ω)
    (hcover : ∀ z, ∃ i, z ∈ Ω i)
    (Ψ : Space n × ℝ → ℝ) (a : ℝ)
    (u : ℕ → Space n × ℝ → EReal)
    (hmajor : ∀ k, u k ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ)
    (hupper : ∀ k z, z ∈ Ω k → u k z ≤ (a : EReal))
    (hmin : ∀ k v, v ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ →
      ∀ z ∈ Ω k, u k z ≤ v z)
    (hoverlap : ∀ i j, i ≤ j → ∀ z ∈ Ω i, u i z ≤ u j z)
    (htail : ∀ i, IsSuperparabolic p (Ω i) (fun z => ⨆ j : ℕ, u (i + j) z)) :
    let V : Space n × ℝ → EReal := fun z => ⨆ k : {k : ℕ // z ∈ Ω k}, u k.val z
    V ∈ Supersolutions.Comparison.pointwiseMajorants p univ Ψ ∧
      (∀ z, V z ≤ (a : EReal)) ∧
      (∀ v ∈ Supersolutions.Comparison.pointwiseMajorants p univ Ψ, ∀ z, V z ≤ v z) ∧
      ∀ i z, z ∈ Ω i → V z = ⨆ j : ℕ, u (i + j) z := by
  classical
  dsimp only
  let V : Space n × ℝ → EReal := fun z => ⨆ k : {k : ℕ // z ∈ Ω k}, u k.val z
  have hlocal (i : ℕ) (z : Space n × ℝ) (hz : z ∈ Ω i) :
      V z = ⨆ j : ℕ, u (i + j) z := by
    change (⨆ k : {k : ℕ // z ∈ Ω k}, u k.val z) = _
    apply le_antisymm
    · apply iSup_le
      intro k
      rcases le_total k.1 i with hki | hik
      · calc
          u k.1 z ≤ u i z := hoverlap k.1 i hki z k.2
          _ = u (i + 0) z := by simp
          _ ≤ ⨆ j : ℕ, u (i + j) z := le_iSup_of_le 0 le_rfl
      · have hkidx : i + (k.1 - i) = k.1 := Nat.add_sub_of_le hik
        rw [← hkidx]
        exact le_iSup_of_le (k.1 - i) le_rfl
    · apply iSup_le
      intro j
      exact le_iSup_of_le ⟨i + j, hnest (Nat.le_add_right i j) hz⟩ le_rfl
  have hVupper (z : Space n × ℝ) : V z ≤ (a : EReal) := by
    change (⨆ k : {k : ℕ // z ∈ Ω k}, u k.val z) ≤ (a : EReal)
    apply iSup_le
    intro k
    exact hupper k.1 z k.2
  have hVlower (z : Space n × ℝ) : (0 : EReal) ≤ V z := by
    obtain ⟨k, hk⟩ := hcover z
    calc
      (0 : EReal) ≤ u k z := (hmajor k).2 z hk |>.1
      _ ≤ V z := le_iSup_of_le ⟨k, hk⟩ le_rfl
  have hVobstacle (z : Space n × ℝ) : (Ψ z : EReal) ≤ V z := by
    obtain ⟨k, hk⟩ := hcover z
    calc
      (Ψ z : EReal) ≤ u k z := (hmajor k).2 z hk |>.2
      _ ≤ V z := le_iSup_of_le ⟨k, hk⟩ le_rfl
  have hVpreimage_open (c : EReal) : IsOpen (V ⁻¹' Set.Ioi c) := by
    have heq : V ⁻¹' Set.Ioi c =
        ⋃ i, Ω i ∩ (fun z => ⨆ j : ℕ, u (i + j) z) ⁻¹' Set.Ioi c := by
      ext z
      constructor
      · intro hz
        change c < V z at hz
        obtain ⟨i, hi⟩ := hcover z
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        constructor
        · exact hi
        · change c < (⨆ j : ℕ, u (i + j) z)
          rw [← hlocal i z hi]
          exact hz
      · intro hz
        rcases Set.mem_iUnion.1 hz with ⟨i, hi⟩
        change z ∈ Ω i ∧ c < (⨆ j : ℕ, u (i + j) z) at hi
        change c < V z
        rw [hlocal i z hi.1]
        exact hi.2
    rw [heq]
    apply isOpen_iUnion
    intro i
    obtain ⟨w, hw, hpre⟩ :=
      (lowerSemicontinuousOn_iff_preimage_Ioi.mp (htail i).1) c
    rw [hpre]
    exact (hopen i).inter hw
  have hVls : LowerSemicontinuousOn V univ := by
    apply (lowerSemicontinuousOn_iff_preimage_Ioi).2
    intro c
    exact ⟨V ⁻¹' Set.Ioi c, hVpreimage_open c, by simp⟩
  have hbox_compact (a b : Space n) (s t : ℝ) (hst : s < t) :
      IsCompact (closure (Analysis.Comparison.comparisonBox a b s t)) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).prod
      isCompact_Icc
  have hbox_in_domain (a b : Space n) (s t : ℝ) (hab : ∀ i, a i < b i)
      (hst : s < t) : ∃ i, closure (Analysis.Comparison.comparisonBox a b s t) ⊆ Ω i := by
    have hKcover : closure (Analysis.Comparison.comparisonBox a b s t) ⊆ ⋃ i, Ω i := by
      intro z hz
      obtain ⟨i, hi⟩ := hcover z
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    obtain ⟨S, hS⟩ := (hbox_compact a b s t hst).elim_finite_subcover Ω hopen hKcover
    refine ⟨S.sup id, ?_⟩
    intro z hz
    obtain ⟨i, hiS, hzi⟩ := Set.mem_iUnion₂.mp (hS hz)
    exact hnest (Finset.le_sup (f := id) hiS) hzi
  have hVsuper : IsSuperparabolic p univ V := by
    refine ⟨hVls, ?_, ?_, ?_⟩
    · intro z _
      exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hVlower z))
    · intro z hz
      have hne : V z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) (hVupper z)
      exact subset_closure ⟨hz, hne⟩
    · intro a b s t hab hst _hbox h hcont hpara hbd z hz
      obtain ⟨i, hboxi⟩ := hbox_in_domain a b s t hab hst
      have hbd' : ∀ y ∈ Analysis.Comparison.comparisonBoundary a b s t,
          (h y : EReal) ≤ (⨆ j : ℕ, u (i + j) y) := by
        intro y hy
        have hyi : y ∈ Ω i := hboxi
          (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
            a b s t hst hy)
        rw [← hlocal i y hyi]
        exact hbd y hy
      have hzΩ : z ∈ Ω i := hboxi (subset_closure hz)
      rw [hlocal i z hzΩ]
      exact (htail i).2.2.2 a b s t hab hst hboxi h hcont hpara hbd' z hz
  have hVmajor : V ∈ Supersolutions.Comparison.pointwiseMajorants p univ Ψ := by
    refine ⟨hVsuper, ?_⟩
    intro z _
    exact ⟨hVlower z, hVobstacle z⟩
  have hVleast : ∀ v ∈ Supersolutions.Comparison.pointwiseMajorants p univ Ψ,
      ∀ z, V z ≤ v z := by
    intro v hv z
    change (⨆ k : {k : ℕ // z ∈ Ω k}, u k.val z) ≤ v z
    apply iSup_le
    intro k
    have hvk : v ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k.1) Ψ := by
      refine ⟨PParabolic.IsSuperparabolic.restrict_open hv.1 (hopen k.1) (subset_univ _), ?_⟩
      intro y hy
      exact hv.2 y (subset_univ _ hy)
    exact hmin k.1 v hvk z k.2
  exact ⟨hVmajor, hVupper, hVleast, hlocal⟩

end PParabolic.Internal.TierD
