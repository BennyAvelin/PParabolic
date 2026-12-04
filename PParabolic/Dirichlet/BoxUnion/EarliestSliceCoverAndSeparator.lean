/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover
import PParabolic.Supersolutions.TimeTopology.EarliestSliceSlab
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.BoundarySeparator
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Wiener
open Wiener.Comparison
open scoped Topology
namespace Wiener.Resolutivity.Dirichlet

/-- The compact earliest slice has a robust finite cover by nondegenerate
coordinate boxes with distinct faces and closed slice in the given open set. -/
private theorem exists_earliest_slice_robust_box_cover {n : ℕ}
    (U F : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hF : IsCompact F)
    (hFU : F ⊆ U) (tstar : ℝ)
    (htslice : ∃ z ∈ F, z.2 = tstar)
    (hfirst : ∀ z ∈ F, tstar ≤ z.2) :
    ∃ (N : ℕ) (a b : Fin N → PParabolic.Space n) (δ : ℝ), 0 < N ∧ 0 < δ ∧
      (∀ j i, a j i < b j i) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool =>
        if q.2 then b q.1 i else a q.1 i)) ∧
      {x : PParabolic.Space n | (x,tstar) ∈ F} ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∧
      (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ {tstar} ⊆ U) ∧
      ∀ a' b' : Fin N → PParabolic.Space n,
        (∀ j i, |a' j i - a j i| < δ) →
        (∀ j i, |b' j i - b j i| < δ) →
        (∀ j i, a' j i < b' j i) ∧
        {x : PParabolic.Space n | (x,tstar) ∈ F} ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j) ∧
        (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j)) ×ˢ {tstar} ⊆ U) := by
  obtain ⟨z, hz, hzt⟩ := htslice
  obtain ⟨t, htle, _, htmem, htmin, hcompact⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_earliest_compact_slice F hF z hz (tstar + 1) (by linarith)
  have hteq : t = tstar := by
    apply le_antisymm
    · simpa only [hzt] using htle
    · obtain ⟨x, hx⟩ := htmem
      exact hfirst (x,t) hx
  subst t
  let S : Set (PParabolic.Space n) := {x | (x,tstar) ∈ F}
  let V : Set (PParabolic.Space n) := {x | (x,tstar) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
  have hSV : S ⊆ V := fun _ hx => hFU hx
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := htmem
    exact ⟨x, hx⟩
  obtain ⟨N,a,b,δ,hN,hδ,hab,hface,hcover,hclosed,hrobust⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_robust_distinct_spatial_cover S V hcompact hSne hV hSV
  have lift (a b : PParabolic.Space n) (hh : closure (PParabolic.Analysis.Comparison.spatialBox a b) ⊆ V) :
      closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {tstar} ⊆ U := by
    rintro ⟨x,s⟩ ⟨hx,hs⟩
    have hs' : s = tstar := Set.mem_singleton_iff.mp hs
    subst s
    exact hh hx
  refine ⟨N,a,b,δ,hN,hδ,hab,hface,hcover,?_,?_⟩
  · exact fun j => lift (a j) (b j) (hclosed j)
  · intro a' b' ha' hb'
    obtain ⟨hab',hcover',hclosed'⟩ := hrobust a' b' ha' hb'
    exact ⟨hab',hcover',fun j => lift (a' j) (b' j) (hclosed' j)⟩

/-- Apply the slab theorem to the earliest-slice cover. The conclusion identifies the union
`D` with these boxes and includes both hypotheses required by the slab theorem. -/
private theorem exists_earliest_slice_slab_use {n : ℕ}
    (U F : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hF : IsCompact F)
    (hFU : F ⊆ U) (tstar B : ℝ) (htB : tstar < B)
    (htslice : ∃ z ∈ F, z.2 = tstar)
    (hfirst : ∀ z ∈ F, tstar ≤ z.2) :
    ∃ (N : ℕ) (a b : Fin N → PParabolic.Space n) (δ σ τ : ℝ)
      (D : Set (PParabolic.Space n)),
      0 < N ∧ 0 < δ ∧ (∀ j i, a j i < b j i) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool =>
        if q.2 then b q.1 i else a q.1 i)) ∧
      D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∧
      {x : PParabolic.Space n | (x,tstar) ∈ F} ⊆ D ∧
      (∀ j, Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
      IsCompact (closure D) ∧
      (∀ z ∈ F, tstar ≤ z.2) ∧
      closure D ×ˢ {tstar} ⊆ U ∧
      Disjoint F (frontier D ×ˢ {tstar}) ∧
      (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ {tstar} ⊆ U) ∧
      (∀ a' b' : Fin N → PParabolic.Space n,
        (∀ j i, |a' j i - a j i| < δ) →
        (∀ j i, |b' j i - b j i| < δ) →
        (∀ j i, a' j i < b' j i) ∧
        {x : PParabolic.Space n | (x,tstar) ∈ F} ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j) ∧
        (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j)) ×ˢ {tstar} ⊆ U)) ∧
      σ < tstar ∧ tstar < τ ∧ τ < B ∧
      IsCompact (closure D ×ˢ Icc σ τ) ∧
      closure D ×ˢ Icc σ τ ⊆ U ∧
      Disjoint F (frontier D ×ˢ Icc σ τ) ∧
      Disjoint F ((closure D ×ˢ {σ}) ∪ (frontier D ×ˢ Icc σ τ)) := by
  obtain ⟨N,a,b,δ,hN,hδ,hab,hface,hcover,hclosed,hrobust⟩ :=
    exists_earliest_slice_robust_box_cover U F hU hF hFU tstar htslice hfirst
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
  have hDdef : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := rfl
  have hD : IsOpen D := isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (a j) (b j))
  have hK : IsCompact (⋃ j : Fin N, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :=
    isCompact_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (a j) (b j))
  have hDsubset : D ⊆ ⋃ j : Fin N, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    intro x hx
    obtain ⟨j,hxj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j,subset_closure hxj⟩
  have hclD : closure D ⊆ ⋃ j : Fin N, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) :=
    closure_minimal hDsubset hK.isClosed
  have hcD : IsCompact (closure D) := hK.of_isClosed_subset isClosed_closure hclD
  have hslice : closure D ×ˢ {tstar} ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have htt : t = tstar := Set.mem_singleton_iff.mp ht
    obtain ⟨j,hxj⟩ := Set.mem_iUnion.mp (hclD hx)
    have hpair : (x,tstar) ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ {tstar} :=
      ⟨hxj,rfl⟩
    have hU' := hclosed j hpair
    have heq : (x,tstar) = (x,t) := by simp only [htt]
    simpa only [heq] using hU'
  have hside : Disjoint F (frontier D ×ˢ {tstar}) := by
    apply Set.disjoint_left.mpr
    intro z hzF hzside
    rcases Set.mem_prod.mp hzside with ⟨hzfront,hzt⟩
    have hzt' : z.2 = tstar := Set.mem_singleton_iff.mp hzt
    have hzS : (z.1,tstar) ∈ F := by
      have heq : (z.1,tstar) = z := by
        cases z with
        | mk x t =>
            change t = tstar at hzt'
            subst t
            rfl
      rw [heq]
      exact hzF
    have hzD : z.1 ∈ D := hcover hzS
    rw [hD.frontier_eq] at hzfront
    have hznot : z.1 ∉ D := (Set.mem_sdiff z.1).mp hzfront |>.2
    exact hznot hzD
  obtain ⟨σ,τ,hσ,hτ,hτB,hcompact,hslab,hLat,hP⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_earliest_slice_slab U hU D hD hcD F hF tstar B htB
      hslice hfirst hside
  have hbounded (j : Fin N) : Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (a j) (b j)).isBounded.subset subset_closure
  exact ⟨N,a,b,δ,σ,τ,D,hN,hδ,hab,hface,hDdef,hcover,hbounded,hcD,hfirst,hslice,hside,
    hclosed,hrobust,hσ,hτ,hτB,hcompact,hslab,hLat,hP⟩

/-- Upper and lower semicontinuous extended-real functions with strict pointwise
separation on a compact metric space admit a continuous real strict separator. -/
private theorem exists_compact_metric_strict_EReal_separator
    {P : Type*} [MetricSpace P] [CompactSpace P]
    (α β : P → EReal) (hα : UpperSemicontinuous α)
    (hβ : LowerSemicontinuous β) (hsep : ∀ x, α x < β x) :
    ∃ (s : Finset P) (c : s → ℝ) (ρ : s → C(P,ℝ)) (f : C(P,ℝ)),
      (∀ x, ∃ i : s, α x < (c i : EReal) ∧ (c i : EReal) < β x) ∧
      (∀ i, tsupport (ρ i) ⊆ {x | α x < (c i : EReal) ∧ (c i : EReal) < β x}) ∧
      (∀ i x, 0 ≤ ρ i x) ∧
      (∀ x, ∑ i : s, ρ i x = 1) ∧
      f = ∑ i : s, (c i) • ρ i ∧
      ∀ x, α x < (f x : EReal) ∧ (f x : EReal) < β x := by
  classical
  by_cases hne : Nonempty P
  · choose c hc using fun x : P => EReal.exists_between_coe_real (hsep x)
    let O : P → Set P := fun x => {y | α y < (c x : EReal) ∧ (c x : EReal) < β y}
    have hO (x : P) : IsOpen (O x) := by
      change IsOpen ({y | α y < (c x : EReal)} ∩ {y | (c x : EReal) < β y})
      exact (hα.isOpen_preimage _).inter (hβ.isOpen_preimage _)
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover O hO
      (fun y _ => Set.mem_iUnion.mpr ⟨y,hc y⟩)
    obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := (Set.univ : Set P))
      isClosed_univ (fun i : s => O i.val) (fun i => hO i.val) (by
        intro y _
        obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
        exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hyi⟩)
    have hcover (y : P) : ∃ i : s,
        α y < (c i.val : EReal) ∧ (c i.val : EReal) < β y := by
      obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      exact ⟨⟨i,hi⟩,hyi⟩
    let f : C(P,ℝ) := ∑ i : s, (c i.val) • ρ i
    have hsum (y : P) : ∑ i : s, ρ i y = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ y)
    have hactive (i : s) (y : P) (hi : ρ i y ≠ 0) : y ∈ O i.val :=
      hρ i (subset_closure hi)
    have hfformula (y : P) : f y = ∑ i : s, c i.val * ρ i y := by
      simp only [f, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hstrictpoint (y : P) : α y < (f y : EReal) ∧ (f y : EReal) < β y := by
      have hstrict := hsep y
      have hpos : ∃ i : s, 0 < ρ i y := by
        by_contra h
        have hnon : ∀ i : s, ρ i y ≤ 0 := fun i => le_of_not_gt (fun hi => h ⟨i,hi⟩)
        have hsumNonpos : (∑ i : s, ρ i y) ≤ 0 := by
          calc
            (∑ i : s, ρ i y) ≤ ∑ i : s, (0 : ℝ) :=
              Finset.sum_le_sum (fun i _ => hnon i)
            _ = 0 := by simp only [Finset.sum_const_zero]
        rw [hsum y] at hsumNonpos
        norm_num at hsumNonpos
      constructor
      · by_cases hαbot : α y = ⊥
        · rw [hαbot]
          exact bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot (f y))
        · have hαtop : α y ≠ ⊤ := by
            intro h
            rw [h] at hstrict
            exact (not_lt_of_ge le_top) hstrict
          have hαcast : ((α y).toReal : EReal) = α y := EReal.coe_toReal hαtop hαbot
          have hαlocal (i : s) (hi : ρ i y ≠ 0) : (α y).toReal < c i.val := by
            have hh := (hactive i y hi).1
            rw [← hαcast] at hh
            exact EReal.coe_lt_coe_iff.mp hh
          have hαsum : (α y).toReal < ∑ i : s, c i.val * ρ i y := by
            calc
              (α y).toReal = ∑ i : s, (α y).toReal * ρ i y := by
                rw [← Finset.mul_sum, hsum y, mul_one]
              _ < ∑ i : s, c i.val * ρ i y := by
                apply Finset.sum_lt_sum
                · intro i _
                  by_cases hzero : ρ i y = 0
                  · simp only [hzero, mul_zero, le_rfl]
                  · exact mul_le_mul_of_nonneg_right (le_of_lt (hαlocal i hzero)) (ρ.nonneg i y)
                · obtain ⟨i,hi⟩ := hpos
                  exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (hαlocal i (ne_of_gt hi)) hi⟩
          have hαf : (α y).toReal < f y := by rw [hfformula y]; exact hαsum
          rw [← hαcast]
          exact EReal.coe_lt_coe_iff.mpr hαf
      · by_cases hβtop : β y = ⊤
        · rw [hβtop]
          exact lt_top_iff_ne_top.mpr (EReal.coe_ne_top (f y))
        · have hβbot : β y ≠ ⊥ := by
            intro h
            rw [h] at hstrict
            exact (not_lt_of_ge bot_le) hstrict
          have hβcast : ((β y).toReal : EReal) = β y := EReal.coe_toReal hβtop hβbot
          have hβlocal (i : s) (hi : ρ i y ≠ 0) : c i.val < (β y).toReal := by
            have hh := (hactive i y hi).2
            rw [← hβcast] at hh
            exact EReal.coe_lt_coe_iff.mp hh
          have hβsum : ∑ i : s, c i.val * ρ i y < (β y).toReal := by
            calc
              ∑ i : s, c i.val * ρ i y < ∑ i : s, (β y).toReal * ρ i y := by
                apply Finset.sum_lt_sum
                · intro i _
                  by_cases hzero : ρ i y = 0
                  · simp only [hzero, mul_zero, le_rfl]
                  · exact mul_le_mul_of_nonneg_right (le_of_lt (hβlocal i hzero)) (ρ.nonneg i y)
                · obtain ⟨i,hi⟩ := hpos
                  exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (hβlocal i (ne_of_gt hi)) hi⟩
              _ = (β y).toReal := by rw [← Finset.mul_sum, hsum y, mul_one]
          have hβf : f y < (β y).toReal := by rw [hfformula y]; exact hβsum
          rw [← hβcast]
          exact EReal.coe_lt_coe_iff.mpr hβf
    refine ⟨s, (fun i => c i.val), ρ, f, hcover, ?_, ?_, hsum, ?_, hstrictpoint⟩
    · intro i
      simpa only [O] using hρ i
    · intro i y
      exact ρ.nonneg i y
    · rfl
  · refine ⟨∅, (fun i => False.elim (Finset.notMem_empty i.val i.property)),
      (fun i => False.elim (Finset.notMem_empty i.val i.property)),
      (∑ i : (∅ : Finset P), (False.elim (Finset.notMem_empty i.val i.property) : ℝ) •
        (False.elim (Finset.notMem_empty i.val i.property) : C(P,ℝ))), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      exact (hne ⟨y⟩).elim
    · intro i
      exact False.elim (Finset.notMem_empty i.val i.property)
    · intro i y
      exact False.elim (Finset.notMem_empty i.val i.property)
    · intro y
      exact (hne ⟨y⟩).elim
    · rfl
    · intro y
      exact (hne ⟨y⟩).elim

/-- Cover the compact earliest slice by bounded nondegenerate coordinate
boxes with distinct faces, extend the cover to a contained slab avoiding the
parabolic boundary, and strictly separate semicontinuous data on compact metric
spaces. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exists_earliest_slice_cover_and_separator {n : ℕ} (hn : 1 ≤ n)
    (U F : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hF : IsCompact F)
    (hFU : F ⊆ U) (tstar B : ℝ) (htB : tstar < B)
    (htslice : ∃ z ∈ F, z.2 = tstar)
    (hfirst : ∀ z ∈ F, tstar ≤ z.2) :
    ∃ (N : ℕ) (a b : Fin N → PParabolic.Space n) (σ τ : ℝ) (D : Set (PParabolic.Space n)),
      0 < N ∧
      (∀ j i, a j i < b j i) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool =>
        if q.2 then b q.1 i else a q.1 i)) ∧
      (∀ j, Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
      D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∧
      {x : PParabolic.Space n | (x,tstar) ∈ F} ⊆ D ∧
      σ < tstar ∧ tstar < τ ∧ τ < B ∧
      closure D ×ˢ Icc σ τ ⊆ U ∧
      Disjoint F ((closure D ×ˢ {σ}) ∪ (frontier D ×ˢ Icc σ τ)) ∧
      (∀ {X : Type*} [MetricSpace X] [CompactSpace X]
        (α β : X → EReal) (_hα : UpperSemicontinuous α)
        (_hβ : LowerSemicontinuous β) (_hsep : ∀ x, α x < β x),
        ∃ f : C(X,ℝ), ∀ x, α x < (f x : EReal) ∧ (f x : EReal) < β x) := by
  have _ : 1 ≤ n := hn
  obtain ⟨N,a,b,δ,σ,τ,D,hN,hδ,hab,hface,hDdef,hcover,hbounded,hcD,_,_,_,hclosed,
      hrobust,hσ,hτ,hτB,hcompact,hslab,hLat,hP⟩ :=
    Wiener.Resolutivity.Dirichlet.exists_earliest_slice_slab_use U F hU hF hFU tstar B htB htslice hfirst
  refine ⟨N,a,b,σ,τ,D,hN,hab,hface,hbounded,hDdef,hcover,hσ,hτ,hτB,hslab,hP,?_
    ⟩
  intro X _ _ α β hα hβ hsep
  obtain ⟨_,_,_,f,_,_,_,_,_,hstrict⟩ :=
    Wiener.Resolutivity.Dirichlet.exists_compact_metric_strict_EReal_separator α β hα hβ hsep
  exact ⟨f,hstrict⟩

end Wiener.Resolutivity.Dirichlet
