/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
import Mathlib.Order.Interval.Set.Infinite
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
open scoped Topology
namespace Wiener.Comparison

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_earliest_compact_slice {n : ℕ}
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (z₀ : PParabolic.Space n × ℝ) (hz₀ : z₀ ∈ F) (B : ℝ) (hzB : z₀.2 < B) :
    ∃ t : ℝ, t ≤ z₀.2 ∧ t < B ∧ (∃ x, (x,t) ∈ F) ∧
      (∀ z ∈ F, t ≤ z.2) ∧ IsCompact {x : PParabolic.Space n | (x,t) ∈ F} := by
  obtain ⟨z, hz, hmin⟩ := hF.exists_isMinOn ⟨z₀, hz₀⟩ continuous_snd.continuousOn
  refine ⟨z.2, hmin hz₀, lt_of_le_of_lt (hmin hz₀) hzB, ⟨z.1, hz⟩, hmin, ?_⟩
  have hc := (hF.inter_right ((isClosed_singleton (x := z.2)).preimage continuous_snd)).image continuous_fst
  have heq : Prod.fst '' (F ∩ Prod.snd ⁻¹' {z.2}) = {x : PParabolic.Space n | (x,z.2) ∈ F} := by
    ext x
    constructor
    · rintro ⟨⟨y,t⟩, ⟨hy, ht⟩, rfl⟩
      have ht' : t = z.2 := ht
      simpa only [mem_ofPred_eq, ht'] using hy
    · intro hx
      exact ⟨(x,z.2), ⟨hx, rfl⟩, rfl⟩
  rwa [heq] at hc

/-- A finite collection of nonempty real intervals admits distinct representatives. -/
private theorem exists_injective_interval_selection {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) (hlu : ∀ i, l i < u i) :
    ∃ f : ι → ℝ, Function.Injective f ∧ ∀ i, f i ∈ Ioo (l i) (u i) := by
  classical
  have aux (s : Finset ι) : ∃ f : ι → ℝ,
      Set.InjOn f s ∧ ∀ i ∈ s, f i ∈ Ioo (l i) (u i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f, hf, hmem⟩ := ih
      obtain ⟨v, hv, hvr⟩ := (Ioo_infinite (hlu i)).exists_notMem_finite
        (s.finite_toSet.image f)
      refine ⟨Function.update f i v, ?_, ?_⟩
      · intro j hj k hk he
        simp only [Finset.mem_coe, Finset.mem_insert] at hj hk
        rcases hj with hji | hj <;> rcases hk with hki | hk
        · exact hji.trans hki.symm
        · subst j
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          have he' : v = f k := by simpa only [Function.update_self, Function.update_of_ne hki] using he
          exact False.elim (hvr ⟨k, hk, he'.symm⟩)
        · subst k
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          have he' : f j = v := by simpa only [Function.update_self, Function.update_of_ne hji] using he
          exact False.elim (hvr ⟨j, hj, he'⟩)
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          apply hf hj hk
          simpa only [Function.update_of_ne hji, Function.update_of_ne hki] using he
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [Function.update_self] using hv
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa only [Function.update_of_ne hji] using hmem j hj
  obtain ⟨f, hf, hm⟩ := aux Finset.univ
  exact ⟨f, fun _ _ h => hf (Finset.mem_univ _) (Finset.mem_univ _) h,
    fun i => hm i (Finset.mem_univ i)⟩

/-- Compact spatial data admit a finite ball cover with a larger closed-ball buffer. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_buffered_finite_ball_cover {n : ℕ}
    (S V : Set (PParabolic.Space n)) (hS : IsCompact S) (hne : S.Nonempty)
    (hV : IsOpen V) (hSV : S ⊆ V) :
    ∃ (N : ℕ) (x : Fin N → PParabolic.Space n) (r : Fin N → ℝ),
      0 < N ∧ (∀ j, 0 < r j) ∧
      S ⊆ ⋃ j, Metric.ball (x j) (r j / 2) ∧
      ∀ j, Metric.closedBall (x j) (2 * r j) ⊆ V := by
  classical
  have hloc (x : S) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.val (2*r) ⊆ V := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV x.val (hSV x.property)
    refine ⟨ε/4, by positivity, ?_⟩
    intro y hy
    apply hb
    have hh := Metric.mem_closedBall.mp hy
    apply Metric.mem_ball.mpr
    linarith only [hh, hε]
  choose r hr hball using hloc
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover
    (fun x : S => Metric.ball x.val (r x / 2))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x,hx⟩))⟩)
  have hsne : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hj, _⟩ := mem_iUnion.mp hj
    exact ⟨j,hj⟩
  let e : Fin s.card ≃ s := (s.equivFin).symm
  refine ⟨s.card, fun j => (e j).val.val, fun j => r (e j).val,
    Finset.card_pos.mpr hsne, fun j => hr _, ?_, fun j => hball _⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hjs,hxj⟩ := mem_iUnion.mp hj
  refine mem_iUnion.mpr ⟨e.symm ⟨j,hjs⟩, ?_⟩
  simpa only [Equiv.apply_symm_apply] using hxj


/-- Distinct faces can be selected inside the buffered cover, uniformly robustly. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_robust_distinct_spatial_cover {n : ℕ}
    (S V : Set (PParabolic.Space n)) (hS : IsCompact S) (hne : S.Nonempty)
    (hV : IsOpen V) (hSV : S ⊆ V) :
    ∃ (N : ℕ) (a b : Fin N → PParabolic.Space n) (δ : ℝ), 0 < N ∧ 0 < δ ∧
      (∀ j i, a j i < b j i) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool =>
        if q.2 then b q.1 i else a q.1 i)) ∧
      S ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∧
      (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ⊆ V) ∧
      ∀ a' b' : Fin N → PParabolic.Space n,
        (∀ j i, |a' j i - a j i| < δ) →
        (∀ j i, |b' j i - b j i| < δ) →
        (∀ j i, a' j i < b' j i) ∧
        S ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j) ∧
        (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j)) ⊆ V) := by
  classical
  obtain ⟨N,x,r,hN,hr,hcov,hbuffer⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_buffered_finite_ball_cover S V hS hne hV hSV
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  let δ := r j₀ / 8
  have hδ : 0 < δ := div_pos (hr j₀) (by norm_num)
  have hδr (j : Fin N) : δ ≤ r j / 8 := by
    dsimp only [δ]
    exact div_le_div_of_nonneg_right (hmin j (Finset.mem_univ j)) (by norm_num)
  let face (i : Fin n) (q : Fin N × Bool) : ℝ :=
    if q.2 then x q.1 i + r q.1 else x q.1 i - r q.1
  have hsel (i : Fin n) : ∃ f : Fin N × Bool → ℝ,
      Function.Injective f ∧ ∀ q, f q ∈ Ioo (face i q - r q.1 / 8) (face i q + r q.1 / 8) := by
    apply Wiener.Comparison.exists_injective_interval_selection
    intro q
    have hh := hr q.1
    linarith only [hh]
  choose f hfinj hf using hsel
  let a : Fin N → PParabolic.Space n := fun j i => f i (j,false)
  let b : Fin N → PParabolic.Space n := fun j i => f i (j,true)
  have ha (j : Fin N) (i : Fin n) :
      x j i - r j - r j / 8 < a j i ∧ a j i < x j i - r j + r j / 8 := by
    exact hf i (j,false)
  have hb (j : Fin N) (i : Fin n) :
      x j i + r j - r j / 8 < b j i ∧ b j i < x j i + r j + r j / 8 := by
    exact hf i (j,true)
  have robust (a' b' : Fin N → PParabolic.Space n)
      (ha' : ∀ j i, |a' j i - a j i| < δ)
      (hb' : ∀ j i, |b' j i - b j i| < δ) :
      (∀ j i, a' j i < b' j i) ∧
      S ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j) ∧
      (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j)) ⊆ V) := by
    have habounds (j : Fin N) (i : Fin n) :
        x j i - 2*r j < a' j i ∧ a' j i < x j i - r j/2 := by
      have h1 := ha j i
      have h2 := abs_lt.mp (ha' j i)
      have h3 := hδr j
      have h4 := hr j
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3,h4]
    have hbbounds (j : Fin N) (i : Fin n) :
        x j i + r j/2 < b' j i ∧ b' j i < x j i + 2*r j := by
      have h1 := hb j i
      have h2 := abs_lt.mp (hb' j i)
      have h3 := hδr j
      have h4 := hr j
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3,h4]
    refine ⟨?_, ?_, ?_⟩
    · intro j i
      have h1 := (habounds j i).2
      have h2 := (hbbounds j i).1
      have h3 := hr j
      linarith only [h1,h2,h3]
    · intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov hy)
      have hd := (dist_pi_lt_iff (half_pos (hr j))).mp (Metric.mem_ball.mp hj)
      refine mem_iUnion.mpr ⟨j, ?_⟩
      intro i
      have hh := abs_lt.mp (show |y i - x j i| < r j/2 from by simpa only [Real.dist_eq] using hd i)
      have h1 := (habounds j i).2
      have h2 := (hbbounds j i).1
      constructor <;> linarith only [hh.1,hh.2,h1,h2]
    · intro j
      apply subset_trans (closure_minimal (t := Metric.closedBall (x j) (2*r j)) ?_
        Metric.isClosed_closedBall) (hbuffer j)
      intro y hy
      apply Metric.mem_closedBall.mpr
      apply (dist_pi_le_iff (mul_nonneg (by norm_num) (hr j).le)).mpr
      intro i
      rw [Real.dist_eq, abs_le]
      have h1 := (habounds j i).1
      have h2 := (hbbounds j i).2
      have hh := hy i
      constructor <;> linarith only [h1,h2,hh.1,hh.2]
  obtain ⟨hab,hcover,hcl⟩ := robust a b (by simpa only [sub_self, abs_zero] using fun _ _ => hδ)
    (by simpa only [sub_self, abs_zero] using fun _ _ => hδ)
  refine ⟨N,a,b,δ,hN,hδ,hab,?_,hcover,hcl,robust⟩
  intro i
  convert hfinj i using 1
  funext q
  rcases q with ⟨j, (_ | _)⟩ <;> rfl


/-- Whole earliest-slice paragraph, including uniform perturbation robustness. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_earliest_robust_distinct_box_cover {n : ℕ} (hn : 2 ≤ n)
    (U F : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hF : IsCompact F)
    (hFU : F ⊆ U) (z₀ : PParabolic.Space n × ℝ) (hz₀ : z₀ ∈ F)
    (B : ℝ) (hzB : z₀.2 < B) :
    ∃ t : ℝ, t ≤ z₀.2 ∧ t < B ∧ (∃ x, (x,t) ∈ F) ∧
      (∀ z ∈ F, t ≤ z.2) ∧
      IsCompact {x : PParabolic.Space n | (x,t) ∈ F} ∧
      ∃ (N : ℕ) (a b : Fin N → PParabolic.Space n) (δ : ℝ), 0 < N ∧ 0 < δ ∧
        (∀ j i, a j i < b j i) ∧
        (∀ i, Function.Injective (fun q : Fin N × Bool =>
          if q.2 then b q.1 i else a q.1 i)) ∧
        {x : PParabolic.Space n | (x,t) ∈ F} ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∧
        (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ {t} ⊆ U) ∧
        ∀ a' b' : Fin N → PParabolic.Space n,
          (∀ j i, |a' j i - a j i| < δ) →
          (∀ j i, |b' j i - b j i| < δ) →
          (∀ j i, a' j i < b' j i) ∧
          {x : PParabolic.Space n | (x,t) ∈ F} ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j) ∧
          (∀ j, closure (PParabolic.Analysis.Comparison.spatialBox (a' j) (b' j)) ×ˢ {t} ⊆ U) := by
  have _ : 2 ≤ n := hn
  obtain ⟨t,ht₀,htB,htne,htmin,htcompact⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_earliest_compact_slice F hF z₀ hz₀ B hzB
  let V : Set (PParabolic.Space n) := {x | (x,t) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
  have hSV : {x : PParabolic.Space n | (x,t) ∈ F} ⊆ V := fun _ hx => hFU hx
  obtain ⟨N,a,b,δ,hN,hδ,hab,hfaces,hcover,hcl,hrobust⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_robust_distinct_spatial_cover {x : PParabolic.Space n | (x,t) ∈ F} V
      htcompact htne hV hSV
  have lift (a b : PParabolic.Space n) (hh : closure (PParabolic.Analysis.Comparison.spatialBox a b) ⊆ V) :
      closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {t} ⊆ U := by
    rintro ⟨x,s⟩ ⟨hx,hs⟩
    have hs' : s = t := hs
    subst s
    exact hh hx
  refine ⟨t,ht₀,htB,htne,htmin,htcompact,N,a,b,δ,hN,hδ,hab,hfaces,hcover,
    fun j => lift _ _ (hcl j), ?_⟩
  intro a' b' ha' hb'
  obtain ⟨hab',hcover',hcl'⟩ := hrobust a' b' ha' hb'
  exact ⟨hab',hcover',fun j => lift _ _ (hcl' j)⟩

end Wiener.Comparison
