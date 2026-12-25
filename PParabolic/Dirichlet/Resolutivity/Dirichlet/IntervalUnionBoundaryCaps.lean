/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionComponents
public import PParabolic.Elliptic.PoissonTimeData
import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison


/-- A bounded, nonempty, connected open subset of the line is one interval. -/
private theorem bounded_open_connected_real_is_interval (S : Set ℝ)
    (hne : S.Nonempty) (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hc : IsConnected S) :
    ∃ l r : ℝ, l < r ∧ S = Ioo l r := by
  obtain ⟨hlb, hub⟩ := isBounded_iff_bddBelow_bddAbove.mp hb
  have hinside : ∀ x ∈ S, sInf S < x ∧ x < sSup S := by
    intro x hx
    obtain ⟨l,r,hxI,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨y, hly, hyx⟩ := exists_between hxI.1
    obtain ⟨z, hxz, hzr⟩ := exists_between hxI.2
    exact ⟨(csInf_le hlb (hI ⟨hly, hyx.trans hxI.2⟩)).trans_lt hyx,
      hxz.trans_le (le_csSup hub (hI ⟨hxI.1.trans hxz, hzr⟩))⟩
  obtain ⟨x, hx⟩ := hne
  refine ⟨sInf S, sSup S, (hinside x hx).1.trans (hinside x hx).2, ?_⟩
  ext z
  constructor
  · exact hinside z
  · intro hz
    obtain ⟨y, hy, hyz⟩ := (csInf_lt_iff hlb ⟨x, hx⟩).mp hz.1
    obtain ⟨w, hw, hzw⟩ := (lt_csSup_iff hub ⟨x, hx⟩).mp hz.2
    exact hc.2.ordConnected.out hy hw ⟨hyz.le, hzw.le⟩
/-- The distinct-endpoint union has finitely many separated open interval components. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_interval_union_components {N : ℕ}
    (a b : Fin N → PParabolic.Space 1) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    ∃ (M : ℕ) (C : Fin M → Set (PParabolic.Space 1)),
      D = ⋃ k, C k ∧
      (∀ k, ∃ l r : ℝ, l < r ∧ C k = {x | x 0 ∈ Ioo l r}) ∧
      (∀ k, ∀ x ∈ C k, connectedComponentIn D x = C k) ∧
      Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))) ∧
      (∀ k, (C k).Nonempty ∧ IsOpen (C k) ∧ Bornology.IsBounded (C k)) := by
  classical
  dsimp only
  obtain ⟨M, C, hD, hprop, hcomponent, hsep⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_component_geometry (n := 1) a b hab hfaces
  refine ⟨M, C, hD, ?_, hcomponent, hsep, ?_⟩
  intro k
  let e : PParabolic.Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
  have hb : Bornology.IsBounded (e '' C k) :=
    (((hprop k).2.2.1.isCompact_closure.image e.continuous).isBounded).subset
      (image_mono subset_closure)
  have hconn : IsConnected (e '' C k) :=
    (hprop k).2.2.2.image e e.continuous.continuousOn
  obtain ⟨l, r, hlr, heq⟩ := Wiener.Comparison.bounded_open_connected_real_is_interval (e '' C k)
    ((hprop k).1.image e) (e.isOpenMap _ (hprop k).2.1) hb hconn
  refine ⟨l, r, hlr, ?_⟩
  ext x
  have hx : x ∈ C k ↔ e x ∈ e '' C k := by
    constructor
    · exact fun h => ⟨x, h, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact (e.injective hxy ▸ hy)
  rw [hx, heq]
  rfl
  · intro k
    exact ⟨(hprop k).1, (hprop k).2.1, (hprop k).2.2.1⟩

private theorem interval_union_frontier_endpoint {N : ℕ}
    (a b : Fin N → PParabolic.Space 1) (_hab : ∀ j i, a j i < b j i)
    {x : PParabolic.Space 1} (hx : x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    ∃ j, x 0 = a j 0 ∨ x 0 = b j 0 := by
  have hDopen : IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) :=
    isOpen_iUnion (fun j => by
      change IsOpen {y : PParabolic.Space 1 | ∀ i, y i ∈ Ioo (a j i) (b j i)}
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i)))
  rw [hDopen.frontier_eq] at hx
  have hclosure :
      closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) =
        ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    rw [closure_iUnion_of_finite]
  rw [hclosure] at hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx.1
  have hbnd := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (a j) (b j) hj 0
  have hnot : x 0 ∉ Ioo (a j 0) (b j 0) := by
    intro hI
    apply hx.2
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    intro i
    fin_cases i
    simpa using hI
  by_cases hleft : x 0 = a j 0
  · exact ⟨j, Or.inl hleft⟩
  · by_cases hright : x 0 = b j 0
    · exact ⟨j, Or.inr hright⟩
    · have hleft' : a j 0 < x 0 := lt_of_le_of_ne hbnd.1 (Ne.symm hleft)
      have hright' : x 0 < b j 0 := lt_of_le_of_ne hbnd.2 hright
      exact (hnot ⟨hleft', hright'⟩).elim

/-- The connected components of a finite union of separated intervals are intervals with
endpoints inherited from the original boxes and the prescribed data at the selected boundary
point. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_interval_union_components_source_data {N : ℕ}
    (a b : Fin N → PParabolic.Space 1) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x₀ : PParabolic.Space 1) (hx₀ : x₀ ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    ∃ M : ℕ, ∃ C : Fin M → Set (PParabolic.Space 1), ∃ l r : Fin M → ℝ,
      D = ⋃ k, C k ∧
      (∃ j, x₀ 0 = a j 0 ∨ x₀ 0 = b j 0) ∧
      (∀ k, IsOpen (C k) ∧ Bornology.IsBounded (C k) ∧
        ∃ j, l k = a j 0 ∨ l k = b j 0) ∧
      (∀ k, l k < r k ∧ C k = {x | x 0 ∈ Ioo (l k) (r k)}) ∧
      (∀ k, ∀ x ∈ C k, connectedComponentIn D x = C k) ∧
      Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))) ∧
      (∀ k, ∃ j, r k = a j 0 ∨ r k = b j 0) ∧
      (∃ g : ℝ → ℝ, g (x₀ 0) = 0 ∧
        (∀ k, g (l k) = (if l k = x₀ 0 then 0 else 1) ∧
          g (r k) = (if r k = x₀ 0 then 0 else 1))) := by
  classical
  dsimp only
  obtain ⟨M, C, hD, hinterval, hcomponent, hsep, hgeometry⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_interval_union_components a b hab hfaces
  choose l r hlr hC using hinterval
  have hDopen : IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    exact isOpen_iUnion (fun j => by
      change IsOpen {y : PParabolic.Space 1 | ∀ i, y i ∈ Ioo (a j i) (b j i)}
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i)))
  have hcomponent_closure (k : Fin M) (t : ℝ) (ht : t = l k ∨ t = r k) :
      (Pi.single 0 t : PParabolic.Space 1) ∈ closure (C k) := by
    let e : PParabolic.Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
    have he (x : PParabolic.Space 1) : e x = x 0 := by simp [e]
    have hpre : C k = e ⁻¹' Ioo (l k) (r k) := by
      ext x
      rw [hC k]
      simp [he]
    have hcl : closure (e ⁻¹' Ioo (l k) (r k)) = e ⁻¹' Icc (l k) (r k) := by
      calc
        _ = e ⁻¹' closure (Ioo (l k) (r k)) :=
          (e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous
            (Ioo (l k) (r k))).symm
        _ = _ := congrArg (fun s : Set ℝ => e ⁻¹' s)
          (closure_Ioo (ne_of_lt (hlr k)))
    rw [hpre, hcl]
    have hcoord : e (Pi.single 0 t) = t := by simp [he]
    change e (Pi.single 0 t) ∈ Icc (l k) (r k)
    rw [hcoord]
    change l k ≤ t ∧ t ≤ r k
    rcases ht with htl | htr
    · rw [htl]
      exact ⟨le_rfl, (hlr k).le⟩
    · rw [htr]
      exact ⟨(hlr k).le, le_rfl⟩
  have hcomponent_left_not (k : Fin M) :
      (Pi.single 0 (l k) : PParabolic.Space 1) ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := by
    intro hx
    rw [hD] at hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    by_cases hEq : j = k
    · subst j
      rw [hC k] at hj
      simp [Pi.single] at hj
    · have hxjcl := subset_closure hj
      have hxkcl := hcomponent_closure k (l k) (Or.inl rfl)
      exact (Set.disjoint_left.mp (hsep hEq)) hxjcl hxkcl
  have hcomponent_right_not (k : Fin M) :
      (Pi.single 0 (r k) : PParabolic.Space 1) ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := by
    intro hx
    rw [hD] at hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    by_cases hEq : j = k
    · subst j
      rw [hC k] at hj
      simp [Pi.single] at hj
    · have hxjcl := subset_closure hj
      have hxkcl := hcomponent_closure k (r k) (Or.inr rfl)
      exact (Set.disjoint_left.mp (hsep hEq)) hxjcl hxkcl
  have hleftfront (k : Fin M) :
      (Pi.single 0 (l k) : PParabolic.Space 1) ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    rw [hDopen.frontier_eq]
    refine ⟨closure_mono (by
      intro x hx
      rw [hD]
      exact Set.mem_iUnion.mpr ⟨k, hx⟩)
      (hcomponent_closure k (l k) (Or.inl rfl)), hcomponent_left_not k⟩
  have hrightfront (k : Fin M) :
      (Pi.single 0 (r k) : PParabolic.Space 1) ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    rw [hDopen.frontier_eq]
    refine ⟨closure_mono (by
      intro x hx
      rw [hD]
      exact Set.mem_iUnion.mpr ⟨k, hx⟩)
      (hcomponent_closure k (r k) (Or.inr rfl)), hcomponent_right_not k⟩
  let g : ℝ → ℝ := fun t => if t = x₀ 0 then 0 else 1
  refine ⟨M, C, l, r, hD, ?_, ?_⟩
  · exact Wiener.Comparison.interval_union_frontier_endpoint a b hab hx₀
  · refine ⟨?_, ?_⟩
    · intro k
      refine ⟨(hgeometry k).2.1, (hgeometry k).2.2, ?_⟩
      obtain ⟨j, hj⟩ := Wiener.Comparison.interval_union_frontier_endpoint a b hab (hleftfront k)
      exact ⟨j, hj⟩
    · refine ⟨?_, ?_⟩
      · intro k
        exact ⟨hlr k, hC k⟩
      · refine ⟨hcomponent, ?_⟩
        refine ⟨hsep, ?_⟩
        refine ⟨?_, ?_⟩
        · intro k
          obtain ⟨j, hj⟩ := Wiener.Comparison.interval_union_frontier_endpoint a b hab (hrightfront k)
          exact ⟨j, hj⟩
        · refine ⟨g, ?_⟩
          refine ⟨?_, ?_⟩
          · simp [g]
          · intro k
            constructor <;> simp [g]

/-- Continuous functions on finitely many disjoint closed pieces glue continuously
on their union, with their original values. -/
private theorem finite_separated_closed_gluing {ι : Type*} [Fintype ι]
    (K : ι → Set (PParabolic.Space 1)) (f : ι → PParabolic.Space 1 → ℝ)
    (hclosed : ∀ i, IsClosed (K i))
    (hsep : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hcont : ∀ i, Continuous (f i)) :
    let S := ⋃ i, K i
    ContinuousOn (fun x => ∑ i, (K i).indicator (f i) x) S ∧
    ∀ i x, x ∈ K i → (∑ j, (K j).indicator (f j) x) = f i x := by
  classical
  dsimp only
  have heq (i : ι) (x : PParabolic.Space 1) (hx : x ∈ K i) :
      (∑ j, (K j).indicator (f j) x) = f i x := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_, indicator_of_mem hx]
    intro j _ hji
    apply indicator_of_notMem
    intro hxj
    exact Set.disjoint_left.mp (hsep hji) hxj hx
  refine ⟨?_, heq⟩
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  let W : Set (PParabolic.Space 1) := (⋃ j ∈ Finset.univ.erase i, K j)ᶜ
  have hW : IsOpen W := (isClosed_biUnion_finset (fun j _ => hclosed j)).isOpen_compl
  have hxW : x ∈ W := by
    intro hxother
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxother
    obtain ⟨hji, hxj⟩ := mem_iUnion.mp hj
    have hne := (Finset.mem_erase.mp hji).1
    exact Set.disjoint_left.mp (hsep hne) hxj hxi
  apply ((hcont i).continuousAt.continuousWithinAt).congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hxW), self_mem_nhdsWithin] with y hyW hyS
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyS
    have hj : j = i := by
      by_contra hne
      exact hyW (mem_iUnion.mpr ⟨j,mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,hyj⟩⟩)
    subst j
    exact heq i y hyj
  · exact heq i x hxi


/-- Notation for the signed inverse power in the component formula. -/
local notation "signedPowerRoot " q:arg s:arg =>
  (if 0 ≤ s then s ^ q else -((-s) ^ q))

/-- The signed power is continuous and strictly increasing for positive exponent. -/
private theorem signedPowerRoot_continuous_strictMono {q : ℝ} (hq : 0 < q) :
    Continuous (fun x : ℝ => signedPowerRoot q x) ∧ StrictMono (fun x : ℝ => signedPowerRoot q x) := by
  have hp : Continuous (fun x : ℝ => x ^ q) := Real.continuous_rpow_const hq.le
  have hn : Continuous (fun x : ℝ => -((-x) ^ q)) := (hp.comp continuous_neg).neg
  constructor
  · exact (hp.if_le hn continuous_const continuous_id (by
      intro x hx
      have hx0 : x = 0 := hx.symm
      subst x
      simp only [neg_zero, Real.zero_rpow hq.ne', neg_zero])).congr (by
        intro x
        rfl)
  · intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := hx.trans hxy.le
      simp only [if_pos hx, if_pos hy]
      exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos hq) hx hy hxy
    · by_cases hy : 0 ≤ y
      · simp only [if_neg hx, if_pos hy]
        have hp0 : 0 < (-x) ^ q := Real.rpow_pos_of_pos (neg_pos.mpr (lt_of_not_ge hx)) q
        have hpy : 0 ≤ y ^ q := Real.rpow_nonneg hy q
        linarith
      · simp only [if_neg hx, if_neg hy]
        have hnegx : 0 ≤ -x := (neg_pos.mpr (lt_of_not_ge hx)).le
        have hnegy : 0 ≤ -y := (neg_pos.mpr (lt_of_not_ge hy)).le
        have hm := (Real.strictMonoOn_rpow_Ici_of_exponent_pos hq) hnegy hnegx (neg_lt_neg hxy)
        linarith
/-- The integral in the componentwise boundary-value equation is continuous and strictly increasing. -/
private theorem signedPowerRoot_interval_integral_continuous_strictMono {q l r : ℝ}
    (hq : 0 < q) (hlr : l < r) :
    Continuous (fun c => ∫ x in l..r, signedPowerRoot q (c-x)) ∧
    StrictMono (fun c => ∫ x in l..r, signedPowerRoot q (c-x)) := by
  obtain ⟨hcont, hmono⟩ := signedPowerRoot_continuous_strictMono hq
  have hc : Continuous (fun c => ∫ x in Icc l r, signedPowerRoot q (c-x)) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact hcont.comp (continuous_fst.sub continuous_snd)
  have heq (c : ℝ) : (∫ x in l..r, signedPowerRoot q (c-x)) =
      ∫ x in Icc l r, signedPowerRoot q (c-x) := by
    rw [intervalIntegral.integral_of_le hlr.le, integral_Icc_eq_integral_Ioc]
  constructor
  · simpa only [heq] using hc
  · intro c d hcd
    have hcint : IntervalIntegrable (fun x => signedPowerRoot q (c-x)) volume l r :=
      (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable l r
    have hdint : IntervalIntegrable (fun x => signedPowerRoot q (d-x)) volume l r :=
      (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable l r
    have hpos : 0 < ∫ x in l..r, (signedPowerRoot q (d-x)-signedPowerRoot q (c-x)) := by
      apply intervalIntegral.integral_pos hlr
      · exact ((hcont.comp (continuous_const.sub continuous_id)).sub
          (hcont.comp (continuous_const.sub continuous_id))).continuousOn
      · intro x hx
        exact sub_nonneg.mpr (hmono (sub_lt_sub_right hcd x)).le
      · refine ⟨l, ⟨le_rfl, hlr.le⟩, ?_⟩
        exact sub_pos.mpr (hmono (sub_lt_sub_right hcd l))
    rw [intervalIntegral.integral_sub hdint hcint] at hpos
    linarith

private theorem signedPowerRoot_interval_integral_lower_tail {q l r : ℝ}
    (hq : 0 < q) (hlr : l < r) {c : ℝ} :
    (r-l) * signedPowerRoot q (c-r) ≤
      ∫ x in l..r, signedPowerRoot q (c-x) := by
  obtain ⟨hcont, hmono⟩ := signedPowerRoot_continuous_strictMono hq
  have hf : IntervalIntegrable (fun x : ℝ => signedPowerRoot q (c-x)) volume l r :=
    (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable l r
  have hpoint : ∀ x ∈ Icc l r, signedPowerRoot q (c-r) ≤ signedPowerRoot q (c-x) := by
    intro x hx
    exact hmono.monotone (by linarith [hx.2])
  have h := intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const hf hpoint
  rw [intervalIntegral.integral_const] at h
  change (r-l) * signedPowerRoot q (c-r) ≤
    ∫ x in l..r, signedPowerRoot q (c-x)
  exact h

private theorem signedPowerRoot_interval_integral_upper_tail {q l r : ℝ}
    (hq : 0 < q) (hlr : l < r) {c : ℝ} :
    ∫ x in l..r, signedPowerRoot q (c-x) ≤
      (r-l) * signedPowerRoot q (c-l) := by
  obtain ⟨hcont, hmono⟩ := signedPowerRoot_continuous_strictMono hq
  have hf : IntervalIntegrable (fun x : ℝ => signedPowerRoot q (c-x)) volume l r :=
    (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable l r
  have hpoint : ∀ x ∈ Icc l r, signedPowerRoot q (c-x) ≤ signedPowerRoot q (c-l) := by
    intro x hx
    exact hmono.monotone (by linarith [hx.1])
  have h := intervalIntegral.integral_mono_on hlr.le hf intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const] at h
  change (∫ x in l..r, signedPowerRoot q (c-x)) ≤
    (r-l) * signedPowerRoot q (c-l)
  exact h

private theorem signedPowerRoot_interval_integral_tendsto {q l r : ℝ}
    (hq : 0 < q) (hlr : l < r) :
    Tendsto (fun c => ∫ x in l..r, signedPowerRoot q (c-x)) atTop atTop ∧
    Tendsto (fun c => ∫ x in l..r, signedPowerRoot q (c-x)) atBot atBot := by
  obtain ⟨_, hrootmono⟩ := signedPowerRoot_continuous_strictMono hq
  have hδ : 0 < r-l := sub_pos.mpr hlr
  constructor
  · apply Filter.tendsto_atTop.2
    intro y
    have htend := (tendsto_atTop.mp (tendsto_rpow_atTop hq)) ((|y|+1)/(r-l))
    obtain ⟨t, ht, ht1⟩ := (htend.and (eventually_ge_atTop (1 : ℝ))).exists
    have hhigh : |y|+1 ≤ (r-l)*t^q := by
      simpa only [mul_comm] using (div_le_iff₀ hδ).mp ht
    refine Filter.eventually_atTop.2 ⟨r+t, ?_⟩
    intro c hc
    have htail := signedPowerRoot_interval_integral_lower_tail (c := c) hq hlr
    have hroot : t^q ≤ signedPowerRoot q (c-r) := by
      have hmono := hrootmono.monotone (by linarith : t ≤ c-r)
      have htroot : signedPowerRoot q t = t^q := by
        rw [if_pos (le_trans zero_le_one ht1)]
      calc
        t^q = signedPowerRoot q t := htroot.symm
        _ ≤ signedPowerRoot q (c-r) := hmono
    calc
      y ≤ |y|+1 := by have := le_abs_self y; linarith
      _ ≤ (r-l)*t^q := hhigh
      _ ≤ (r-l)*signedPowerRoot q (c-r) := mul_le_mul_of_nonneg_left hroot hδ.le
      _ ≤ ∫ x in l..r, signedPowerRoot q (c-x) := htail
  · apply Filter.tendsto_atBot.2
    intro y
    have htend := (tendsto_atTop.mp (tendsto_rpow_atTop hq)) ((|y|+1)/(r-l))
    obtain ⟨t, ht, ht1⟩ := (htend.and (eventually_ge_atTop (1 : ℝ))).exists
    have hhigh : |y|+1 ≤ (r-l)*t^q := by
      simpa only [mul_comm] using (div_le_iff₀ hδ).mp ht
    refine Filter.eventually_atBot.2 ⟨l-t, ?_⟩
    intro c hc
    have htail := signedPowerRoot_interval_integral_upper_tail (c := c) hq hlr
    have hroot : signedPowerRoot q (c-l) ≤ -(t^q) := by
      have hmono := hrootmono.monotone (by linarith : c-l ≤ -t)
      have hneg : ¬ 0 ≤ -t := by linarith
      have htroot : signedPowerRoot q (-t) = -(t^q) := by
        rw [if_neg hneg]
        simp
      rw [htroot] at hmono
      exact hmono
    have hneg : -(r-l)*t^q ≤ y := by
      have h1 : -((r-l)*t^q) ≤ -(|y|+1) := neg_le_neg hhigh
      have h2 : -(|y|+1) ≤ y := by linarith [neg_abs_le y]
      linarith
    calc
      (∫ x in l..r, signedPowerRoot q (c-x)) ≤ (r-l)*signedPowerRoot q (c-l) := htail
      _ ≤ (r-l) * (-(t^q)) := mul_le_mul_of_nonneg_left hroot hδ.le
      _ = -(r-l)*t^q := by ring
      _ ≤ y := hneg

/-- The actual interval integral has a unique integration constant for every endpoint difference. -/
private theorem signedPowerRoot_interval_integral_exists_unique {q l r : ℝ}
    (hq : 0 < q) (hlr : l < r) (y : ℝ) :
    ∃! c : ℝ, (∫ x in l..r, signedPowerRoot q (c-x)) = y := by
  let J : ℝ → ℝ := fun c => ∫ x in l..r, signedPowerRoot q (c-x)
  obtain ⟨hJc, hJm⟩ := signedPowerRoot_interval_integral_continuous_strictMono hq hlr
  obtain ⟨hφc, hφm⟩ := signedPowerRoot_continuous_strictMono hq
  have hδ : 0 < r-l := sub_pos.mpr hlr
  have htend := (tendsto_atTop.mp (tendsto_rpow_atTop hq)) ((|y|+1)/(r-l))
  obtain ⟨t, ht, ht1⟩ := (htend.and (eventually_ge_atTop (1 : ℝ))).exists
  have ht0 : 0 < t := by linarith
  have hhigh : |y|+1 ≤ (r-l)*t^q := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp ht
  let c₁ := l-t
  let c₂ := r+t
  have hc₁ (x : ℝ) (hx : x ∈ Icc l r) : signedPowerRoot q (c₁-x) ≤ -(t^q) := by
    have hle : c₁-x ≤ -t := by dsimp [c₁]; linarith [hx.1]
    have htneg : ¬ 0 ≤ -t := by linarith
    simpa only [if_neg htneg, neg_neg] using hφm.monotone hle
  have hc₂ (x : ℝ) (hx : x ∈ Icc l r) : t^q ≤ signedPowerRoot q (c₂-x) := by
    have hle : t ≤ c₂-x := by dsimp [c₂]; linarith [hx.2]
    simpa only [if_pos ht0.le] using hφm.monotone hle
  have hint (c : ℝ) : IntervalIntegrable (fun x => signedPowerRoot q (c-x)) volume l r :=
    (hφc.comp (continuous_const.sub continuous_id)).intervalIntegrable l r
  have hlo : J c₁ ≤ y := by
    have h := intervalIntegral.integral_mono_on hlr.le (hint c₁)
      (intervalIntegrable_const) hc₁
    rw [intervalIntegral.integral_const] at h
    change J c₁ ≤ (r-l)*(-(t^q)) at h
    have hya := neg_le_abs y
    nlinarith only [h, hhigh, hya]
  have hhi : y ≤ J c₂ := by
    have h := intervalIntegral.integral_mono_on hlr.le (intervalIntegrable_const)
      (hint c₂) hc₂
    rw [intervalIntegral.integral_const] at h
    change (r-l)*t^q ≤ J c₂ at h
    have hya := le_abs_self y
    linarith only [h, hhigh, hya]
  have horder : c₁ ≤ c₂ := by dsimp [c₁,c₂]; linarith
  obtain ⟨c, _hc, hcy⟩ := intermediate_value_Icc horder hJc.continuousOn ⟨hlo, hhi⟩
  refine ⟨c, hcy, ?_⟩
  intro d hd
  exact hJm.injective (hd.trans hcy.symm)
/-- The signed root inverts the one-dimensional p-flux, including at zero. -/
private theorem signedPowerRoot_flux_inverse (p : PParabolic.Exponent) (s : ℝ) :
    let q := 1/(p.val-1)
    |signedPowerRoot q s| ^ (p.val-2) * signedPowerRoot q s = s := by
  dsimp only
  let q : ℝ := 1/(p.val-1)
  change |signedPowerRoot q s| ^ (p.val-2) * signedPowerRoot q s = s
  have hp : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hq : 0 < q := div_pos zero_lt_one hp
  have hexp : q * (p.val-2+1) = 1 := by
    dsimp [q]
    field_simp
    ring
  have hpower (x : ℝ) (hx : 0 < x) : (x^q)^(p.val-2)*(x^q) = x := by
    have hxq : 0 < x^q := Real.rpow_pos_of_pos hx q
    calc
      _ = (x^q)^(p.val-2)*(x^q)^((1 : ℝ)) := by rw [Real.rpow_one]
      _ = (x^q)^(p.val-2+1) := (Real.rpow_add hxq _ _).symm
      _ = x^(q*(p.val-2+1)) := (Real.rpow_mul hx.le _ _).symm
      _ = x := by rw [hexp, Real.rpow_one]
  by_cases hs : 0 < s
  · have hp0 : 0 ≤ s^q := (Real.rpow_pos_of_pos hs q).le
    simp only [if_pos hs.le, abs_of_nonneg hp0]
    exact hpower s hs
  · by_cases hz : s = 0
    · subst s
      simp only [le_refl, if_true, Real.zero_rpow hq.ne', abs_zero, mul_zero]
    · have hsn : s < 0 := lt_of_le_of_ne (le_of_not_gt hs) hz
      have hneg : 0 < -s := neg_pos.mpr hsn
      have hp0 : 0 ≤ (-s)^q := (Real.rpow_pos_of_pos hneg q).le
      rw [show signedPowerRoot q s = -((-s)^q) from if_neg (not_le.mpr hsn)]
      rw [abs_neg, abs_of_nonneg hp0, mul_neg, hpower (-s) hneg, neg_neg]

private theorem one_dimensional_root_flux (p : PParabolic.Exponent) (s : ℝ) :
    PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun _ : Fin 1 =>
      signedPowerRoot (1/(p.val-1)) s)) =
      PParabolic.HilbertVec.ofVec (fun _ : Fin 1 => s) := by
  have hnorm (v : ℝ) :
      ‖PParabolic.HilbertVec.ofVec (fun _ : Fin 1 => v)‖ = |v| := by
    rw [← PParabolic.Analysis.spatialLength_eq_norm]
    simp [PParabolic.spatialLength, Real.sqrt_sq_eq_abs]
  apply PiLp.ext
  intro i
  fin_cases i
  simp only [PParabolic.Equation.pFlux, PiLp.smul_apply, smul_eq_mul]
  rw [hnorm]
  exact signedPowerRoot_flux_inverse p s

private theorem pFlux_neg_smul_nonneg {n : ℕ} (p : PParabolic.Exponent) {A : ℝ}
    (hA : 0 ≤ A) (v : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux p (-(A • v)) = -(A^(p.val-1) • PParabolic.Equation.pFlux p v) := by
  by_cases hA0 : A = 0
  · subst A
    simp [PParabolic.Equation.Internal.pFlux_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    rw [show -(A • v) = A • (-v) by simp only [smul_neg]]
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hApos]
    have hneg : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by simp [PParabolic.Equation.pFlux]
    rw [hneg]
    simp only [smul_neg]
/-- The source's integral formula solves the boundary values and the pointwise flux equation. -/
private theorem interval_poisson_cap_formula (p : PParabolic.Exponent) {l r : ℝ} (hlr : l < r)
    (gl gr : ℝ) :
    let q := 1/(p.val-1)
    ∃ c : ℝ,
      (∫ x in l..r, signedPowerRoot q (c-x)) = gr-gl ∧
      (∀ d : ℝ, (∫ x in l..r, signedPowerRoot q (d-x)) = gr-gl → d = c) ∧
      let b := fun x => gl + ∫ t in l..x, signedPowerRoot q (c-t)
      b l = gl ∧ b r = gr ∧
      (∀ x, HasDerivAt b (signedPowerRoot q (c-x)) x) ∧
      (∀ x, |signedPowerRoot q (c-x)| ^ (p.val-2) * signedPowerRoot q (c-x) = c-x) := by
  dsimp only
  let q : ℝ := 1/(p.val-1)
  have hq : 0 < q := div_pos zero_lt_one (sub_pos.mpr p.one_lt)
  obtain ⟨c, hc, huniq⟩ := signedPowerRoot_interval_integral_exists_unique hq hlr (gr-gl)
  refine ⟨c, hc, huniq, ?_, ?_, ?_, ?_⟩
  · simp only [intervalIntegral.integral_same, add_zero]
  · rw [hc]
    ring
  · intro x
    have hf : Continuous (fun t => signedPowerRoot q (c-t)) :=
      (signedPowerRoot_continuous_strictMono hq).1.comp (continuous_const.sub continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable l x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add gl
  · intro x
    exact signedPowerRoot_flux_inverse p (c-x)
/-- A differentiable function with strictly decreasing derivative lies strictly above
nonnegative endpoint values in the interior. -/
private theorem strict_chord_of_strictAnti_derivative {l r : ℝ}
    (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hanti : StrictAnti f') :
    ∀ x ∈ Ioo l r,
      (r-l)*f x > (r-x)*f l + (x-l)*f r := by
  intro x hx
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope f f' hx.1 hcont.continuousOn
    (fun z _ => hd z)
  obtain ⟨t, ht, hsr⟩ := exists_hasDerivAt_eq_slope f f' hx.2 hcont.continuousOn
    (fun z _ => hd z)
  have hstrict : (f r-f x)/(r-x) < (f x-f l)/(x-l) := by
    rw [← hsr, ← hsl]
    exact hanti (hs.2.trans ht.1)
  have hcross := (div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)).mp hstrict
  nlinarith [hcross]

private theorem positive_of_strictAnti_derivative {l r : ℝ}
    (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hanti : StrictAnti f') (hleft : 0 ≤ f l) (hright : 0 ≤ f r) :
    ∀ x ∈ Ioo l r, 0 < f x := by
  intro x hx
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope f f' hx.1 hcont.continuousOn
    (fun z _ => hd z)
  obtain ⟨t, ht, hsr⟩ := exists_hasDerivAt_eq_slope f f' hx.2 hcont.continuousOn
    (fun z _ => hd z)
  have hstrict : (f r-f x)/(r-x) < (f x-f l)/(x-l) := by
    rw [← hsr, ← hsl]
    exact hanti (hs.2.trans ht.1)
  by_contra hn
  have hxnonpos : f x ≤ 0 := le_of_not_gt hn
  have ha : (f x-f l)/(x-l) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hxnonpos.trans hleft)) (sub_nonneg.mpr hx.1.le)
  have hb : 0 ≤ (f r-f x)/(r-x) :=
    div_nonneg (sub_nonneg.mpr (hxnonpos.trans hright)) (sub_nonneg.mpr hx.2.le)
  linarith
/-- A component cap has the chosen endpoint values and is strictly positive inside. -/
private theorem interval_poisson_cap_positive (p : PParabolic.Exponent) {l r : ℝ} (hlr : l < r)
    (gl gr : ℝ) (hgl : 0 ≤ gl) (hgr : 0 ≤ gr) :
    let q := 1/(p.val-1)
    ∃ c : ℝ,
      (∫ x in l..r, signedPowerRoot q (c-x)) = gr-gl ∧
      let b := fun x => gl + ∫ t in l..x, signedPowerRoot q (c-t)
      b l = gl ∧ b r = gr ∧
      (∀ x, HasDerivAt b (signedPowerRoot q (c-x)) x) ∧
      (∀ x ∈ Ioo l r, 0 < b x) ∧
      (∀ x, |signedPowerRoot q (c-x)| ^ (p.val-2) * signedPowerRoot q (c-x) = c-x) := by
  dsimp only
  obtain ⟨c, hc, _, hleft, hright, hd, hflux⟩ := interval_poisson_cap_formula p hlr gl gr
  refine ⟨c, hc, hleft, hright, hd, ?_, hflux⟩
  apply positive_of_strictAnti_derivative _ _ hd
  · intro x y hxy
    apply (signedPowerRoot_continuous_strictMono
      (div_pos zero_lt_one (sub_pos.mpr p.one_lt))).2
    linarith
  · simpa only [hleft] using hgl
  · simpa only [hright] using hgr
/-- The affine flux in the interval construction has distributional derivative -1. -/
private theorem interval_affine_flux_distribution (c : ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, (c-x)*deriv φ x) = ∫ x, φ x := by
  let u : ℝ → ℝ := fun x => c-x
  let u' : ℝ → ℝ := fun _ => -1
  have hu : Continuous u := continuous_const.sub continuous_id
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have h1 : Integrable (u * deriv φ) :=
    (hu.mul hφd).integrable_of_hasCompactSupport hc.deriv.mul_left
  have h2 : Integrable (u' * φ) :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h3 : Integrable (u * φ) :=
    (hu.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := φ) (v' := deriv φ)
    (fun x _ => by simpa only [u, u', id_eq] using! (hasDerivAt_id x).const_sub c)
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt) h1 h2 h3
  simpa only [u, u', neg_one_mul, integral_neg, neg_neg] using h
/-- The constructed component flux satisfies the Poisson distribution identity. -/
private theorem interval_poisson_cap_distribution (p : PParabolic.Exponent) (c : ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, (|signedPowerRoot (1/(p.val-1)) (c-x)| ^ (p.val-2) *
      signedPowerRoot (1/(p.val-1)) (c-x)) * deriv φ x) = ∫ x, φ x := by
  simp_rw [signedPowerRoot_flux_inverse p]
  exact interval_affine_flux_distribution c φ hφ hc
/-- The explicit source construction on a single component, with its flux identity. -/
private theorem interval_poisson_component (p : PParabolic.Exponent) {l r : ℝ} (hlr : l < r)
    (gl gr : ℝ) (hgl : 0 ≤ gl) (hgr : 0 ≤ gr) :
    let q := 1/(p.val-1)
    ∃ c : ℝ,
      (∫ x in l..r, signedPowerRoot q (c-x)) = gr-gl ∧
      (∀ d : ℝ, (∫ x in l..r, signedPowerRoot q (d-x)) = gr-gl → d = c) ∧
      let b := fun x => gl + ∫ t in l..x, signedPowerRoot q (c-t)
      b l = gl ∧ b r = gr ∧
      (∀ x, HasDerivAt b (signedPowerRoot q (c-x)) x) ∧
      (∀ x ∈ Ioo l r, 0 < b x) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, (|signedPowerRoot q (c-x)| ^ (p.val-2) *
          signedPowerRoot q (c-x)) * deriv φ x) = ∫ x, φ x) := by
  dsimp only
  obtain ⟨c, hc, hu, hl, hr, hd, _hf⟩ := interval_poisson_cap_formula p hlr gl gr
  refine ⟨c, hc, hu, hl, hr, hd, ?_, ?_⟩
  · apply positive_of_strictAnti_derivative _ _ hd
    · intro x y hxy
      apply (signedPowerRoot_continuous_strictMono
        (div_pos zero_lt_one (sub_pos.mpr p.one_lt))).2
      linarith
    · simpa only [hl] using hgl
    · simpa only [hr] using hgr
  · intro φ hφ hφc
    exact interval_poisson_cap_distribution p c φ hφ hφc
/-- The component construction with the source boundary data selected by x₀. -/
private theorem interval_poisson_component_source (p : PParabolic.Exponent) {l r : ℝ} (hlr : l < r) (x₀ : ℝ) :
    let q := 1/(p.val-1)
    let gl : ℝ := if l = x₀ then 0 else 1
    let gr : ℝ := if r = x₀ then 0 else 1
    ∃ c : ℝ,
      (∫ x in l..r, signedPowerRoot q (c-x)) = gr-gl ∧
      (∀ d : ℝ, (∫ x in l..r, signedPowerRoot q (d-x)) = gr-gl → d = c) ∧
      let b := fun x => gl + ∫ t in l..x, signedPowerRoot q (c-t)
      b l = gl ∧ b r = gr ∧ Continuous b ∧
      (∀ x, HasDerivAt b (signedPowerRoot q (c-x)) x) ∧
      (∀ x ∈ Ioo l r, 0 < b x) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, (|signedPowerRoot q (c-x)| ^ (p.val-2) *
          signedPowerRoot q (c-x)) * deriv φ x) = ∫ x, φ x) := by
  dsimp only
  have hl : 0 ≤ (if l = x₀ then (0 : ℝ) else 1) := by split_ifs <;> norm_num
  have hr : 0 ≤ (if r = x₀ then (0 : ℝ) else 1) := by split_ifs <;> norm_num
  obtain ⟨c, hc, hu, hleft, hright, hd, hpositive, hdist⟩ :=
    interval_poisson_component p hlr _ _ hl hr
  refine ⟨c, hc, hu, hleft, hright, ?_, hd, hpositive, hdist⟩
  exact continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)

/-- The interval integral map is strictly increasing and has limits of both signs at infinity.
Its selected component cap has the specified boundary values, strict chord inequality, and
distributional Poisson identity. -/
private theorem interval_poisson_component_source_complete (p : PParabolic.Exponent) {l r : ℝ}
    (hlr : l < r) (x₀ : ℝ) :
    let q := 1/(p.val-1)
    let gl : ℝ := if l = x₀ then 0 else 1
    let gr : ℝ := if r = x₀ then 0 else 1
    ∃ c : ℝ,
      (∫ x in l..r, signedPowerRoot q (c-x)) = gr-gl ∧
      (∀ d : ℝ, (∫ x in l..r, signedPowerRoot q (d-x)) = gr-gl → d = c) ∧
      Continuous (fun d => ∫ x in l..r, signedPowerRoot q (d-x)) ∧
      StrictMono (fun d => ∫ x in l..r, signedPowerRoot q (d-x)) ∧
      (∀ d, r < d → (r-l)*signedPowerRoot q (d-r) ≤
        ∫ x in l..r, signedPowerRoot q (d-x)) ∧
      (∀ d, d < l → (∫ x in l..r, signedPowerRoot q (d-x)) ≤
        (r-l)*signedPowerRoot q (d-l)) ∧
      Tendsto (fun d => ∫ x in l..r, signedPowerRoot q (d-x)) atTop atTop ∧
      Tendsto (fun d => ∫ x in l..r, signedPowerRoot q (d-x)) atBot atBot ∧
      let b := fun x => gl + ∫ t in l..x, signedPowerRoot q (c-t)
      b l = gl ∧ b r = gr ∧ Continuous b ∧
      (∀ x, HasDerivAt b (signedPowerRoot q (c-x)) x) ∧
      (∀ x, |signedPowerRoot q (c-x)|^(p.val-2) * signedPowerRoot q (c-x) = c-x) ∧
      StrictAnti (fun x => signedPowerRoot q (c-x)) ∧
      (∀ x ∈ Ioo l r, (r-l)*b x > (r-x)*b l + (x-l)*b r) ∧
      (∀ x ∈ Ioo l r, 0 < b x) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, (|signedPowerRoot q (c-x)| ^ (p.val-2) *
          signedPowerRoot q (c-x)) * deriv φ x) = ∫ x, φ x) := by
  dsimp only
  let q : ℝ := 1/(p.val-1)
  let gl : ℝ := if l = x₀ then 0 else 1
  let gr : ℝ := if r = x₀ then 0 else 1
  have hq : 0 < q := div_pos zero_lt_one (sub_pos.mpr p.one_lt)
  obtain ⟨hJcont, hJmono⟩ := signedPowerRoot_interval_integral_continuous_strictMono hq hlr
  obtain ⟨htop, hbot⟩ := signedPowerRoot_interval_integral_tendsto hq hlr
  have hleftTail (d : ℝ) (hd : r < d) :=
    signedPowerRoot_interval_integral_lower_tail hq hlr (c := d)
  have hrightTail (d : ℝ) (hd : d < l) :=
    signedPowerRoot_interval_integral_upper_tail hq hlr (c := d)
  obtain ⟨c, hJ, huniq, hbleft, hbright, hbd, hpositive, hdist⟩ :=
    interval_poisson_component p hlr gl gr
      (by dsimp [gl]; split_ifs <;> norm_num)
      (by dsimp [gr]; split_ifs <;> norm_num)
  have hanti : StrictAnti (fun x => signedPowerRoot q (c-x)) := by
    intro x y hxy
    apply (signedPowerRoot_continuous_strictMono hq).2
    linarith
  have hchord := strict_chord_of_strictAnti_derivative
    (l := l) (r := r)
    (fun x => gl + ∫ t in l..x, signedPowerRoot q (c-t))
    (fun x => signedPowerRoot q (c-x)) hbd hanti
  refine ⟨c, hJ, huniq, hJcont, hJmono, ?_, ?_, htop, hbot,
    hbleft, hbright, ?_, hbd, ?_, hanti, ?_, hpositive, hdist⟩
  · intro d hd
    exact hleftTail d hd
  · intro d hd
    exact hrightTail d hd
  · exact continuous_iff_continuousAt.mpr (fun x => (hbd x).continuousAt)
  · intro x
    exact signedPowerRoot_flux_inverse p (c-x)
  · intro x hx
    exact hchord x hx

/-- A finite union of separated intervals has one-dimensional Lipschitz boundary charts. -/
private theorem distinct_interval_union_lipschitz_boundary {N : ℕ}
    (a b : Fin N → PParabolic.Space 1) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i)) :
    PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
  classical
  let D : Set (PParabolic.Space 1) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
  obtain ⟨M,C,hD,hinterval,_hcomponent,hsep,_hgeometry⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_interval_union_components a b hab hfaces
  let left : Fin M → ℝ := fun k => Classical.choose (hinterval k)
  have hleft (k : Fin M) : ∃ r : ℝ, left k < r ∧
      C k = {x | x 0 ∈ Ioo (left k) r} := Classical.choose_spec (hinterval k)
  let right : Fin M → ℝ := fun k => Classical.choose (hleft k)
  have hrange (k : Fin M) : left k < right k ∧
      C k = {x | x 0 ∈ Ioo (left k) (right k)} := Classical.choose_spec (hleft k)
  have hCopen (k : Fin M) : IsOpen (C k) := by
    rw [(hrange k).2]
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
    rw [hD]
    exact isOpen_iUnion hCopen
  let K : Fin M → Set (PParabolic.Space 1) := fun k => closure (C k)
  let V : Fin M → Set (PParabolic.Space 1) := fun k => (⋃ j ∈ Finset.univ.erase k, K j)ᶜ
  have hVopen (k : Fin M) : IsOpen (V k) :=
    (isClosed_biUnion_finset (fun _ _ => isClosed_closure)).isOpen_compl
  have hclosure : closure D = ⋃ k, K k := by
    change closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) = ⋃ k, closure (C k)
    rw [hD, closure_iUnion_of_finite]
  have hKcoord (k : Fin M) (x : PParabolic.Space 1) :
      x ∈ K k ↔ x 0 ∈ Icc (left k) (right k) := by
    let e : PParabolic.Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
    have he (y : PParabolic.Space 1) : e y = y 0 := by simp [e]
    have hpre : C k = e ⁻¹' Ioo (left k) (right k) := by
      ext y
      rw [(hrange k).2]
      simp [he]
    have hcl : closure (e ⁻¹' Ioo (left k) (right k)) = e ⁻¹' Icc (left k) (right k) := by
      calc
        _ = e ⁻¹' closure (Ioo (left k) (right k)) :=
          (e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous
            (Ioo (left k) (right k))).symm
        _ = _ := congrArg (fun s : Set ℝ => e ⁻¹' s)
          (closure_Ioo (ne_of_lt (hrange k).1))
    rw [show K k = closure (e ⁻¹' Ioo (left k) (right k)) by rw [← hpre], hcl]
    simp [he]
  intro x hx
  rw [hopen.frontier_eq] at hx
  have hxnotD : x ∉ D := hx.2
  rw [hclosure] at hx
  obtain ⟨k,hxK⟩ := Set.mem_iUnion.mp hx.1
  have hxnotC : x ∉ ⋃ j, C j := by
    intro hxC
    apply hxnotD
    change x ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
    rw [hD]
    exact hxC
  have hxI := (hKcoord k x).mp hxK
  have hxnotI : x 0 ∉ Ioo (left k) (right k) := by
    intro hI
    apply hxnotC
    exact Set.mem_iUnion.mpr ⟨k, (hrange k).2 ▸ hI⟩
  have hend : x 0 = left k ∨ x 0 = right k := by
    rcases hxI with ⟨hl,hr⟩
    by_cases hxl : x 0 = left k
    · exact Or.inl hxl
    · right
      have hlt : left k < x 0 := lt_of_le_of_ne hl (Ne.symm hxl)
      have hrle : right k ≤ x 0 := le_of_not_gt (fun h => hxnotI ⟨hlt,h⟩)
      exact le_antisymm hr hrle
  have hxV : x ∈ V k := by
    intro hbad
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hbad
    obtain ⟨hje,hxj⟩ := Set.mem_iUnion.mp hj
    exact Set.disjoint_left.mp (hsep ((Finset.mem_erase.mp hje).1).symm) hxK hxj
  obtain ⟨rV,hrV,hrVsub⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_euclidean_radius_subset (hVopen k) hxV
  obtain hxl | hxr := hend
  · let ρ : ℝ := min rV ((right k-left k)/2)
    let e : PParabolic.HilbertVec 1 := PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec 0)
    have hρ : 0 < ρ := lt_min hrV (by linarith only [(hrange k).1])
    have hnormcoord (y : PParabolic.Space 1) : ‖PParabolic.HilbertVec.ofVec (y-x)‖ = |y 0-x 0| := by
      rw [← PParabolic.Analysis.spatialLength_eq_norm]
      simp [PParabolic.spatialLength]
      rw [Real.sqrt_sq_eq_abs]
    have hchart (y : PParabolic.Space 1) (hy : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ) :
        (y ∈ D ↔ x 0 < y 0) := by
      have hyV : y ∈ V k := hrVsub y (lt_of_lt_of_le hy (min_le_left _ _))
      have habs : |y 0-x 0| < (right k-left k)/2 :=
        hnormcoord y ▸ lt_of_lt_of_le hy (min_le_right _ _)
      constructor
      · intro hyD
        change y ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) at hyD
        rw [hD] at hyD
        obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp hyD
        have hj : j = k := by
          by_contra hj
          have hyK : y ∈ K j := subset_closure hyj
          have hyNotV : y ∉ V k := by
            intro hv
            exact hv (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨
              Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hyK⟩⟩)
          exact hyNotV hyV
        subst j
        have hyI : y 0 ∈ Ioo (left k) (right k) := by
          rw [(hrange k).2] at hyj
          exact hyj
        simpa [hxl] using hyI.1
      · intro hyx
        have habs' := (abs_lt.mp habs).2
        rw [hxl] at habs'
        have hyr : y 0 < right k := by
          linarith only [hyx,habs',(hrange k).1]
        have hylo : left k < y 0 := by simpa [hxl] using hyx
        have hyC : y ∈ C k := by rw [(hrange k).2]; exact ⟨hylo,hyr⟩
        change y ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
        rw [hD]
        exact Set.mem_iUnion.mpr ⟨k,hyC⟩
    refine ⟨ρ,hρ,e,?_,0,(fun _ => 0),?_,rfl,?_⟩
    · simp [e, PParabolic.HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec]
    · intro u v
      simp
    · intro y hy
      have hinner : inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) = y 0-x 0 := by
        rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
        simp [PParabolic.Analysis.Internal.spatialPairing,PParabolic.FunctionSpaces.Internal.basisVec]
      have htang : PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x)) = 0 := by
        rw [PParabolic.Analysis.Internal.tangentialPart, hinner]
        apply PiLp.ext
        intro i
        fin_cases i
        simp [e,PParabolic.FunctionSpaces.Internal.basisVec,PParabolic.HilbertVec.ofVec]
      rw [hchart y hy, htang, hinner]
      simp
  · let ρ : ℝ := min rV ((right k-left k)/2)
    let e : PParabolic.HilbertVec 1 := -PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec 0)
    have hρ : 0 < ρ := lt_min hrV (by linarith only [(hrange k).1])
    have hnormcoord (y : PParabolic.Space 1) : ‖PParabolic.HilbertVec.ofVec (y-x)‖ = |y 0-x 0| := by
      rw [← PParabolic.Analysis.spatialLength_eq_norm]
      simp [PParabolic.spatialLength]
      rw [Real.sqrt_sq_eq_abs]
    have hchart (y : PParabolic.Space 1) (hy : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ) :
        (y ∈ D ↔ y 0 < x 0) := by
      have hyV : y ∈ V k := hrVsub y (lt_of_lt_of_le hy (min_le_left _ _))
      have habs : |y 0-x 0| < (right k-left k)/2 :=
        hnormcoord y ▸ lt_of_lt_of_le hy (min_le_right _ _)
      constructor
      · intro hyD
        change y ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) at hyD
        rw [hD] at hyD
        obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp hyD
        have hj : j = k := by
          by_contra hj
          have hyK : y ∈ K j := subset_closure hyj
          have hyNotV : y ∉ V k := by
            intro hv
            exact hv (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨
              Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hyK⟩⟩)
          exact hyNotV hyV
        subst j
        have hyI : y 0 ∈ Ioo (left k) (right k) := by
          rw [(hrange k).2] at hyj
          exact hyj
        simpa [hxr] using hyI.2
      · intro hyx
        have habs' := (abs_lt.mp habs).1
        rw [hxr] at habs'
        have hyl : left k < y 0 := by
          linarith only [hyx,habs',(hrange k).1]
        have hyro : y 0 < right k := by simpa [hxr] using hyx
        have hyC : y ∈ C k := by rw [(hrange k).2]; exact ⟨hyl,hyro⟩
        change y ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
        rw [hD]
        exact Set.mem_iUnion.mpr ⟨k,hyC⟩
    refine ⟨ρ,hρ,e,?_,0,(fun _ => 0),?_,rfl,?_⟩
    · simp [e, PParabolic.HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec]
    · intro u v
      simp
    · intro y hy
      have hinner : inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) = x 0-y 0 := by
        rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
        simp [PParabolic.Analysis.Internal.spatialPairing,PParabolic.FunctionSpaces.Internal.basisVec]
      have htang : PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x)) = 0 := by
        rw [PParabolic.Analysis.Internal.tangentialPart, hinner]
        apply PiLp.ext
        intro i
        fin_cases i
        simp [e,PParabolic.FunctionSpaces.Internal.basisVec,PParabolic.HilbertVec.ofVec]
      rw [hchart y hy, htang, hinner]
      simp

/-- Glue the component formulae on the original closed interval union.  The
endpoint singled out by `x₀` is the unique zero, and compact sets away from it
have a positive lower bound. -/
private theorem distinct_interval_union_cap_pointwise {N : ℕ} (p : PParabolic.Exponent)
    (a b : Fin N → PParabolic.Space 1) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x₀ : PParabolic.Space 1) (hx₀ : x₀ ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    ∃ M : ℕ, ∃ C : Fin M → Set (PParabolic.Space 1),
    ∃ l r c : Fin M → ℝ,
      (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) = ⋃ k, C k ∧
      (∀ k, IsCompact (closure (C k)) ∧ IsOpen (C k) ∧
        Bornology.IsBounded (C k)) ∧
      Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))) ∧
      (∀ k, l k < r k ∧ C k = {x | x 0 ∈ Ioo (l k) (r k)}) ∧
      (∀ k, (∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (c k-x)) =
          (if r k = x₀ 0 then 0 else 1) - (if l k = x₀ 0 then 0 else 1) ∧
        (∀ d : ℝ, (∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (d-x)) =
          (if r k = x₀ 0 then 0 else 1) - (if l k = x₀ 0 then 0 else 1) → d = c k)) ∧
      (∀ k, StrictAnti (fun x => signedPowerRoot (1/(p.val-1)) (c k-x))) ∧
      (∀ k x, x ∈ Ioo (l k) (r k) →
        (r k-l k)*((if l k = x₀ 0 then 0 else 1) +
          ∫ t in l k..x, signedPowerRoot (1/(p.val-1)) (c k-t)) >
        (r k-x)*(if l k = x₀ 0 then 0 else 1) +
          (x-l k)*(if r k = x₀ 0 then 0 else 1)) ∧
      (Continuous (fun s : ℝ => signedPowerRoot (1/(p.val-1)) s) ∧
        StrictMono (fun s : ℝ => signedPowerRoot (1/(p.val-1)) s)) ∧
      (∀ k,
        Continuous (fun d => ∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (d-x)) ∧
        StrictMono (fun d => ∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (d-x)) ∧
        (∀ d, r k < d → (r k-l k)*signedPowerRoot (1/(p.val-1)) (d-r k) ≤
          ∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (d-x)) ∧
        (∀ d, d < l k → (∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (d-x)) ≤
          (r k-l k)*signedPowerRoot (1/(p.val-1)) (d-l k)) ∧
        Tendsto (fun d => ∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (d-x)) atTop atTop ∧
        Tendsto (fun d => ∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (d-x)) atBot atBot ∧
        ((if l k = x₀ 0 then 0 else 1) +
          ∫ t in l k..l k, signedPowerRoot (1/(p.val-1)) (c k-t) =
            (if l k = x₀ 0 then 0 else 1) ∧
          (if l k = x₀ 0 then 0 else 1) +
            ∫ t in l k..r k, signedPowerRoot (1/(p.val-1)) (c k-t) =
              (if r k = x₀ 0 then 0 else 1) ∧
          Continuous (fun x => (if l k = x₀ 0 then 0 else 1) +
            ∫ t in l k..x, signedPowerRoot (1/(p.val-1)) (c k-t))) ∧
        (∀ x, HasDerivAt (fun y => (if l k = x₀ 0 then 0 else 1) +
          ∫ t in l k..y, signedPowerRoot (1/(p.val-1)) (c k-t))
          (signedPowerRoot (1/(p.val-1)) (c k-x)) x) ∧
        (∀ x, |signedPowerRoot (1/(p.val-1)) (c k-x)|^(p.val-2) *
          signedPowerRoot (1/(p.val-1)) (c k-x) = c k-x) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          (∫ x, (|signedPowerRoot (1/(p.val-1)) (c k-x)|^(p.val-2) *
            signedPowerRoot (1/(p.val-1)) (c k-x))*deriv φ x) = ∫ x, φ x)) ∧
      ∃ f : PParabolic.Space 1 → ℝ,
        ContinuousOn f (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
        f x₀ = 0 ∧
        (∀ x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)), x ≠ x₀ → 0 < f x) ∧
        (∀ k x, x ∈ closure (C k) → f x =
          (if l k = x₀ 0 then 0 else 1) +
            ∫ t in l k..x 0, signedPowerRoot (1/(p.val-1)) (c k-t)) ∧
        (∀ R : ℝ, 0 < R →
          (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)}).Nonempty →
          (∃ xₘ, xₘ ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
              {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)} ∧
            (∀ y, y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
                {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)} → f xₘ ≤ f y) ∧
            0 < f xₘ) ∧
          ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
            {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)}, m ≤ f x) := by
  classical
  let D : Set (PParabolic.Space 1) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
  obtain ⟨M, C, hD, hprop, _hcomponent, hsep⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_component_geometry (n := 1) a b hab hfaces
  have hDopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
    rw [hD]
    exact isOpen_iUnion (fun k => (hprop k).2.1)
  have hinterval : ∀ k, ∃ l r : ℝ, l < r ∧ C k = {x | x 0 ∈ Ioo l r} := by
    intro k
    let ek : PParabolic.Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
    have hKcompact : IsCompact (closure (C k)) :=
      (hprop k).2.2.1.isCompact_closure
    have hbdd : Bornology.IsBounded (ek '' C k) :=
      (hKcompact.image ek.continuous).isBounded.subset (image_mono subset_closure)
    have hconn : IsConnected (ek '' C k) :=
      (hprop k).2.2.2.image ek ek.continuous.continuousOn
    obtain ⟨l,r,hlr,heq⟩ := bounded_open_connected_real_is_interval (ek '' C k)
      ((hprop k).1.image ek) (ek.isOpenMap _ (hprop k).2.1) hbdd hconn
    refine ⟨l,r,hlr,?_⟩
    ext x
    have hx : x ∈ C k ↔ ek x ∈ ek '' C k := by
      constructor
      · exact fun h => ⟨x,h,rfl⟩
      · rintro ⟨y,hy,hxy⟩
        exact ek.injective hxy ▸ hy
    rw [hx,heq]
    simp [ek]
  let e : PParabolic.Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
  have he (x : PParabolic.Space 1) : e x = x 0 := by simp [e]
  let left : Fin M → ℝ := fun k => Classical.choose (hinterval k)
  have hleft (k : Fin M) : ∃ r : ℝ, left k < r ∧ C k = {x | x 0 ∈ Ioo (left k) r} :=
    Classical.choose_spec (hinterval k)
  let right : Fin M → ℝ := fun k => Classical.choose (hleft k)
  have hright (k : Fin M) : left k < right k ∧ C k = {x | x 0 ∈ Ioo (left k) (right k)} :=
    Classical.choose_spec (hleft k)
  let source (k : Fin M) := interval_poisson_component_source_complete p (hright k).1 (x₀ 0)
  let c (k : Fin M) : ℝ := Classical.choose (source k)
  let q : ℝ := 1/(p.val-1)
  let gl (k : Fin M) : ℝ := if left k = x₀ 0 then 0 else 1
  let gr (k : Fin M) : ℝ := if right k = x₀ 0 then 0 else 1
  let piece (k : Fin M) (x : PParabolic.Space 1) : ℝ :=
    gl k + ∫ t in left k..x 0, signedPowerRoot q (c k-t)
  have hsource (k : Fin M) :
      (∫ x in left k..right k, signedPowerRoot q (c k-x)) = gr k-gl k ∧
      (∀ d : ℝ, (∫ x in left k..right k, signedPowerRoot q (d-x)) = gr k-gl k → d = c k) ∧
      Continuous (fun d => ∫ x in left k..right k, signedPowerRoot q (d-x)) ∧
      StrictMono (fun d => ∫ x in left k..right k, signedPowerRoot q (d-x)) ∧
      (∀ d, right k < d → (right k-left k)*signedPowerRoot q (d-right k) ≤
        ∫ x in left k..right k, signedPowerRoot q (d-x)) ∧
      (∀ d, d < left k → (∫ x in left k..right k, signedPowerRoot q (d-x)) ≤
        (right k-left k)*signedPowerRoot q (d-left k)) ∧
      Tendsto (fun d => ∫ x in left k..right k, signedPowerRoot q (d-x)) atTop atTop ∧
      Tendsto (fun d => ∫ x in left k..right k, signedPowerRoot q (d-x)) atBot atBot ∧
      piece k (Pi.single 0 (left k)) = gl k ∧
      piece k (Pi.single 0 (right k)) = gr k ∧
      Continuous (fun x : ℝ => gl k + ∫ t in left k..x, signedPowerRoot q (c k-t)) ∧
      (∀ x, HasDerivAt (fun y => gl k +
        ∫ t in left k..y, signedPowerRoot q (c k-t))
        (signedPowerRoot q (c k-x)) x) ∧
      (∀ x, |signedPowerRoot q (c k-x)|^(p.val-2) * signedPowerRoot q (c k-x) = c k-x) ∧
      StrictAnti (fun x : ℝ => signedPowerRoot q (c k-x)) ∧
      (∀ x ∈ Ioo (left k) (right k),
        (right k-left k)*(gl k + ∫ t in left k..x, signedPowerRoot q (c k-t)) >
          (right k-x)*gl k + (x-left k)*gr k) ∧
      (∀ x, left k < x → x < right k → 0 < gl k +
        ∫ t in left k..x, signedPowerRoot q (c k-t)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, (|signedPowerRoot q (c k-x)|^(p.val-2) *
          signedPowerRoot q (c k-x))*deriv φ x) = ∫ x, φ x) := by
    have hc := Classical.choose_spec (source k)
    dsimp [source, interval_poisson_component_source_complete, piece, gl, gr, q] at hc ⊢
    rcases hc with ⟨hJ, huniq, hJcont, hJmono, hlower, hupper, htop, hbot,
      hL, hR, hcont, hderiv, hflux, hanti, hchord, hpos, hdist⟩
    refine ⟨hJ, huniq, hJcont, hJmono, hlower, hupper, htop, hbot,
      ?_, ?_, hcont, hderiv, hflux, hanti, ?_, ?_, hdist⟩
    · simp [c, Pi.single] at hL ⊢
    · simp [c, Pi.single] at hR ⊢
      exact hR
    · intro x hx
      have hx' : x ∈ Ioo (left k) (right k) := hx
      have hh := hchord x hx'
      rw [hL, hR] at hh
      exact hh
    · intro x hxl hxr
      exact hpos x ⟨hxl, hxr⟩
  have hsourceLeft (k : Fin M) : piece k (Pi.single 0 (left k)) = gl k := by
    rcases hsource k with ⟨_,_,_,_,_,_,_,_,hL,_,_,_,_,_,_,_,_⟩
    exact hL
  have hsourceRight (k : Fin M) : piece k (Pi.single 0 (right k)) = gr k := by
    rcases hsource k with ⟨_,_,_,_,_,_,_,_,_,hR,_,_,_,_,_,_,_⟩
    exact hR
  have hsourcePositive (k : Fin M) :
      ∀ x, left k < x → x < right k →
        0 < gl k + ∫ t in left k..x, signedPowerRoot q (c k-t) := by
    rcases hsource k with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hpos,_⟩
    intro x hxl hxr
    exact hpos x hxl hxr
  have hsourceContinuous (k : Fin M) :
      Continuous (fun x : ℝ => gl k +
        ∫ t in left k..x, signedPowerRoot q (c k-t)) := by
    rcases hsource k with ⟨_,_,_,_,_,_,_,_,_,_,hcont,_,_,_,_,_,_⟩
    exact hcont
  let K : Fin M → Set (PParabolic.Space 1) := fun k => closure (C k)
  have hclosed : ∀ k, IsClosed (K k) := fun k => isClosed_closure
  have hcont : ∀ k, Continuous (piece k) := by
    intro k
    have hcoord : Continuous (fun x : PParabolic.Space 1 => x 0) := continuous_apply 0
    change Continuous (fun x : PParabolic.Space 1 => gl k +
      ∫ t in left k..x 0, signedPowerRoot q (c k-t))
    exact (hsourceContinuous k).comp hcoord
  have hglue := finite_separated_closed_gluing K piece hclosed hsep hcont
  let f : PParabolic.Space 1 → ℝ := fun x => ∑ k, (K k).indicator (piece k) x
  have hclosure : (⋃ k, K k) = closure D := by
    change (⋃ k, closure (C k)) = closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
    rw [hD]
    rw [closure_iUnion_of_finite]
  have hfc : ContinuousOn f (closure D) := by
    rw [← hclosure]
    exact hglue.1
  have hx₀cl : x₀ ∈ closure D := frontier_subset_closure hx₀
  have hnotD : x₀ ∉ D := by
    change x₀ ∈ frontier D at hx₀
    rw [hDopen.frontier_eq] at hx₀
    exact hx₀.2
  have hx₀piece : ∃ k, x₀ ∈ K k := by
    rw [← hclosure] at hx₀cl
    exact mem_iUnion.mp hx₀cl
  have hKcoord (k : Fin M) (x : PParabolic.Space 1) :
      x ∈ K k ↔ x 0 ∈ Icc (left k) (right k) := by
    have hpre : C k = e ⁻¹' Ioo (left k) (right k) := by
      ext x
      rw [(hright k).2]
      simp [he]
    have hcl : closure (e ⁻¹' Ioo (left k) (right k)) =
        e ⁻¹' Icc (left k) (right k) := by
      have hIoo : closure (Ioo (left k) (right k)) = Icc (left k) (right k) :=
        closure_Ioo (a := left k) (b := right k) (ne_of_lt (hright k).1)
      calc
        _ = e ⁻¹' closure (Ioo (left k) (right k)) :=
          (e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous
            (Ioo (left k) (right k))).symm
        _ = _ := congrArg (fun s : Set ℝ => e ⁻¹' s) hIoo
    rw [show K k = closure (e ⁻¹' Ioo (left k) (right k)) by rw [← hpre], hcl]
    simp [he]
  have hendpoint (k : Fin M) (hx : x₀ ∈ K k) :
      x₀ 0 = left k ∨ x₀ 0 = right k := by
    have hI := (hKcoord k x₀).mp hx
    have hnI : x₀ 0 ∉ Ioo (left k) (right k) := by
      intro hi
      have : x₀ ∈ C k := by rw [(hright k).2]; exact hi
      apply hnotD
      change x₀ ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
      rw [hD]
      exact mem_iUnion.mpr ⟨k,this⟩
    rcases hI with ⟨hl, hr⟩
    by_cases heq : x₀ 0 = left k
    · exact Or.inl heq
    · right
      have hlt : left k < x₀ 0 := lt_of_le_of_ne hl (Ne.symm heq)
      have hrle : right k ≤ x₀ 0 := le_of_not_gt (fun h => hnI ⟨hlt,h⟩)
      exact le_antisymm hr hrle
  have hzero : f x₀ = 0 := by
    obtain ⟨k,hxk⟩ := hx₀piece
    obtain hxl | hxr := hendpoint k hxk
    · change (∑ j, (K j).indicator (piece j) x₀) = 0
      rw [hglue.2 k x₀ hxk]
      have hxcoord : x₀ = Pi.single 0 (left k) := by
        ext i
        fin_cases i
        exact hxl
      have hpiece := hsourceLeft k
      rw [hxcoord, hpiece]
      simp [gl, hxl]
    · change (∑ j, (K j).indicator (piece j) x₀) = 0
      rw [hglue.2 k x₀ hxk]
      have hxcoord : x₀ = Pi.single 0 (right k) := by
        ext i
        fin_cases i
        exact hxr
      have hpiece := hsourceRight k
      rw [hxcoord, hpiece]
      simp [gr, hxr]
  have hpositive : ∀ x ∈ closure D, x ≠ x₀ → 0 < f x := by
    intro x hx hxne
    rw [← hclosure] at hx
    obtain ⟨k,hxk⟩ := mem_iUnion.mp hx
    change 0 < (∑ j, (K j).indicator (piece j) x)
    rw [hglue.2 k x hxk]
    have hI := (hKcoord k x).mp hxk
    rcases hI with ⟨hl,hr⟩
    by_cases hxl : x 0 = left k
    · have hsourceL := hsourceLeft k
      have hnotzero : left k ≠ x₀ 0 := by
        intro heq
        have hcoord : x 0 = x₀ 0 := hxl.trans heq
        exact hxne (by
          ext i
          fin_cases i
          exact hcoord)
      have hv : piece k x = 1 := by
        have hxcoord : x = Pi.single 0 (left k) := by
          ext i
          fin_cases i
          exact hxl
        rw [hxcoord, hsourceL]
        simp [gl, hnotzero]
      rw [hv]
      norm_num
    · by_cases hxr : x 0 = right k
      · have hsourceR := hsourceRight k
        have hnotzero : right k ≠ x₀ 0 := by
          intro heq
          have hcoord : x 0 = x₀ 0 := hxr.trans heq
          exact hxne (by
            ext i
            fin_cases i
            exact hcoord)
        have hv : piece k x = 1 := by
          have hxcoord : x = Pi.single 0 (right k) := by
            ext i
            fin_cases i
            simpa [Pi.single] using hxr
          rw [hxcoord, hsourceR]
          simp [gr, hnotzero]
        rw [hv]
        norm_num
      · have hxl' : left k < x 0 := lt_of_le_of_ne hl (Ne.symm hxl)
        have hxr' : x 0 < right k := lt_of_le_of_ne hr hxr
        exact hsourcePositive k (x 0) hxl' hxr'
  have hDbdd : Bornology.IsBounded D := by
    change Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
    rw [hD]
    rw [Bornology.isBounded_iUnion]
    exact fun k => (hprop k).2.2.1
  have hformula : ∀ k x, x ∈ K k → f x =
      (if left k = x₀ 0 then 0 else 1) +
        ∫ t in left k..x 0, signedPowerRoot q (c k-t) := by
    intro k x hx
    change x ∈ closure (C k) at hx
    simpa [f, piece, gl, q] using hglue.2 k x hx
  have hrootProps := signedPowerRoot_continuous_strictMono
    (div_pos zero_lt_one (sub_pos.mpr p.one_lt))
  refine ⟨M,C,left,right,c,hD,?_,hsep,hright,?_,?_,?_,?_,?_,f,
    hfc,hzero,hpositive,?_,?_⟩
  · intro k
    exact ⟨(hprop k).2.2.1.isCompact_closure, (hprop k).2.1,
      (hprop k).2.2.1⟩
  · intro k
    exact ⟨(hsource k).1,(hsource k).2.1⟩
  · intro k
    rcases hsource k with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hanti,_,_,_⟩
    exact hanti
  · intro k x hx
    rcases hsource k with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hchord,_,_⟩
    simpa [left, right, gl, gr, q] using hchord x hx
  · exact hrootProps
  · intro k
    rcases hsource k with ⟨_,_,hJcont,hJmono,hlower,hupper,htop,hbot,
      hL,hR,hcont,hderiv,hflux,_,_,_,hdist⟩
    have hL' : (if left k = x₀ 0 then 0 else 1) +
        ∫ t in left k..left k, signedPowerRoot (1/(p.val-1)) (c k-t) =
          (if left k = x₀ 0 then 0 else 1) := by
      simp [piece, gl, q] at hL ⊢
    have hR' : (if left k = x₀ 0 then 0 else 1) +
        ∫ t in left k..right k, signedPowerRoot (1/(p.val-1)) (c k-t) =
          (if right k = x₀ 0 then 0 else 1) := by
      simp [piece, gr, gl, q] at hR ⊢
      exact hR
    refine ⟨hJcont,hJmono,hlower,hupper,htop,hbot,?_,hderiv,hflux,hdist⟩
    exact ⟨hL', hR', hcont⟩
  · intro k x hx
    exact hformula k x hx
  · intro R hR hne
    let H : Set (PParabolic.Space 1) := closure D \ {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)}
    have hHcompact : IsCompact H := by
      have hcD : IsCompact (closure D) := hDbdd.isCompact_closure
      exact hcD.diff (isOpen_Ioo.preimage (continuous_apply 0))
    have hFcont : ContinuousOn f H := hfc.mono sdiff_subset
    obtain ⟨x,hx,hmin⟩ := hHcompact.exists_isMinOn hne hFcont
    have hxpos : 0 < f x := by
      apply hpositive x hx.1
      intro hxx
      have hcenter : x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R) := by
        rw [← hxx]
        constructor <;> linarith
      exact hx.2 hcenter
    refine ⟨⟨x, hx, hmin, hxpos⟩, f x, hxpos, ?_⟩
    intro y hy
    exact hmin hy

/-- The component formula belongs to `W^{1,p}` on the interval union and solves the Poisson
equation. A global `C^1` extension is built from disjointly supported cutoffs; on the open union
it agrees with the component formula and has the displayed signed-power gradient. -/
private theorem distinct_interval_union_cap_w1p {N : ℕ} (p : PParabolic.Exponent)
    (a b : Fin N → PParabolic.Space 1) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x₀ : PParabolic.Space 1) (hx₀ : x₀ ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    ∃ M : ℕ, ∃ C : Fin M → Set (PParabolic.Space 1), ∃ l r c : Fin M → ℝ,
      ∃ f : PParabolic.Space 1 → ℝ,
        D = ⋃ k, C k ∧
        (∀ k, IsCompact (closure (C k)) ∧ IsOpen (C k) ∧ Bornology.IsBounded (C k)) ∧
        Pairwise (fun k l => Disjoint (closure (C k)) (closure (C l))) ∧
        (∀ k, l k < r k ∧ C k = {x | x 0 ∈ Ioo (l k) (r k)}) ∧
        (∀ k, (∫ x in l k..r k, signedPowerRoot (1/(p.val-1)) (c k-x)) =
            (if r k = x₀ 0 then 0 else 1) - (if l k = x₀ 0 then 0 else 1)) ∧
        ContinuousOn f (closure D) ∧ f x₀ = 0 ∧
        (∀ x ∈ closure D, x ≠ x₀ → 0 < f x) ∧
        (∀ k x, x ∈ closure (C k) → f x =
          (if l k = x₀ 0 then 0 else 1) +
            ∫ t in l k..x 0, signedPowerRoot (1/(p.val-1)) (c k-t)) ∧
        (∀ R : ℝ, 0 < R →
          (closure D \ {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)}).Nonempty →
          (∃ xₘ, xₘ ∈ closure D \ {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)} ∧
            (∀ y, y ∈ closure D \ {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)} →
              f xₘ ≤ f y) ∧ 0 < f xₘ) ∧
          ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closure D \ 
            {x | x 0 ∈ Ioo (x₀ 0-R) (x₀ 0+R)}, m ≤ f x) ∧
        ∃ (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (hl : PParabolic.Analysis.HasLipschitzBoundary D) (B : PParabolic.FunctionSpaces.W1pFunction D p.q),
          PParabolic.Analysis.HasLipschitzBoundary D ∧
          (∀ x ∈ D, B.toFun x = f x) ∧
          (∀ k x, x ∈ C k → B.grad x 0 = signedPowerRoot (1/(p.val-1)) (c k-x 0)) ∧
          (∀ x ∈ closure D, B.toFun x = f x) ∧
          PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl B := by
  classical
  dsimp only
  let D : Set (PParabolic.Space 1) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
  obtain ⟨M,C,l,r,c,hD,hgeo,hsep,hrange,hJ,_hanti,_hchord,_hrootProps,_hode,
      f,hcont,hzero,hpos,hformula,hmin⟩ :=
    distinct_interval_union_cap_pointwise p a b hab hfaces x₀ hx₀
  let K : Fin M → Set (PParabolic.Space 1) := fun k => closure (C k)
  let V : Fin M → Set (PParabolic.Space 1) := fun k =>
    (⋃ j ∈ Finset.univ.erase k, K j)ᶜ
  have hVopen (k : Fin M) : IsOpen (V k) := by
    exact (isClosed_biUnion_finset (fun _ _ => isClosed_closure)).isOpen_compl
  have hKV (k : Fin M) : K k ⊆ V k := by
    intro x hxK hxV
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hxV
    obtain ⟨hje,hxj⟩ := Set.mem_iUnion.mp hj
    have hjne : j ≠ k := (Finset.mem_erase.mp hje).1
    exact Set.disjoint_left.mp (hsep hjne.symm) hxK hxj
  choose χ hχsmooth hχcompact hχsupport hχbound hχone using
    fun k : Fin M => PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hgeo k).1 (hVopen k) (hKV k)
  have hχoneOn (k : Fin M) {x : PParabolic.Space 1} (hx : x ∈ K k) : χ k x = 1 :=
    subset_of_mem_nhdsSet (hχone k) hx
  have hχzeroOn (j k : Fin M) (hjk : j ≠ k) {x : PParabolic.Space 1}
      (hx : x ∈ K k) : χ j x = 0 := by
    have hxnotV : x ∉ V j := by
      intro hxV
      apply hxV
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩, hx⟩⟩
    have hxnotSupp : x ∉ tsupport (χ j) := fun hs => hxnotV (hχsupport j hs)
    exact image_eq_zero_of_notMem_tsupport hxnotSupp
  let q : ℝ := 1/(p.val-1)
  have hq : 0 < q := div_pos zero_lt_one (sub_pos.mpr p.one_lt)
  have hroot : Continuous (fun s : ℝ => signedPowerRoot q s) :=
    (signedPowerRoot_continuous_strictMono hq).1
  let g : Fin M → ℝ → ℝ := fun k y =>
    (if l k = x₀ 0 then 0 else 1) +
      ∫ t in l k..y, signedPowerRoot q (c k-t)
  have hgd (k : Fin M) (y : ℝ) :
      HasDerivAt (g k) (signedPowerRoot q (c k-y)) y := by
    have hf : Continuous (fun t : ℝ => signedPowerRoot q (c k-t)) :=
      hroot.comp (continuous_const.sub continuous_id)
    have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (l k) y)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
    simpa [g] using hd.const_add (if l k = x₀ 0 then 0 else 1)
  have hgsmooth (k : Fin M) : ContDiff ℝ 1 (g k) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hgd k y).differentiableAt, ?_⟩
    have hderiv : deriv (g k) = fun y => signedPowerRoot q (c k-y) :=
      funext fun y => (hgd k y).deriv
    rw [hderiv]
    exact hroot.comp (continuous_const.sub continuous_id)
  let e : PParabolic.Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
  have he (x : PParabolic.Space 1) : e x = x 0 := by simp [e]
  let F : PParabolic.Space 1 → ℝ := fun x => ∑ k, χ k x * g k (x 0)
  have hterm (k : Fin M) : ContDiff ℝ 1 (fun x : PParabolic.Space 1 => χ k x * g k (x 0)) :=
    (hχsmooth k).of_le (by norm_num) |>.mul
      ((hgsmooth k).comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)))
  have hF : ContDiff ℝ 1 F := by
    simpa [F] using ContDiff.sum (s := (Finset.univ : Finset (Fin M)))
      (fun k _ => hterm k)
  have hDopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
    rw [hD]
    exact isOpen_iUnion (fun k => (hgeo k).2.1)
  have hDbdd : Bornology.IsBounded D := by
    change Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
    rw [hD, Bornology.isBounded_iUnion]
    exact fun k => (hgeo k).2.2
  have hLip : PParabolic.Analysis.HasLipschitzBoundary D :=
    distinct_interval_union_lipschitz_boundary a b hab hfaces
  have hF_eq (x : PParabolic.Space 1) (hx : x ∈ D) : F x = f x := by
    change x ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) at hx
    rw [hD] at hx
    obtain ⟨k,hxk⟩ := Set.mem_iUnion.mp hx
    have hxK : x ∈ K k := subset_closure hxk
    have hformula' := hformula k x hxK
    change (∑ j, χ j x * g j (x 0)) = f x
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_]
    · rw [hχoneOn k hxK, hformula']
      simp [g, q]
    · intro j _ hjk
      rw [hχzeroOn j k hjk hxK]
      simp
  have hF_eqK (k : Fin M) (x : PParabolic.Space 1) (hx : x ∈ K k) : F x = f x := by
    have hformula' := hformula k x hx
    change (∑ j, χ j x * g j (x 0)) = f x
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_]
    · rw [hχoneOn k hx, hformula']
      simp [g, q]
    · intro j _ hjk
      rw [hχzeroOn j k hjk hx]
      simp
  have hDclosure : closure D = ⋃ k, K k := by
    change closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) = ⋃ k, K k
    rw [hD, closure_iUnion_of_finite]
  have hF_eq_closure (x : PParabolic.Space 1) (hx : x ∈ closure D) : F x = f x := by
    rw [hDclosure] at hx
    obtain ⟨k,hxk⟩ := Set.mem_iUnion.mp hx
    exact hF_eqK k x hxk
  have hFcoord (k : Fin M) (x : PParabolic.Space 1) (hx : x ∈ C k) :
      fderiv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec 0) = signedPowerRoot q (c k-x 0) := by
    let π : PParabolic.Space 1 →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
    have hxK : x ∈ K k := subset_closure hx
    have honeLocal : ∀ᶠ y in 𝓝 x, χ k y = 1 :=
      (eventually_nhdsSet_iff_forall.mp (hχone k) x hxK)
    have hzeroLocal (j : Fin M) (hjk : j ≠ k) :
        ∀ᶠ y in 𝓝 x, χ j y = 0 := by
      have hxnotV : x ∉ V j := by
        intro hxV
        apply hxV
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨
          Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩, hxK⟩⟩
      have hxnotSupp : x ∉ tsupport (χ j) := fun hs => hxnotV (hχsupport j hs)
      have hnhds := (isClosed_tsupport (χ j)).isOpen_compl.mem_nhds hxnotSupp
      filter_upwards [hnhds] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hchiLocal : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.univ : Finset (Fin M)),
        χ j y = if j = k then 1 else 0 := by
      rw [Filter.eventually_all_finset]
      intro j hj
      by_cases hjk : j = k
      · subst j
        simpa using honeLocal
      · simpa [hjk] using hzeroLocal j hjk
    have hlocal : F =ᶠ[𝓝 x] (g k ∘ π) := by
      filter_upwards [hchiLocal] with y hy
      change F y = g k (y 0)
      dsimp [F]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_]
      · simp [hy k (Finset.mem_univ k)]
      · intro j _ hjk
        simp [hy j (Finset.mem_univ j), hjk]
    rw [hlocal.fderiv_eq]
    have hcomp := (hgd k (x 0)).hasFDerivAt.comp x
      (ContinuousLinearMap.hasFDerivAt π)
    have hcompf := congrArg (fun L : PParabolic.Space 1 →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec 0)) hcomp.fderiv
    have hπ : π (PParabolic.FunctionSpaces.Internal.basisVec 0) = 1 := by simp [π, PParabolic.FunctionSpaces.Internal.basisVec]
    simpa [hπ, ContinuousLinearMap.comp_apply] using hcompf
  let B : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := F
    grad := fun x i => (fderiv ℝ F x) (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p hDopen hDbdd F hF.continuous
    gradMemLp := fun i => PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p hDopen hDbdd _
      ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hF) }
  refine ⟨M,C,l,r,c,f,hD,hgeo,hsep,hrange,(fun k => (hJ k).1),hcont,hzero,hpos,hformula,hmin,
    hDopen,hDbdd,hLip,B,hLip,?_,?_,?_,?_⟩
  · intro x hxD
    exact hF_eq x hxD
  · intro k x hx
    exact hFcoord k x hx
  · intro x hx
    exact hF_eq_closure x hx
  · intro T
    let ψ : PParabolic.Space 1 → ℝ := fun x => ∑ k, χ k x * (c k-x 0)
    have hψsmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
      dsimp [ψ]
      apply ContDiff.sum
      intro k _
      exact (hχsmooth k).mul
        (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)))
    have hψcompact : HasCompactSupport ψ := by
      have hsum : (∑ k : Fin M, χ k * (fun x : PParabolic.Space 1 => c k-x 0)) = ψ := by
        funext x
        rw [Finset.sum_apply]
        rfl
      rw [← hsum]
      exact HasCompactSupport.finset_sum (s := Finset.univ)
        (fun k _ => (hχcompact k).mul_right)
    have hψvalue (k : Fin M) (x : PParabolic.Space 1) (hx : x ∈ C k) :
        ψ x = c k-x 0 := by
      dsimp [ψ]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_]
      · rw [hχoneOn k (subset_closure hx)]
        ring
      · intro j _ hjk
        rw [hχzeroOn j k hjk (subset_closure hx)]
        simp
    have hψderivative (k : Fin M) (x : PParabolic.Space 1) (hx : x ∈ C k) :
        fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec 0) = -1 := by
      let π : PParabolic.Space 1 →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
      have hxK : x ∈ K k := subset_closure hx
      have honeLocal : ∀ᶠ y in 𝓝 x, χ k y = 1 :=
        (eventually_nhdsSet_iff_forall.mp (hχone k) x hxK)
      have hzeroLocal (j : Fin M) (hjk : j ≠ k) :
          ∀ᶠ y in 𝓝 x, χ j y = 0 := by
        have hxnotV : x ∉ V j := by
          intro hxV
          apply hxV
          exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨
            Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩, hxK⟩⟩
        have hxnotSupp : x ∉ tsupport (χ j) := fun hs => hxnotV (hχsupport j hs)
        have hnhds := (isClosed_tsupport (χ j)).isOpen_compl.mem_nhds hxnotSupp
        filter_upwards [hnhds] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hchiLocal : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.univ : Finset (Fin M)),
          χ j y = if j = k then 1 else 0 := by
        rw [Filter.eventually_all_finset]
        intro j hj
        by_cases hjk : j = k
        · subst j
          simpa using honeLocal
        · simpa [hjk] using hzeroLocal j hjk
      have hlocal : ψ =ᶠ[𝓝 x] (fun y => c k-y 0) := by
        filter_upwards [hchiLocal] with y hy
        dsimp [ψ]
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_]
        · simp [hy k (Finset.mem_univ k)]
        · intro j _ hjk
          simp [hy j (Finset.mem_univ j), hjk]
      rw [hlocal.fderiv_eq]
      have hlin : HasFDerivAt (fun y : PParabolic.Space 1 => c k-y 0) (-π) x := by
        simpa [π, sub_eq_add_neg] using
          (ContinuousLinearMap.hasFDerivAt (-π)).const_add (c k)
      have hπ : π (PParabolic.FunctionSpaces.Internal.basisVec 0) = 1 := by simp [π, PParabolic.FunctionSpaces.Internal.basisVec]
      have hder := congrArg (fun L : PParabolic.Space 1 →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec 0)) hlin.fderiv
      simpa [hπ] using hder
    have hxcomponent (x : PParabolic.Space 1) (hx : x ∈ D) : ∃ k, x ∈ C k := by
      change x ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) at hx
      rw [hD] at hx
      exact Set.mem_iUnion.mp hx
    have hψderivativeD (x : PParabolic.Space 1) (hx : x ∈ D) :
        fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec 0) = -1 := by
      obtain ⟨k,hxk⟩ := hxcomponent x hx
      exact hψderivative k x hxk
    have hweak := PParabolic.Elliptic.Internal.Comparison.w10p_zero_extension_weakGradient p hDopen T
    have hpart := hweak 0 ψ hψsmooth hψcompact (subset_univ _)
    simp only [Measure.restrict_univ] at hpart
    have hleft : (fun x => D.indicator T.toFun x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec 0)) =
        D.indicator (fun x => T.toFun x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec 0)) := by
      funext x
      by_cases hx : x ∈ D <;> simp [hx]
    have hright : (fun x => D.indicator (fun y => T.grad y 0) x * ψ x) =
        D.indicator (fun x => T.grad x 0 * ψ x) := by
      funext x
      by_cases hx : x ∈ D <;> simp [hx]
    rw [hleft, hright, integral_indicator hDopen.measurableSet,
      integral_indicator hDopen.measurableSet] at hpart
    have htest : (∫ x in D, T.toFun x) =
        ∫ x in D, T.grad x 0 * ψ x := by
      calc
        (∫ x in D, T.toFun x) =
            -(∫ x in D, T.toFun x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec 0)) := by
              have hneg : (∫ x in D, -(T.toFun x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec 0))) =
                  ∫ x in D, T.toFun x := by
                apply setIntegral_congr_ae hDopen.measurableSet
                filter_upwards [] with x hx
                rw [hψderivativeD x hx]
                ring
              rw [← integral_neg]
              exact hneg.symm
        _ = ∫ x in D, T.grad x 0 * ψ x := by
              rw [hpart]
              ring
    change (∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) = ∫ x in D, T.toFun x
    calc
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) =
          ∫ x in D, T.grad x 0 * ψ x := by
            apply setIntegral_congr_ae
            · exact hDopen.measurableSet
            · filter_upwards [] with x hx
              obtain ⟨k,hxk⟩ := hxcomponent x hx
              have hflux : PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x)) =
                  PParabolic.HilbertVec.ofVec (fun _ : Fin 1 => c k-x 0) := by
                have hgrad : B.grad x = fun _ : Fin 1 =>
                    signedPowerRoot (1/(p.val-1)) (c k-x 0) := by
                  funext i
                  fin_cases i
                  exact hFcoord k x hxk
                rw [hgrad]
                exact one_dimensional_root_flux p (c k-x 0)
              rw [hflux, ← PParabolic.Analysis.Internal.spatialPairing_eq_inner, hψvalue k x hxk]
              simp [PParabolic.Analysis.Internal.spatialPairing]
              ring
      _ = ∫ x in D, T.toFun x := htest.symm

private theorem lateral_time_pairing_for_cap {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (M A L t0 a d : ℝ)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a d))
    (hφpos : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    (∫ z, -(M + A*b.toFun z.1 + L*abs (z.2-t0)) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
      ∂(volume.restrict D).prod volume) =
      L * ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) * (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂(volume.restrict D).prod volume ∧
    -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) ≤
      ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) * (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂(volume.restrict D).prod volume := by
  let w : PParabolic.Space n → ℝ := fun x => -A*b.toFun x
  let Gw : PParabolic.Space n → PParabolic.Space n := fun x i => -A*b.grad x i
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (Gw x)
  have hw : MemLp w p.q (volume.restrict D) := by
    simpa [w, mul_comm] using (b.memLp.neg).const_mul A
  have hG : MemLp G p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [G, Gw, mul_comm] using (b.gradMemLp i).neg.const_mul A
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w Gw := by
    simpa only [w, Gw, Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, neg_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-A) b.hasWeakGradient
  have hbaseEnergy := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w G hw hG hgradw 0 0 a d
  have hbaseTime := PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing p D ho hb w G hw hG hgradw 0 0 a d
    (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 φ.property.2.2
  have hbaseTime' :
      (∫ z, -(A*b.toFun z.1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) = 0 := by
    simpa [w] using hbaseTime
  have hconstTime :
      (∫ z, (-M) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) = 0 := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
      (φ.property.1.of_le (by simp)) φ.property.2.1 D (-M)
  have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ D ×ˢ Ioo a d := φ.property.2.2
  have htimeDerivativeInt : Integrable
      (fun z => -(A*b.toFun z.1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) := by
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
      (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
    let : IsFiniteMeasure (volume.restrict (Ioo a d)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a d))))
    have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
      (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
    have hprod := hbaseEnergy.value_memLp.neg.integrable_mul htd
    have hprod' : Integrable (fun z => -(A*b.toFun z.1) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
      apply hprod.congr
      filter_upwards [] with z
      simp [w]
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) a d _ hprod'
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (hs hm).2)
    change -(A*b.toFun z.1) * fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ) z (0,1) = 0
    rw [hd, zero_apply, mul_zero]
  have hconstDerivativeInt : Integrable
      (fun z => (-M) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
      (φ.property.1.of_le (by simp)) φ.property.2.1 D).const_mul (-M)
  have htdContinuous : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative
      (φ.property.1.of_le (by simp))
  have htdSupport : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasCompactSupport_timeDerivative φ.property.2.1
  have habsTimeInt : Integrable
      (fun z => abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) := by
    have hcont : Continuous (fun z : PParabolic.Space n × ℝ => abs (z.2-t0) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z) :=
      (continuous_abs.comp (continuous_snd.sub continuous_const)).mul htdContinuous
    exact hcont.integrable_of_hasCompactSupport (htdSupport.mul_left)
  have hkinkTimeInt : Integrable
      (fun z => (-L) * (abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z)) ((volume.restrict D).prod volume) :=
    habsTimeInt.const_mul (-L)
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  have hphiInt : Integrable (φ : PParabolic.Space n × ℝ → ℝ) (μD.prod volume) := by
    have hwhole : Integrable (φ : PParabolic.Space n × ℝ → ℝ) (volume.prod volume) :=
      φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
    exact hwhole.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  let step : ℝ → ℝ := fun t => if t < t0 then -1 else 1
  have hstep : Measurable step := by
    exact measurable_const.ite measurableSet_Iio measurable_const
  have hstepPhi : Integrable (fun z : PParabolic.Space n × ℝ => step z.2 *
      (φ : PParabolic.Space n × ℝ → ℝ) z) (μD.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z) (μD.prod volume) :=
      ((hstep.comp measurable_snd).mul φ.property.1.continuous.measurable).aestronglyMeasurable
    have hdom : ∀ᵐ z ∂(μD.prod volume), ‖step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z‖ ≤ ‖(φ : PParabolic.Space n × ℝ → ℝ) z‖ := by
      filter_upwards [] with z
      by_cases ht : z.2 < t0 <;> simp [step, ht]
    exact hphiInt.norm.mono' hmeas hdom
  have hsignLower :
      -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) ≤
        ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
    have hpoint : ∀ z, -(φ : PParabolic.Space n × ℝ → ℝ) z ≤ step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      by_cases ht : z.2 < t0
      · simp [step, ht]
      · simp only [step, if_neg ht, one_mul]
        linarith [hφpos z]
    have hi := integral_mono_ae hphiInt.neg hstepPhi (Eventually.of_forall hpoint)
    calc
      -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) =
          ∫ z, -(φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by rw [integral_neg]
      _ ≤ ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := hi
  have htimeKink (x : PParabolic.Space n) := PParabolic.Equation.Internal.Comparison.absolute_time_kink_integration_by_parts t0
    (fun t => (φ : PParabolic.Space n × ℝ → ℝ) (x,t))
    (φ.property.1.comp (contDiff_const.prodMk contDiff_id))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section φ.property.2.1 x)
  have habsPair :
      (∫ z, abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) =
      -(∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) := by
    rw [integral_prod _ habsTimeInt, integral_prod _ hstepPhi]
    calc
      (∫ x, ∫ t, abs (t-t0) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume ∂μD) =
        ∫ x, -(∫ t, step t * (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume) ∂μD := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro x
          have hsec := htimeKink x
          have hder (t : ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (φ : PParabolic.Space n × ℝ → ℝ) (x,t) = deriv (fun r => (φ : PParabolic.Space n × ℝ → ℝ) (x,r)) t :=
            PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section φ.property.1 x t
          simpa [step, hder] using hsec.2.2
      _ = -(∫ x, ∫ t, step t * (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume ∂μD) := by
          rw [integral_neg]
  have hkinkTime :
      (∫ z, (-L) * (abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ∂(μD.prod volume)) =
        L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
    rw [integral_const_mul, habsPair]
    ring
  let base := fun z : PParabolic.Space n × ℝ => -(A*b.toFun z.1) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
  let constant := fun z : PParabolic.Space n × ℝ => (-M) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
  let kink := fun z : PParabolic.Space n × ℝ => (-L) * (abs (z.2-t0) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z)
  have hdecomp : (fun z : PParabolic.Space n × ℝ => -(M + A*b.toFun z.1 +
      L*abs (z.2-t0)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) = fun z => base z + constant z + kink z := by
    funext z
    dsimp [base, constant, kink]
    ring
  constructor
  · calc
      _ = ∫ z, (base z + constant z) + kink z ∂(volume.restrict D).prod volume := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => congrFun hdecomp z)
      _ = (∫ z, base z + constant z ∂(volume.restrict D).prod volume) +
          ∫ z, kink z ∂(volume.restrict D).prod volume :=
            integral_add (htimeDerivativeInt.add hconstDerivativeInt) hkinkTimeInt
      _ = (∫ z, base z ∂(volume.restrict D).prod volume) +
          ∫ z, constant z ∂(volume.restrict D).prod volume +
          ∫ z, kink z ∂(volume.restrict D).prod volume := by rw [integral_add htimeDerivativeInt hconstDerivativeInt]
      _ = L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume := by
        have hb0 : (∫ z, base z ∂(volume.restrict D).prod volume) = 0 := by
          simpa [base] using hbaseTime'
        have hc0 : (∫ z, constant z ∂(volume.restrict D).prod volume) = 0 := by
          simpa [constant] using hconstTime
        rw [hb0, hc0, hkinkTime]
        simp [μD]
  · exact hsignLower


private theorem negative_scaled_poisson_smooth_test_identity {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (B : PParabolic.FunctionSpaces.W1pFunction D p.q) (hPoisson : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl B)
    (A : ℝ) (hA : 0 ≤ A) (ψ : PParabolic.Space n → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) :
    -(∫ x in D, inner ℝ
      (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (B.grad x))))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) =
      A^(p.val-1) * ∫ x in D, ψ x := by
  let η : ℝ → ℝ := fun _ => 1
  obtain ⟨T, hTv, hTg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp p ho hb B η
    (by fun_prop) 0 (by intro s; simp [η]) ψ hψ hcψ hsψ
  have hTgrad (x : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (T.grad x) = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x := by
    apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    have hi := congrFun (congrFun hTg x) i
    simpa [η, PParabolic.FunctionSpaces.smoothSpatialGradient] using hi
  have hbase : (∫ x in D, inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = ∫ x in D, ψ x := by
    calc
      _ = ∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x)) := by
            apply setIntegral_congr_ae ho.measurableSet
            filter_upwards [] with x _
            rw [hTgrad]
      _ = ∫ x in D, T.toW1pFunction.toFun x := hPoisson T
      _ = ∫ x in D, ψ x := by
            apply setIntegral_congr_ae ho.measurableSet
            filter_upwards [] with x _
            have hval := congrFun hTv x
            simpa [η] using hval
  have hPFluxNeg (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
    simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
  have hscale (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (B.grad x))) =
        -(A^(p.val-1) • PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x))) := by
    calc
      _ = -PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (B.grad x)) := hPFluxNeg _
      _ = -(A^(p.val-1) • PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x))) := by
        rw [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p hA]
  have hscaled : (∫ x in D, inner ℝ
      (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (B.grad x))))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) =
      -(A^(p.val-1)) * ∫ x in D, ψ x := by
    calc
      _ = ∫ x in D, (-(A^(p.val-1))) * inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
            apply setIntegral_congr_ae ho.measurableSet
            filter_upwards [] with x _
            rw [hscale x]
            simp only [inner_neg_left, real_inner_smul_left]
            ring
      _ = -(A^(p.val-1)) *
          ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (B.grad x)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by rw [integral_const_mul]
      _ = -(A^(p.val-1)) * ∫ x in D, ψ x := by rw [hbase]
  rw [hscaled]
  ring

private theorem negative_lateral_time_kink_residual_bound {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (B : PParabolic.FunctionSpaces.W1pFunction D p.q) (hPoisson : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl B)
    (a d c A L t0 : ℝ) (had : a < d) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hAL : L ≤ A^(p.val-1))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a d))
    (hφpos : ∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) :
    (∫ z in D ×ˢ Ioo a d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun z => c-A*B.toFun z.1-L*|z.2-t0|)
      (fun z => -(A • PParabolic.HilbertVec.ofVec (B.grad z.1))) φ.val z) ≤
        (L-A^(p.val-1)) * (∫ z in D ×ˢ Ioo a d, φ.val z) ∧
    (∫ z in D ×ˢ Ioo a d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun z => c-A*B.toFun z.1-L*|z.2-t0|)
      (fun z => -(A • PParabolic.HilbertVec.ofVec (B.grad z.1))) φ.val z) ≤ 0 := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a d
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  let u : PParabolic.Space n × ℝ → ℝ := fun z => c-A*B.toFun z.1-L*|z.2-t0|
  let Gx : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => -(A • PParabolic.HilbertVec.ofVec (B.grad x))
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Gx z.1
  let step : ℝ → ℝ := fun t => if t < t0 then (-1 : ℝ) else 1
  obtain ⟨_, hEraw, _, _⟩ := PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs
    p D ho hb hl B hPoisson a d (-c) 0 A L t0 had hA hL hAL
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d u G := by
    have hval : (fun z => -PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B.toFun (-c) 0 A L t0 z) = u := by
      funext z
      dsimp [u, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
      ring
    have hgrad : (fun z => -(A • PParabolic.HilbertVec.ofVec (B.grad z.1))) = G := rfl
    simpa only [hval, hgrad] using hEraw
  have htime := lateral_time_pairing_for_cap p D ho hb B (-c) A L t0 a d
    φ hφpos
  have htimeEq :
      (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
        ∂(μD.prod volume)) =
      -(L * ∫ z, step z.2 * φ.val z ∂(μD.prod volume)) := by
    calc
      _ = -(∫ z, -( (-c) + A*B.toFun z.1 + L*|z.2-t0|) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂(μD.prod volume)) := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards [] with z
            dsimp [u]
            ring
      _ = _ := by simpa [step] using congrArg (fun q : ℝ => -q) htime.1
  have htimeBound :
      (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
        ∂(μD.prod volume)) ≤ L * ∫ z, φ.val z ∂(μD.prod volume) := by
    rw [htimeEq]
    have hstep : -(∫ z, step z.2 * φ.val z ∂(μD.prod volume)) ≤
        ∫ z, φ.val z ∂(μD.prod volume) := by
      simpa [μD, step] using neg_le_neg htime.2
    calc
      -(L * ∫ z, step z.2 * φ.val z ∂(μD.prod volume)) =
          L * -(∫ z, step z.2 * φ.val z ∂(μD.prod volume)) := by ring
      _ ≤ L * ∫ z, φ.val z ∂(μD.prod volume) :=
        mul_le_mul_of_nonneg_left hstep hL
  have hGmem : MemLp Gx p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [Gx, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using
      (B.gradMemLp i).const_mul (-A)
  have hfluxTest : ∀ ψ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ D → (∀ x, 0 ≤ ψ x) →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
        (-(A^(p.val-1))) * ∫ x in D, ψ x := by
    intro ψ hψ hcψ hsψ _
    have hscale := negative_scaled_poisson_smooth_test_identity
      p D ho hb hl B hPoisson A hA ψ hψ hcψ hsψ
    have hgrad (x : PParabolic.Space n) :
        PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
          PParabolic.FunctionSpaces.smoothSpatialGradient ψ x := by rfl
    have heq : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
        (-(A^(p.val-1))) * ∫ x in D, ψ x := by
      have h' : -(∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = A^(p.val-1) * ∫ x in D, ψ x := by
        simpa [Gx] using hscale
      calc
        _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
            (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
              apply setIntegral_congr_ae ho.measurableSet
              filter_upwards [] with x _
              rw [hgrad]
        _ = _ := by linarith
    exact le_of_eq heq
  have hflux := PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound p D hb Gx hGmem
    (-(A^(p.val-1))) a d hfluxTest φ.val φ.property.1 φ.property.2.1
    φ.property.2.2 hφpos
  have hFluxInt := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hb Gx hGmem
    a d φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a d)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a d))))
  let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
  have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
    (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
  have hTimeIntSlab : Integrable
      (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
    have hm := hE.value_memLp.integrable_mul htd
    have hneg := hm.neg
    have heq : (fun z => -(u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)) =
        (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by
      funext z
      ring
    exact hneg.congr (Eventually.of_forall (fun z => congrFun heq z))
  have hTimeInt : Integrable
      (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (μD.prod volume) := by
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab μD a d _ hTimeIntSlab
    intro z hz
    have hdφ := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm).2)
    change -u z * fderiv ℝ φ.val z (0,1) = 0
    rw [hdφ, zero_apply, mul_zero]
  have hweakEq : (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
    funext z
    rfl
  have hweakInt :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂(μD.prod volume)) =
        (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
          ∂(μD.prod volume)) +
        (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂(μD.prod volume)) := by
    rw [hweakEq, integral_add hTimeInt hFluxInt]
  have hmeasure : volume.restrict U = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := by
    change volume.restrict (D ×ˢ Ioo a d) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
  have hwhole :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂(volume.prod volume)) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂(μD.prod volume) := by
    have hz : ∀ z, z ∉ D ×ˢ (univ : Set ℝ) →
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 := by
      intro z hz
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      intro hs
      exact hz ⟨(φ.property.2.2 hs).1, mem_univ _⟩
    calc
      _ = ∫ z in D ×ˢ (univ : Set ℝ), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hz
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
          ∂((volume.prod volume).restrict (D ×ˢ (univ : Set ℝ))) := rfl
      _ = _ := by rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hrawToProd :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂(μD.prod volume) := by
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
          ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
            rw [← hmeasure]
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂(volume.prod volume) :=
            PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2
      _ = _ := hwhole
  have hphiWhole :
      (∫ z in U, φ.val z) = ∫ z, φ.val z ∂(μD.prod volume) := by
    have hfull :
        (∫ z in U, φ.val z) = ∫ z, φ.val z ∂(volume.prod volume) := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        image_eq_zero_of_notMem_tsupport (fun hs => hz (φ.property.2.2 hs)))
    have hprod : (∫ z, φ.val z ∂(volume.prod volume)) =
        ∫ z, φ.val z ∂(μD.prod volume) := by
      have hz : ∀ z, z ∉ D ×ˢ (univ : Set ℝ) → φ.val z = 0 := by
        intro z hz
        exact image_eq_zero_of_notMem_tsupport (fun hs =>
          hz ⟨(φ.property.2.2 hs).1, mem_univ _⟩)
      calc
        _ = ∫ z in D ×ˢ (univ : Set ℝ), φ.val z := by
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero hz
        _ = ∫ z, φ.val z ∂((volume.prod volume).restrict (D ×ˢ (univ : Set ℝ))) := rfl
        _ = _ := by rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hfull.trans hprod
  have hres :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) ≤
        (L-A^(p.val-1)) * (∫ z in U, φ.val z) := by
    rw [hrawToProd, hweakInt, hphiWhole]
    calc
      _ ≤ L * ∫ z, φ.val z ∂(μD.prod volume) +
          (-(A^(p.val-1))) * ∫ z, φ.val z ∂(μD.prod volume) :=
            add_le_add htimeBound hflux
      _ = (L-A^(p.val-1)) * ∫ z, φ.val z ∂(μD.prod volume) := by ring
  have htestNonneg : 0 ≤ ∫ z in U, φ.val z :=
    integral_nonneg (fun z => hφpos z)
  refine ⟨hres, ?_⟩
  calc
    _ ≤ (L-A^(p.val-1)) * (∫ z in U, φ.val z) := hres
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hAL) htestNonneg

private theorem negative_abs_derivative_le_ae (a d L t₀ : ℝ) (_had : a < d)
    (hL : 0 ≤ L) :
    ∀ᵐ t ∂(volume.restrict (Ioo a d)),
      deriv (fun s : ℝ => -L * |s-t₀|) t ≤ L := by
  have hzero : (volume : Measure ℝ) ({t₀} : Set ℝ) = 0 :=
    Set.Countable.measure_zero (Set.countable_singleton t₀) volume
  have hglobal : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t₀ := by
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null
    · intro t ht
      change ¬ t ≠ t₀ at ht
      exact Set.mem_singleton_iff.mpr (not_ne_iff.mp ht)
    · exact hzero
  have hderiv (t : ℝ) (ht : t ≠ t₀) :
      deriv (fun s : ℝ => -L * |s-t₀|) t = if t < t₀ then L else -L := by
    by_cases hlt : t < t₀
    · have hloc : (fun s : ℝ => -L * |s-t₀|) =ᶠ[𝓝 t]
          (fun s => L * (s-t₀)) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        have hsneg : s-t₀ < 0 := sub_neg.mpr hs
        simp [abs_of_neg hsneg]
        ring
      have hlin : HasDerivAt (fun s : ℝ => L * (s-t₀)) L t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul L
      simpa [hlt] using (hlin.congr_of_eventuallyEq hloc).deriv
    · have htlt : t₀ < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht)
      have hloc : (fun s : ℝ => -L * |s-t₀|) =ᶠ[𝓝 t]
          (fun s => -L * (s-t₀)) := by
        filter_upwards [isOpen_Ioi.mem_nhds htlt] with s hs
        have hspos : 0 < s-t₀ := sub_pos.mpr hs
        simp [abs_of_pos hspos]
      have hlin : HasDerivAt (fun s : ℝ => -L * (s-t₀)) (-L) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-L)
      simpa [not_lt.mpr (le_of_not_gt hlt)] using (hlin.congr_of_eventuallyEq hloc).deriv
  apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2
  filter_upwards [hglobal] with t ht _htd
  rw [hderiv t ht]
  by_cases hlt : t < t₀
  · simp [hlt]
  · simp [hlt]
    linarith

/-- The complete one-dimensional strict lateral-cap assertion, including the
source cap itself, its zero-trace Poisson equation, and the time-kink test. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_interval_union_cap_source {N : ℕ} (p : PParabolic.Exponent)
    (a b : Fin N → PParabolic.Space 1) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x₀ : PParabolic.Space 1) (hx₀ : x₀ ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)))
    (ρ : ℝ) (hρ : 0 < ρ) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    ∃ bcap : PParabolic.Space 1 → ℝ,
      ContinuousOn bcap (closure D) ∧ bcap x₀ = 0 ∧
      (∀ x ∈ closure D, x ≠ x₀ → 0 < bcap x) ∧
      ((closure D \ {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)}).Nonempty →
        (∃ xₘ, xₘ ∈ closure D \ {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)} ∧
          (∀ y, y ∈ closure D \ {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)} →
            bcap xₘ ≤ bcap y) ∧ 0 < bcap xₘ) ∧
        ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closure D \ 
          {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)}, m ≤ bcap x) ∧
      ∃ (ho : IsOpen D) (hbD : Bornology.IsBounded D)
        (hl : PParabolic.Analysis.HasLipschitzBoundary D) (B : PParabolic.FunctionSpaces.W1pFunction D p.q),
        B.toFun = bcap ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hbD hl B ∧
        (∃ M : ℕ, ∃ C : Fin M → Set (PParabolic.Space 1), ∃ l r cComp : Fin M → ℝ,
          D = ⋃ k, C k ∧
          (∀ k, l k < r k ∧ C k = {x | x 0 ∈ Ioo (l k) (r k)}) ∧
          (∀ k x, x ∈ closure (C k) →
            bcap x = (if l k = x₀ 0 then 0 else 1) +
              ∫ t in l k..x 0, signedPowerRoot (1/(p.val-1)) (cComp k-t)) ∧
          (∀ k x, x ∈ C k →
            B.grad x 0 = signedPowerRoot (1/(p.val-1)) (cComp k-x 0)) ∧
          (∀ k, Bornology.IsBounded (bcap '' closure (C k)) ∧
            Bornology.IsBounded
              ((fun x : PParabolic.Space 1 => signedPowerRoot (1/(p.val-1)) (cComp k-x 0)) ''
                closure (C k))) ∧
          (∀ a₀ d : ℝ, a₀ < d →
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a₀ d
              (fun z => bcap z.1)
              (fun z => PParabolic.HilbertVec.ofVec (B.grad z.1))) ∧
        (∀ (a₀ d : ℝ), a₀ < d → ∀ A L c t₀ : ℝ,
          0 ≤ A → 0 ≤ L → L ≤ A^(p.val-1) →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a₀ d
            (fun z => c-A*bcap z.1-L*|z.2-t₀|)
            (fun z => -(A • PParabolic.HilbertVec.ofVec (B.grad z.1))) ∧
          ContinuousOn (fun z : PParabolic.Space 1 × ℝ => c-A*bcap z.1-L*|z.2-t₀|)
            (D ×ˢ Ioo a₀ d) ∧
          (∀ᵐ t ∂(volume.restrict (Ioo a₀ d)),
            deriv (fun s : ℝ => -L * |s-t₀|) t ≤ L) ∧
          L-A^(p.val-1) ≤ 0 ∧
          (∀ ψ : PParabolic.Space 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
            HasCompactSupport ψ → tsupport ψ ⊆ D →
            -(∫ x in D, inner ℝ
              (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (B.grad x))))
              (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) =
              A^(p.val-1) * ∫ x in D, ψ x) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a₀ d),
            (∀ z, 0 ≤ φ.val z) →
            (∫ z in D ×ˢ Ioo a₀ d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => c-A*bcap z.1-L*|z.2-t₀|)
              (fun z => -(A • PParabolic.HilbertVec.ofVec (B.grad z.1))) φ.val z) ≤
                (L-A^(p.val-1)) * (∫ z in D ×ˢ Ioo a₀ d, φ.val z) ∧
            (∫ z in D ×ˢ Ioo a₀ d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => c-A*bcap z.1-L*|z.2-t₀|)
              (fun z => -(A • PParabolic.HilbertVec.ofVec (B.grad z.1))) φ.val z) ≤ 0) ∧
          (∀ k x, x ∈ C k →
            PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (B.grad x))) =
              PParabolic.HilbertVec.ofVec (fun _ : Fin 1 => A^(p.val-1)*(x 0-cComp k))) ∧
          PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a₀ d)
            (fun z => c-A*bcap z.1-L*|z.2-t₀|))) := by
  dsimp only
  obtain ⟨M,C,l,r,c,f,hD,hgeo,hsep,hrange,hJ,hcont,hzero,hpos,hformula,hmin,
      ho,hbD,hl,B,hhl,hBval,hBgrad,hBclosure,hPoisson⟩ :=
    Wiener.Comparison.distinct_interval_union_cap_w1p p a b hab hfaces x₀ hx₀
  let bcap : PParabolic.Space 1 → ℝ := B.toFun
  have hbcont : ContinuousOn bcap (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) := by
    exact hcont.congr (fun x hx => hBclosure x hx)
  have hx₀cl : x₀ ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) :=
    frontier_subset_closure hx₀
  have hbzero : bcap x₀ = 0 := by
    change B.toFun x₀ = 0
    rw [hBclosure x₀ hx₀cl]
    exact hzero
  have hbpos (x : PParabolic.Space 1) (hx : x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)))
      (hne : x ≠ x₀) : 0 < bcap x := by
    change 0 < B.toFun x
    rw [hBclosure x hx]
    exact hpos x hx hne
  have hbmin : (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
      {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)}).Nonempty →
      (∃ xₘ, xₘ ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
          {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)} ∧
        (∀ y, y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
            {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)} → bcap xₘ ≤ bcap y) ∧
        0 < bcap xₘ) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
        {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)}, m ≤ bcap x := by
    intro hne
    obtain ⟨⟨xₘ,hxₘ,hleast,hxₘpos⟩,m,hm,hbound⟩ := hmin ρ hρ hne
    have hxmin (y : PParabolic.Space 1)
        (hy : y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) \ 
          {x | x 0 ∈ Ioo (x₀ 0-ρ) (x₀ 0+ρ)}) : bcap xₘ ≤ bcap y := by
      change B.toFun xₘ ≤ B.toFun y
      rw [hBclosure xₘ hxₘ.1, hBclosure y hy.1]
      exact hleast y hy
    have hxminpos : 0 < bcap xₘ := by
      change 0 < B.toFun xₘ
      rw [hBclosure xₘ hxₘ.1]
      exact hxₘpos
    refine ⟨⟨xₘ,hxₘ,hxmin,hxminpos⟩,m,hm,?_⟩
    intro x hx
    change m ≤ B.toFun x
    rw [hBclosure x hx.1]
    exact hbound x hx
  refine ⟨bcap, ?_⟩
  refine ⟨hbcont, ?_⟩
  refine ⟨hbzero, ?_⟩
  refine ⟨hbpos, ?_⟩
  refine ⟨hbmin, ?_⟩
  refine ⟨ho, ?_⟩
  refine ⟨hbD, ?_⟩
  refine ⟨hl, ?_⟩
  refine ⟨B, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨hPoisson, ?_⟩
  refine ⟨?_, ?_⟩
  · exact M
  · refine ⟨C, ?_⟩
    refine ⟨l, ?_⟩
    refine ⟨r, ?_⟩
    refine ⟨c, ?_⟩
    refine ⟨hD, hrange, ?_, ?_, ?_, ?_, ?_⟩
    · intro k x hx
      have hCkD : C k ⊆ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
        intro y hy
        rw [hD]
        exact Set.mem_iUnion.mpr ⟨k, hy⟩
      have hxD : x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) :=
        (closure_mono hCkD) hx
      calc
        bcap x = B.toFun x := rfl
        _ = f x := hBclosure x hxD
        _ = (if l k = x₀ 0 then 0 else 1) +
            ∫ t in l k..x 0, signedPowerRoot (1/(p.val-1)) (c k-t) := hformula k x hx
    · exact hBgrad
    · intro k
      refine ⟨?_, ?_⟩
      · have hsubcl : closure (C k) ⊆
            closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
          apply closure_mono
          intro x hx
          rw [hD]
          exact Set.mem_iUnion.mpr ⟨k, hx⟩
        exact ((hgeo k).1.image_of_continuousOn (hbcont.mono hsubcl)).isBounded
      · have hroot : Continuous
            (fun x : PParabolic.Space 1 => signedPowerRoot (1/(p.val-1)) (c k-x 0)) := by
          exact (Wiener.Comparison.signedPowerRoot_continuous_strictMono
            (div_pos zero_lt_one (sub_pos.mpr p.one_lt))).1.comp
            (continuous_const.sub (continuous_apply 0))
        exact ((hgeo k).1.image hroot).isBounded
    · intro a₀ d had
      let g : PParabolic.Space 1 → PParabolic.HilbertVec 1 := fun x => -PParabolic.HilbertVec.ofVec (B.grad x)
      have hgrad : PParabolic.FunctionSpaces.HasWeakGradientOn (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
          (fun x => -B.toFun x) (fun x i => -B.grad x i) := by
        simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using
          PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) B.hasWeakGradient
      have hGmem : MemLp g p.q (volume.restrict (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) := by
        have hGbase : MemLp (fun x => PParabolic.HilbertVec.ofVec (B.grad x)) p.q
            (volume.restrict (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :=
          MemLp.of_eval_piLp B.gradMemLp
        change MemLp (fun x => -(PParabolic.HilbertVec.ofVec (B.grad x))) p.q
          (volume.restrict (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)))
        exact hGbase.neg
      have hE := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
        ho hbD (fun x => -B.toFun x) (fun x => g x)
        B.memLp.neg hGmem hgrad 0 0 a₀ d
      simpa [bcap, g] using hE
    · intro a₀ d had A L c₀ t₀ hA hL hAL
      obtain ⟨_,henergy,_,hsub⟩ :=
        PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs p (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
          ho hbD hl B hPoisson a₀ d (-c₀) 0 A L t₀ had hA hL hAL
      have hfun : (fun z : PParabolic.Space 1 × ℝ => c₀-A*bcap z.1-L*|z.2-t₀|) =
          (fun z => -PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B.toFun (-c₀) 0 A L t₀ z) := by
        funext z
        simp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier, bcap]
        ring
      have hbaseCont : ContinuousOn (fun z : PParabolic.Space 1 × ℝ => bcap z.1)
          ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ Ioo a₀ d) := by
        have hbDcont : ContinuousOn bcap (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) :=
          hbcont.mono subset_closure
        exact hbDcont.comp continuousOn_fst (fun z hz => hz.1)
      have htimeCont : ContinuousOn (fun z : PParabolic.Space 1 × ℝ => |z.2-t₀|)
          ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ Ioo a₀ d) := by fun_prop
      have hACont : ContinuousOn (fun _ : PParabolic.Space 1 × ℝ => A)
          ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ Ioo a₀ d) := continuousOn_const
      have hLCont : ContinuousOn (fun _ : PParabolic.Space 1 × ℝ => L)
          ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ Ioo a₀ d) := continuousOn_const
      have htargetCont : ContinuousOn
          (fun z : PParabolic.Space 1 × ℝ => c₀-A*bcap z.1-L*|z.2-t₀|)
          ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ Ioo a₀ d) := by
        have hcont' : ContinuousOn
            (fun z : PParabolic.Space 1 × ℝ =>
              (fun _ : PParabolic.Space 1 × ℝ => c₀) z -
                (fun _ : PParabolic.Space 1 × ℝ => A) z * bcap z.1 -
                (fun _ : PParabolic.Space 1 × ℝ => L) z * |z.2-t₀|)
            ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ×ˢ Ioo a₀ d) :=
          (continuousOn_const.sub (hACont.mul hbaseCont)).sub (hLCont.mul htimeCont)
        have heq : (fun z : PParabolic.Space 1 × ℝ => c₀-A*bcap z.1-L*|z.2-t₀|) =
            (fun z => (fun _ : PParabolic.Space 1 × ℝ => c₀) z -
              (fun _ : PParabolic.Space 1 × ℝ => A) z * bcap z.1 -
              (fun _ : PParabolic.Space 1 × ℝ => L) z * |z.2-t₀|) := by
          funext z
          ring
        rw [heq]
        exact hcont'
      refine ⟨?_, htargetCont, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfun]
        exact henergy
      · exact Wiener.Comparison.negative_abs_derivative_le_ae a₀ d L t₀ had hL
      · exact sub_nonpos.mpr hAL
      · intro ψ hψ hcψ hsψ
        exact Wiener.Comparison.negative_scaled_poisson_smooth_test_identity p
          (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ho hbD hl B hPoisson A hA
          ψ hψ hcψ hsψ
      · intro φ hφpos
        exact Wiener.Comparison.negative_lateral_time_kink_residual_bound p
          (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ho hbD hl B hPoisson
          a₀ d c₀ A L t₀ had hA hL hAL φ hφpos
      · intro k x hx
        have hgrad := hBgrad k x hx
        have hvec : PParabolic.HilbertVec.ofVec (B.grad x) =
            PParabolic.HilbertVec.ofVec (fun _ : Fin 1 =>
              signedPowerRoot (1/(p.val-1)) (c k-x 0)) := by
          congr 1
          funext i
          fin_cases i
          exact hgrad
        rw [hvec, Wiener.Comparison.pFlux_neg_smul_nonneg p hA]
        rw [Wiener.Comparison.one_dimensional_root_flux p (c k-x 0)]
        apply PiLp.ext
        intro i
        fin_cases i
        simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · rw [hfun]
        exact hsub
end Wiener.Comparison
