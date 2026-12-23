/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Foundations.Geometry
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Comparison.StoppedCylinders
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionLipschitz
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import PParabolic.Supersolutions.BoundarySeparator
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover
import PParabolic.Supersolutions.TimeTopology.EarliestSliceSlab

/-! Compact localization and separation for stopped comparison. -/

public section

open Set Filter
open scoped Topology

namespace PParabolic.Coefficient.Internal

open PParabolic.Coefficient.Internal (stoppedBadSet)
open Analysis.Comparison (spatialBox)
open PParabolic.Equation.Internal.Comparison (spatialBox_isOpen spatialBox_closure_isCompact)
open PParabolic.Supersolutions.Internal.Comparison
  (exists_earliest_compact_slice exists_robust_distinct_spatial_cover
    exists_earliest_slice_slab exists_compact_boundary_separator)

variable {n : ℕ}

private theorem stopped_bad_set_isCompact (U : Set (Space n × ℝ))
    (hU : IsOpen U) (hBU : Bornology.IsBounded U) (T ε : ℝ) (hε : 0 < ε)
    (v w : Space n × ℝ → EReal)
    (hv : LowerSemicontinuousOn v U) (hw : UpperSemicontinuousOn w U)
    (hvbot : ∀ z ∈ U, v z ≠ ⊥) (hwtop : ∀ z ∈ U, w z ≠ ⊤)
    (hb : ∀ ζ ∈ frontier U, ζ.2 < T →
      (⊥ : EReal) < liminf v (𝓝[U] ζ) ∧ limsup w (𝓝[U] ζ) < ⊤ ∧
        limsup w (𝓝[U] ζ) ≤ liminf v (𝓝[U] ζ)) :
    IsCompact (stoppedBadSet U T ε v w) := by
  let F := stoppedBadSet U T ε v w
  have hFU : F ⊆ U := fun _ hz => hz.1
  have hneg : UpperSemicontinuousOn (fun z => -v z) U :=
    continuous_neg.comp_lowerSemicontinuousOn_antitone hv EReal.neg_strictAnti.antitone
  have hdiff : UpperSemicontinuousOn (fun z => w z - v z) U := by
    simpa only [sub_eq_add_neg] using hw.add' hneg (fun z hz =>
      EReal.continuousAt_add (Or.inl (hwtop z hz))
        (Or.inr (by simpa only [ne_eq, EReal.neg_eq_top_iff] using hvbot z hz)))
  have hgap (z) (hz : z ∈ U) :
      (ε : EReal) ≤ w z - v z ↔ v z + (ε : EReal) ≤ w z := by
    rw [add_comm]
    exact EReal.le_sub_iff_add_le (Or.inl (hvbot z hz)) (Or.inr (hwtop z hz))
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset ?_) (hBU.subset hFU)
  intro z hz
  have hzU : z ∈ closure U := closure_mono hFU hz
  have hzt : z.2 ≤ T - ε :=
    closure_minimal (fun y (hy : y ∈ F) => hy.2.1)
      (isClosed_le continuous_snd continuous_const) hz
  have hfreq : ∃ᶠ y in 𝓝[U] z, (ε : EReal) ≤ w y - v y := by
    rw [frequently_nhdsWithin_iff]
    exact (mem_closure_iff_frequently.mp hz).mono fun y hy =>
      ⟨(hgap y hy.1).mpr hy.2.2, hy.1⟩
  have hlim : (ε : EReal) ≤ limsup (fun y => w y - v y) (𝓝[U] z) :=
    le_limsup_of_frequently_le' hfreq
  by_cases hzin : z ∈ U
  · have hle := upperSemicontinuousWithinAt_iff_limsup_le.mp (hdiff z hzin)
    exact ⟨hzin, hzt, (hgap z hzin).mp (hlim.trans hle)⟩
  · have hfront : z ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hzU, hzin⟩
    obtain ⟨hbot, htop, horder⟩ := hb z hfront (by linarith only [hzt, hε])
    have hn : limsup (fun y => -v y) (𝓝[U] z) ≠ ⊤ := by
      rw [show (fun y => -v y) = -v from rfl, EReal.limsup_neg]
      exact fun he => hbot.ne' (EReal.neg_eq_top_iff.mp he)
    have hbound : limsup (fun y => w y - v y) (𝓝[U] z) ≤ 0 := by
      calc
        _ ≤ limsup w (𝓝[U] z) + limsup (fun y => -v y) (𝓝[U] z) :=
          EReal.limsup_add_le (Or.inr hn) (Or.inl htop.ne)
        _ = limsup w (𝓝[U] z) - liminf v (𝓝[U] z) := by
          rw [show (fun y => -v y) = -v from rfl, EReal.limsup_neg]
          rfl
        _ ≤ 0 := EReal.sub_nonpos.mpr horder
    exact ((not_le_of_gt (EReal.coe_lt_coe_iff.mpr hε)) (hlim.trans hbound)).elim

/-- At each boundary point in dimension one, exactly one box closure is incident. -/
private theorem interval_union_has_lipschitz_boundary {m : ℕ}
    (lo hi : Fin m → Space 1) (hbox : ∀ j k, lo j k < hi j k)
    (hfaces : ∀ k, Function.Injective (fun q : Fin m × Bool =>
      if q.2 then hi q.1 k else lo q.1 k)) :
    Analysis.HasLipschitzBoundary (⋃ j, spatialBox (lo j) (hi j)) := by
  classical
  let B (j : Fin m) := spatialBox (lo j) (hi j)
  let D := ⋃ j, B j
  have hD : IsOpen D := isOpen_iUnion fun j => spatialBox_isOpen (lo j) (hi j)
  intro x hx
  change x ∈ frontier D at hx
  rw [hD.frontier_eq] at hx
  have hxcl : x ∈ ⋃ j, closure (B j) := by
    rw [← closure_iUnion_of_finite]
    exact hx.1
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxcl
  have hmemBox (k : Fin m) (y : Space 1) : y ∈ B k ↔ lo k 0 < y 0 ∧ y 0 < hi k 0 :=
    ⟨fun h => h 0, fun h i => Subsingleton.elim 0 i ▸ h⟩
  have hend (k : Fin m) (hk : x ∈ closure (B k)) : x 0 = lo k 0 ∨ x 0 = hi k 0 := by
    have hc := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (lo k) (hi k) hk 0
    by_contra! h
    exact hx.2 (mem_iUnion.mpr ⟨k, (hmemBox k x).mpr
      ⟨lt_of_le_of_ne hc.1 h.1.symm, lt_of_le_of_ne hc.2 h.2⟩⟩)
  have hface (k : Fin m) (hk : x ∈ closure (B k)) :
      ∃ s : Bool, (if s then hi k 0 else lo k 0) = x 0 := by
    rcases hend k hk with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  obtain ⟨s, hs⟩ := hface j hj
  have hunique (k : Fin m) (hk : x ∈ closure (B k)) : k = j := by
    obtain ⟨t, ht⟩ := hface k hk
    exact congrArg Prod.fst (hfaces 0 (show _ = _ from ht.trans hs.symm) :
      (k, t) = (j, s))
  obtain ⟨r, hr, hloc⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_box_active_neighborhood lo hi x
  have hlocal (y : Space 1) (hy : ‖HilbertVec.ofVec (y - x)‖ < r) : y ∈ D ↔ y ∈ B j := by
    constructor
    · intro hyD
      obtain ⟨k, hk⟩ := mem_iUnion.mp hyD
      have hkcl : x ∈ closure (B k) := by
        by_contra h
        exact (hloc y hy).1 k h hk
      rwa [hunique k hkcl] at hk
    · exact fun hyj => mem_iUnion.mpr ⟨j, hyj⟩
  let e : HilbertVec 1 := HilbertVec.ofVec (FunctionSpaces.Internal.basisVec 0)
  have he : ‖e‖ = 1 := by
    simp [e, HilbertVec.ofVec, FunctionSpaces.Internal.basisVec]
  have hinner (y : Space 1) : inner ℝ e (HilbertVec.ofVec (y - x)) = y 0 - x 0 := by
    rw [← Analysis.Internal.spatialPairing_eq_inner]
    simp [Analysis.Internal.spatialPairing, FunctionSpaces.Internal.basisVec]
  rcases hend j hj with hleft | hright
  · refine ⟨r, hr, e, he, 0, fun _ => 0, by intro a b; simp, rfl, ?_⟩
    intro y hy
    have hhi := ((hloc y hy).2 j hj 0).2 (hleft.trans_ne (hbox j 0).ne)
    rw [hlocal y hy, hmemBox, hinner, and_iff_left hhi, sub_pos, hleft]
  · refine ⟨r, hr, -e, by rw [norm_neg, he], 0, fun _ => 0, by intro a b; simp, rfl, ?_⟩
    intro y hy
    have hlo := ((hloc y hy).2 j hj 0).1 (hright.trans_ne (hbox j 0).ne')
    rw [hlocal y hy, hmemBox, inner_neg_left, hinner, and_iff_right hlo, neg_pos, sub_neg, hright]

private theorem distinct_box_union_has_lipschitz_boundary {m : ℕ}
    (lo hi : Fin m → Space n) (hbox : ∀ j k, lo j k < hi j k)
    (hfaces : ∀ k, Function.Injective (fun q : Fin m × Bool =>
      if q.2 then hi q.1 k else lo q.1 k)) :
    Analysis.HasLipschitzBoundary (⋃ j, spatialBox (lo j) (hi j)) := by
  cases n with
  | zero =>
    let D : Set (Space 0) := ⋃ j, spatialBox (lo j) (hi j)
    have hopen : IsOpen D := isOpen_iUnion fun j => spatialBox_isOpen (lo j) (hi j)
    have hclosed : IsClosed D :=
      (show D.Subsingleton from fun _ _ _ _ => funext fun i => Fin.elim0 i).isClosed
    intro x hx
    rw [hopen.frontier_eq, hclosed.closure_eq] at hx
    exact (hx.2 hx.1).elim
  | succ n =>
    cases n with
    | zero => exact interval_union_has_lipschitz_boundary lo hi hbox hfaces
    | succ n =>
      exact PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary (by omega) lo hi hbox hfaces

/-- Fit a common closed slab around the earliest slice of the compact stopped bad set. -/
theorem stoppedEarliestCylinder (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (hBU : Bornology.IsBounded U) (T : ℝ) (v w : (Space n × ℝ) → EReal)
    (hv : LowerSemicontinuousOn v U) (hw : UpperSemicontinuousOn w U)
    (hvbot : ∀ z ∈ U, v z ≠ ⊥) (hwtop : ∀ z ∈ U, w z ≠ ⊤)
    (hb : ∀ ζ ∈ frontier U, ζ.2 < T →
      (⊥ : EReal) < liminf v (𝓝[U] ζ) ∧ limsup w (𝓝[U] ζ) < ⊤ ∧
        limsup w (𝓝[U] ζ) ≤ liminf v (𝓝[U] ζ))
    (z₀ : Space n × ℝ) (hz₀ : z₀ ∈ U) (ht₀ : z₀.2 < T) (hbad : v z₀ < w z₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < T - z₀.2 ∧ v z₀ + (ε : EReal) < w z₀ ∧
      let F := stoppedBadSet U T ε v w
      IsCompact F ∧ z₀ ∈ F ∧ ∃ tstar : ℝ, (∃ x : Space n, (x,tstar) ∈ F) ∧
        (∀ z ∈ F, tstar ≤ z.2) ∧ ∃ (m : ℕ) (lo hi : Fin m → Space n) (σ τ : ℝ),
          (∀ i k, lo i k < hi i k) ∧
          (∀ k, Function.Injective (Sum.elim (fun i => lo i k) (fun i => hi i k))) ∧
          let D := ⋃ i, Analysis.Comparison.spatialBox (lo i) (hi i)
          Analysis.HasLipschitzBoundary D ∧
            (∀ C₁ C₂ : Set (Space n), (∃ x ∈ D, C₁ = connectedComponentIn D x) →
              (∃ x ∈ D, C₂ = connectedComponentIn D x) → C₁ ≠ C₂ →
                Disjoint (closure C₁) (closure C₂)) ∧
            Set.Finite {C : Set (Space n) | ∃ x ∈ D, C = connectedComponentIn D x} ∧
            {x : Space n | (x,tstar) ∈ F} ⊆ D ∧ σ < tstar ∧ tstar < τ ∧ τ < T - ε ∧
            IsCompact (closure D ×ˢ Icc σ τ) ∧ closure D ×ˢ Icc σ τ ⊆ U ∧
            Disjoint F (parabolicBoundary D σ τ) := by
  obtain ⟨a, ha, hagap⟩ := EReal.exists_between_coe_real (EReal.sub_pos.mpr hbad)
  obtain ⟨ε, hε, hεmin⟩ := exists_between (lt_min (EReal.coe_lt_coe_iff.mp ha) (sub_pos.mpr ht₀))
  have hεtime := hεmin.trans_le (min_le_right a (T - z₀.2))
  have hεgap : v z₀ + (ε : EReal) < w z₀ := by
    have hgap := (EReal.coe_lt_coe_iff.mpr (hεmin.trans_le (min_le_left a (T - z₀.2)))).trans hagap
    simpa only [add_comm] using EReal.add_lt_of_lt_sub hgap
  let F := stoppedBadSet U T ε v w
  have hF : IsCompact F := stopped_bad_set_isCompact U hU hBU T ε hε v w hv hw hvbot hwtop hb
  have hztime : z₀.2 < T - ε := by linarith only [hεtime]
  have hzF : z₀ ∈ F := ⟨hz₀, hztime.le, hεgap.le⟩
  obtain ⟨tstar, _, htB, hne, hfirst, hslice⟩ :=
    exists_earliest_compact_slice F hF z₀ hzF (T - ε) hztime
  let S : Set (Space n) := {x | (x, tstar) ∈ F}
  let V : Set (Space n) := {x | (x, tstar) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨m, lo, hi, _, _, _, hbox, hfaces, hcover, hcl, _⟩ :=
    exists_robust_distinct_spatial_cover S V hslice hne hV (fun _ hx => hx.1)
  let D := ⋃ i, spatialBox (lo i) (hi i)
  have hD : IsOpen D := isOpen_iUnion fun i => spatialBox_isOpen (lo i) (hi i)
  have hcD : IsCompact (closure D) := by
    change IsCompact (closure (⋃ i, spatialBox (lo i) (hi i)))
    rw [closure_iUnion_of_finite]
    exact isCompact_iUnion fun i => spatialBox_closure_isCompact (lo i) (hi i)
  have hclD : closure D ×ˢ {tstar} ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht' : t = tstar := ht
    subst t
    change x ∈ closure (⋃ i, spatialBox (lo i) (hi i)) at hx
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hcl i hi
  have hside : Disjoint F (frontier D ×ˢ {tstar}) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x, t⟩ hz ⟨hx, ht⟩
    have ht' : t = tstar := ht
    subst t
    rw [hD.frontier_eq] at hx
    exact hx.2 (hcover hz)
  obtain ⟨σ, τ, hσ, hτ, hτB, hcompact, hslab, _, hboundary⟩ :=
    exists_earliest_slice_slab U hU D hD hcD F hF tstar (T - ε) htB hclD hfirst hside
  obtain ⟨M, C, hcomponents, _, hcomponent, hsep⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_component_geometry lo hi hbox hfaces
  have hcomponentRange (c : Set (Space n)) (hc : ∃ x ∈ D, c = connectedComponentIn D x) :
      c ∈ range C := by
    obtain ⟨x, hx, rfl⟩ := hc
    change x ∈ (⋃ i, spatialBox (lo i) (hi i)) at hx
    rw [hcomponents] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact ⟨k, (hcomponent k x hk).symm⟩
  have hsum (k : Fin n) : Function.Injective (Sum.elim (fun i => lo i k) (fun i => hi i k)) := by
    let encode : Fin m ⊕ Fin m → Fin m × Bool :=
      Sum.elim (fun i => (i, false)) (fun i => (i, true))
    have hencode (q : Fin m ⊕ Fin m) :
        (if (encode q).2 then hi (encode q).1 k else lo (encode q).1 k) =
          Sum.elim (fun i => lo i k) (fun i => hi i k) q := by
      cases q <;> rfl
    intro q r hqr
    have he := hfaces k ((hencode q).trans (hqr.trans (hencode r).symm))
    cases q <;> cases r <;> simp [encode] at he ⊢ <;> exact he
  refine ⟨ε, hε, hεtime, hεgap, hF, hzF, tstar, hne, hfirst, m, lo, hi, σ, τ, hbox,
    hsum, distinct_box_union_has_lipschitz_boundary lo hi hbox hfaces, ?_, ?_,
    hcover, hσ, hτ, hτB, hcompact, hslab, hboundary⟩
  · intro c₁ c₂ hc₁ hc₂ hne
    obtain ⟨i, rfl⟩ := hcomponentRange c₁ hc₁
    obtain ⟨j, rfl⟩ := hcomponentRange c₂ hc₂
    exact hsep (fun hij => hne (congrArg C hij))
  · exact (finite_range C).subset fun c hc => hcomponentRange c hc

/-- Separate the stopped boundary values with uniform room below the shifted upper bound. -/
theorem stoppedContinuousSeparator (Pbd : Set (Space n × ℝ)) (hP : IsCompact Pbd)
    (v w : (Space n × ℝ) → EReal) (ε : ℝ) (hε : 0 < ε)
    (hv : LowerSemicontinuousOn v Pbd) (hw : UpperSemicontinuousOn w Pbd)
    (hb : ∀ z ∈ Pbd, v z ≠ ⊥ ∧ w z ≠ ⊤ ∧ w z < v z + (ε : EReal)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : C(Pbd, ℝ), ∀ z : Pbd,
      w z.val ≤ (f z : EReal) ∧ (f z : EReal) ≤ v z.val + ((ε - δ/2 : ℝ) : EReal) := by
  have _ : 0 < ε := hε
  obtain ⟨δ, f, hδ, _, hf⟩ :=
    exists_compact_boundary_separator Pbd hP v w hv hw
      (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2.1) ε
      (fun z hz => EReal.sub_lt_of_lt_add' (hb z hz).2.2)
  exact ⟨δ, hδ, f, hf⟩

/-- On a bounded open set in dimension at least two, for a Wiener exponent the one-sided frontier
bounds and order before the cutoff imply comparison of structural superparabolic and
subparabolic functions at every interior point before the cutoff. -/
theorem stoppedOpenSetComparison (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (hBU : Bornology.IsBounded U) (T : ℝ)
    (v w : (Space n × ℝ) → EReal) (hv : Coefficient.IsSuperparabolic p A U v)
    (hw : Coefficient.IsSubparabolic p A U w)
    (hb : ∀ ζ ∈ frontier U, ζ.2 < T →
      (⊥ : EReal) < liminf v (𝓝[U] ζ) ∧ limsup w (𝓝[U] ζ) < ⊤ ∧
        limsup w (𝓝[U] ζ) ≤ liminf v (𝓝[U] ζ)) :
    ∀ z ∈ U, z.2 < T → w z ≤ v z := by
  intro z hz hzt
  by_contra hbad
  have hwneg : Coefficient.IsSuperparabolic p A U (fun y => -w y) := hw
  have hwusc : UpperSemicontinuousOn w U := by
    simpa only [Function.comp_def, neg_neg] using
      continuous_neg.comp_lowerSemicontinuousOn_antitone hwneg.2.1 EReal.neg_strictAnti.antitone
  have hwtop (y) (hy : y ∈ U) : w y ≠ ⊤ :=
    fun heq => hwneg.2.2.1 y hy (EReal.neg_eq_bot_iff.mpr heq)
  obtain ⟨ε, hε, _, _, _, _, tstar, ⟨x, hx⟩, _, N, lo, hi, a, b, hbox,
    hfaces, _, _, _, hcover, hat, htb, hbT, hcompact, hfit, hdisj⟩ :=
    stoppedEarliestCylinder U hU hBU T v w hv.2.1 hwusc hv.2.2.1 hwtop hb
      z hz hzt (lt_of_not_ge hbad)
  let D := ⋃ j, spatialBox (lo j) (hi j)
  let P := parabolicBoundary D a b
  have hab := hat.trans htb
  have hPslab : P ⊆ closure D ×ˢ Icc a b := by
    rintro y (hy | hy)
    · have hya : y.2 = a := hy.2
      exact ⟨hy.1, hya.symm ▸ left_mem_Icc.mpr hab.le⟩
    · exact ⟨frontier_subset_closure hy.1, hy.2⟩
  have hPclosed : IsClosed P :=
    (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have hPcompact : IsCompact P := hcompact.of_isClosed_subset hPclosed hPslab
  have hPU := hPslab.trans hfit
  have hgap (y) (hy : y ∈ P) : w y < v y + (ε : EReal) := by
    refine lt_of_not_ge fun hle => Set.disjoint_left.mp hdisj ?_ hy
    exact ⟨hPU hy, ((hPslab hy).2.2.trans_lt hbT).le, hle⟩
  obtain ⟨δ, hδ, f, hf⟩ :=
    stoppedContinuousSeparator P hPcompact v w ε hε (hv.2.1.mono hPU) (hwusc.mono hPU)
      (fun y hy => ⟨hv.2.2.1 y (hPU hy), hwtop y (hPU hy), hgap y hy⟩)
  let c : ℝ := ε - δ / 2
  have hvshift : Coefficient.IsSuperparabolic p A U (fun y => v y + (c : EReal)) :=
    (constantShift p A U hU (fun _ => 0) v c).2.2.2.1.mp hv
  have hfaces' (i : Fin n) : Function.Injective (fun js : Fin N × Bool =>
      if js.2 then hi js.1 i else lo js.1 i) := by
    rintro ⟨j, s⟩ ⟨k, t⟩ heq
    cases s <;> cases t
    · have hjk : (Sum.inl j : Fin N ⊕ Fin N) = Sum.inl k := hfaces i heq
      exact congrArg (fun l => (l, false)) (Sum.inl.inj hjk)
    · have hjk : (Sum.inl j : Fin N ⊕ Fin N) = Sum.inr k := hfaces i heq
      cases hjk
    · have hjk : (Sum.inr j : Fin N ⊕ Fin N) = Sum.inl k := hfaces i heq
      cases hjk
    · have hjk : (Sum.inr j : Fin N ⊕ Fin N) = Sum.inr k := hfaces i heq
      exact congrArg (fun l => (l, true)) (Sum.inr.inj hjk)
  obtain ⟨h, _, _, htrace, _, hcompare⟩ :=
    Coefficient.Internal.stopped_auxiliary_cylinders hn p hp ν Λ ν₁ A lo hi hbox hfaces'
      a b hab U hU hfit f
  have hboundary (y : P) : (h y.val : EReal) ≤ v y.val + (c : EReal) ∧
      w y.val ≤ (h y.val : EReal) := by
    rw [htrace y]
    exact ⟨(hf y).2, (hf y).1⟩
  have hxCyl : (x, tstar) ∈ spaceTimeCylinder D a b := ⟨hcover hx, hat, htb⟩
  obtain ⟨hwh, hhv⟩ := hcompare _ w hvshift hw hboundary (x, tstar) hxCyl
  have hxGap : v (x, tstar) + (ε : EReal) ≤ w (x, tstar) := hx.2.2
  have hvtop : v (x, tstar) ≠ ⊤ := by
    intro heq
    rw [heq, EReal.top_add_coe] at hxGap
    exact hwtop _ hx.1 (top_le_iff.mp hxGap)
  have hc : (c : EReal) < (ε : EReal) :=
    EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (half_pos hδ))
  have hstrict : v (x, tstar) + (c : EReal) < v (x, tstar) + (ε : EReal) := by
    simpa only [add_comm] using
      EReal.add_lt_add_of_lt_of_le hc (le_refl (v (x, tstar))) (hv.2.2.1 _ hx.1) hvtop
  exact hstrict.not_ge (hxGap.trans (hwh.trans hhv))

/-- Stopped comparison orders the lower and upper envelopes in `def:perron`. -/
theorem perronOrderWiener (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) :
    ∀ z : Θ.carrier, Coefficient.lowerPerronEnvelope p A Θ f z ≤
      Coefficient.upperPerronEnvelope p A Θ f z := by
  obtain ⟨ζmax, _, hmax⟩ := Θ.isBounded.isCompact_closure.exists_isMaxOn
    (Θ.nonempty.mono subset_closure) continuous_snd.continuousOn
  intro z
  have hzt : z.val.2 < ζmax.2 + 1 :=
    (hmax (subset_closure z.property)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  unfold Coefficient.lowerPerronEnvelope Coefficient.upperPerronEnvelope
  refine iSup_le fun V => le_iInf fun W => ?_
  obtain ⟨hVsub, ⟨cV, hVbound⟩, hVboundary⟩ := V.property
  obtain ⟨hWsuper, ⟨cW, hWbound⟩, hWboundary⟩ := W.property
  refine stoppedOpenSetComparison hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen Θ.isBounded
    (ζmax.2 + 1) W.val V.val ⟨Θ.isOpen, hWsuper⟩ ⟨Θ.isOpen, hVsub⟩ ?_ z.val z.property hzt
  intro ζ hζ _
  let : NeBot (𝓝[Θ.carrier] ζ) :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
  have hWle : (cW : EReal) ≤ liminf W.val (𝓝[Θ.carrier] ζ) :=
    le_liminf_of_le (h := eventually_of_mem self_mem_nhdsWithin hWbound)
  have hVle : limsup V.val (𝓝[Θ.carrier] ζ) ≤ (cV : EReal) :=
    limsup_le_of_le (h := eventually_of_mem self_mem_nhdsWithin hVbound)
  exact ⟨(EReal.bot_lt_coe cW).trans_le hWle, hVle.trans_lt (EReal.coe_lt_top cV),
    (hVboundary ⟨ζ, hζ⟩).trans (hWboundary ⟨ζ, hζ⟩)⟩

end PParabolic.Coefficient.Internal
