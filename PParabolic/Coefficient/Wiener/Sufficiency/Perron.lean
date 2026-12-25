/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness
public import PParabolic.Coefficient.Wiener.Sufficiency.PerronCompetitor
public import PParabolic.Coefficient.Capacity.CompactPotential
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
import PParabolic.Boundary.Sufficiency.BoundaryPreparation
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Comparison.StoppedLocalization
import PParabolic.Coefficient.WholeSpace.Bounds
import PParabolic.Coefficient.Wiener.Sufficiency.Saturation
import PParabolic.Coefficient.Comparison.StoppedCylinders
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
import PParabolic.Supersolutions.BoundarySeparator

/-! Boundary preparation for `prop:sufficiency` and same-field pasting. -/

public section

open Set

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- Choose the reciprocal height, centered cylinder and exterior cap in `prop:sufficiency`. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_barrierData (Ω : PerronDomain n)
    (hzero : 0 ∈ frontier Ω.carrier) (f : C(frontier Ω.carrier, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (_hk : 0 < k) (d τ M H : ℝ) (hd : 0 < d) (hτ : 0 < τ),
      1 / (k : ℝ) < ε ∧
      (∀ ξ : frontier Ω.carrier, ξ.val ∈ closure (cylinder (barrierCylinder n d τ hd hτ)) →
        |f ξ - f ⟨0,hzero⟩| < ε) ∧
      sSup (Set.range (fun ξ : frontier Ω.carrier => |f ξ|)) < M ∧
      1 / (k : ℝ) < H ∧ M < f ⟨0,hzero⟩ + ε + H := by
  obtain ⟨_, k, d, τ, M, H, hk, hkε, hd, hτ, hlocal, hM, hH, hmargin, _⟩ :=
    Boundary.Internal.Sufficiency.exists_boundary_preparation
      Ω.carrier Ω.isOpen Ω.isBounded hzero f ε hε
  refine ⟨k, hk, d, τ, M, H, hd, hτ, hkε, hlocal, ?_, hH, ?_⟩
  · linarith only [hM, abs_nonneg (f ⟨0, hzero⟩)]
  · linarith only [hmargin]


open Filter
open scoped Classical Topology

open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox)
open Equation.Internal.Comparison
  (comparisonBox_closure spatialBox_isOpen spatialBox_closure_isCompact)
open Supersolutions.Internal.Comparison (exists_compact_boundary_separator)

/-- Compare on the connected component through the point by reindexing its boxes. -/
private theorem fitted_union_comparison {N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool =>
      if js.2 then hi js.1 i else lo js.1 i))
    (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (hfit : closure (⋃ j, spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U)
    (u : Space n × ℝ → EReal) (hu : Coefficient.IsSuperparabolic p A U u)
    (h : Space n × ℝ → ℝ) :
    let D := ⋃ j, spatialBox (lo j) (hi j)
    ContinuousOn h (closure D ×ˢ Icc a b) →
    Coefficient.IsWeakSolution p A (spaceTimeCylinder D a b) h →
    (∀ z ∈ parabolicBoundary D a b, (h z : EReal) ≤ u z) →
    ∀ z ∈ spaceTimeCylinder D a b, (h z : EReal) ≤ u z := by
  classical
  intro D hcont hweak hbd z hz
  obtain ⟨M, C, hD, hprops, hcomponent, hsep⟩ :=
    Dirichlet.Internal.Comparison.distinct_box_union_components hn lo hi hbox hfaces
  change D = ⋃ k, C k at hD
  have hzD : z.1 ∈ D := hz.1
  obtain ⟨k, hzk⟩ := mem_iUnion.mp (hD ▸ hzD)
  have hkD : C k ⊆ D := fun _ hx => hD.symm ▸ mem_iUnion.mpr ⟨k, hx⟩
  let center (j : Fin N) : Space n := fun i => (lo j i + hi j i) / 2
  have hcenter (j : Fin N) : center j ∈ spatialBox (lo j) (hi j) :=
    fun i => ⟨left_lt_add_div_two.mpr (hbox j i), add_div_two_lt_right.mpr (hbox j i)⟩
  have hpre (j : Fin N) : IsPreconnected (spatialBox (lo j) (hi j)) := by
    convert isPreconnected_univ_pi
      (s := fun i : Fin n => Ioo (lo j i) (hi j i)) (fun _ => isPreconnected_Ioo) using 1
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  have hboxD (j : Fin N) : spatialBox (lo j) (hi j) ⊆ D :=
    subset_iUnion (fun j => spatialBox (lo j) (hi j)) j
  let J := Finset.univ.filter (fun j => center j ∈ C k)
  let e : Fin J.card ≃ J := J.equivFin.symm
  let l (j : Fin J.card) := lo (e j).val
  let r (j : Fin J.card) := hi (e j).val
  have hCeq : (⋃ j, spatialBox (l j) (r j)) = C k := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      have hck : center (e j).val ∈ C k := (Finset.mem_filter.mp (e j).property).2
      have hsub := (hpre (e j).val).subset_connectedComponentIn
        (hcenter (e j).val) (hboxD (e j).val)
      exact hcomponent k _ hck ▸ hsub hxj
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hkD hx)
      have hsub := (hpre j).subset_connectedComponentIn hxj (hboxD j)
      have hck : center j ∈ C k := hcomponent k x hx ▸ hsub (hcenter j)
      let j' : J := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩⟩
      exact mem_iUnion.mpr ⟨e.symm j', by simpa only [l, r, e.apply_symm_apply] using hxj⟩
  have hfaces' (i : Fin n) : Function.Injective
      (fun js : Fin J.card × Bool => if js.2 then r js.1 i else l js.1 i) := by
    intro j j' heq
    have hh := hfaces i (a₁ := ((e j.1).val, j.2)) (a₂ := ((e j'.1).val, j'.2)) heq
    exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst hh))) (congrArg (Prod.snd : Fin N × Bool → Bool) hh)
  have hfront : frontier (C k) ⊆ frontier D := by
    have hDopen : IsOpen D := isOpen_iUnion fun j => spatialBox_isOpen (lo j) (hi j)
    intro x hx
    refine hDopen.frontier_eq ▸ ⟨closure_mono hkD (frontier_subset_closure hx), ?_⟩
    intro hxD
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hD ▸ hxD)
    by_cases hjk : j = k
    · subst j
      exact ((hprops k).2.1.frontier_eq ▸ hx).2 hj
    · exact Set.disjoint_left.mp (hsep (Ne.symm hjk)) (frontier_subset_closure hx) (subset_closure hj)
  have hCsub : closure (C k) ×ˢ Icc a b ⊆ closure D ×ˢ Icc a b :=
    Set.prod_mono (closure_mono hkD) Subset.rfl
  have hKsub : spaceTimeCylinder (C k) a b ⊆ spaceTimeCylinder D a b :=
    Set.prod_mono hkD Subset.rfl
  have hBsub : parabolicBoundary (C k) a b ⊆ parabolicBoundary D a b :=
    union_subset_union (Set.prod_mono (closure_mono hkD) Subset.rfl)
      (Set.prod_mono hfront Subset.rfl)
  have horder := Internal.fitted_component_comparison hn p hp ν Λ ν₁ A l r
    (fun j i => hbox (e j).val i) hfaces'
    (hCeq.symm ▸ (hprops k).2.2.2.1) a b hab U hU
    (by rw [hCeq]; exact hCsub.trans hfit) u hu h
  rw [hCeq] at horder
  exact horder (hcont.mono hCsub) (hweak.restrict ((hprops k).2.1.prod isOpen_Ioo) hKsub)
    (fun y hy => hbd y (hBsub hy)) z ⟨hzk, hz.2⟩

/-- Localize a positive discrepancy and compare the shifted test on the fitted slab. -/
private theorem stopped_parabolic_comparison
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (hBU : Bornology.IsBounded U)
    (T : ℝ) (u : Space n × ℝ → EReal) (h : Space n × ℝ → ℝ)
    (hu : Coefficient.IsSuperparabolic p A U u) (hh : Coefficient.IsParabolic p A U h)
    (hb : ∀ ζ ∈ frontier U, ζ.2 < T →
      ⊥ < liminf u (𝓝[U] ζ) ∧ limsup (fun z => (h z : EReal)) (𝓝[U] ζ) < ⊤ ∧
        limsup (fun z => (h z : EReal)) (𝓝[U] ζ) ≤ liminf u (𝓝[U] ζ)) :
    ∀ z ∈ U, z.2 < T → (h z : EReal) ≤ u z := by
  intro z hz hzt
  by_contra hbad
  let w : Space n × ℝ → EReal := fun y => h y
  have hwcont : ContinuousOn w U := continuous_coe_real_ereal.comp_continuousOn hh.1
  obtain ⟨ε, _, _, _, _, _, tstar, ⟨x, hx⟩, _, N, lo, hi, a, b, hbox,
    hfaces, _, _, _, hcover, hat, htb, hbT, _, hfit, hdisj⟩ :=
    Internal.stoppedEarliestCylinder U hU hBU T u w hu.2.1 hwcont.upperSemicontinuousOn hu.2.2.1
      (fun y _ => EReal.coe_ne_top (h y)) hb z hz hzt (lt_of_not_ge hbad)
  have hab := hat.trans htb
  let D := ⋃ j, spatialBox (lo j) (hi j)
  let P := parabolicBoundary D a b
  have hDopen : IsOpen D := isOpen_iUnion fun j => spatialBox_isOpen (lo j) (hi j)
  have hDcompact : IsCompact (closure D) := by
    change IsCompact (closure (⋃ j, spatialBox (lo j) (hi j)))
    rw [closure_iUnion_of_finite]
    exact isCompact_iUnion fun j => Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)
  have hPcompact : IsCompact P :=
    (hDcompact.prod isCompact_singleton).union
      ((hDcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc)
  have hPC : P ⊆ closure D ×ˢ Icc a b := by
    rintro y (hy | hy)
    · have hya : y.2 = a := hy.2
      exact ⟨hy.1, hya.symm ▸ left_mem_Icc.mpr hab.le⟩
    · exact ⟨frontier_subset_closure hy.1, hy.2⟩
  have hPU := hPC.trans hfit
  have hgap (y) (hy : y ∈ P) : w y - u y < (ε : EReal) := by
    by_contra hnot
    apply Set.disjoint_left.mp hdisj _ hy
    refine ⟨hPU hy, ((hPC hy).2.2.trans_lt hbT).le, ?_⟩
    rw [add_comm]
    exact (EReal.le_sub_iff_add_le (Or.inl (hu.2.2.1 y (hPU hy)))
      (Or.inr (EReal.coe_ne_top (h y)))).mp (le_of_not_gt hnot)
  obtain ⟨δ, _, hδ, _, hsep⟩ := exists_compact_boundary_separator P hPcompact u w
    (hu.2.1.mono hPU) (hwcont.upperSemicontinuousOn.mono hPU) (fun y hy => hu.2.2.1 y (hPU hy))
    (fun y _ => EReal.coe_ne_top (h y)) ε hgap
  let c : ℝ := ε - δ / 2
  have hc : c < ε := sub_lt_self _ (half_pos hδ)
  let g (y : Space n × ℝ) := h y - c
  have hgbd (y) (hy : y ∈ P) : (g y : EReal) ≤ u y := by
    apply (EReal.addLECancellable_coe c).add_le_add_iff_right.mp
    change ((h y - c : ℝ) : EReal) + (c : EReal) ≤ _
    rw [← EReal.coe_add, sub_add_cancel]
    exact (hsep ⟨y, hy⟩).1.trans (hsep ⟨y, hy⟩).2
  have hfaces' (i : Fin n) : Function.Injective (fun js : Fin N × Bool =>
      if js.2 then hi js.1 i else lo js.1 i) := by
    let encode : Fin N × Bool → Fin N ⊕ Fin N := fun q =>
      if q.2 then Sum.inr q.1 else Sum.inl q.1
    have hencode (q : Fin N × Bool) :
        Sum.elim (fun j => lo j i) (fun j => hi j i) (encode q) =
          (if q.2 then hi q.1 i else lo q.1 i) := by
      rcases q with ⟨j, q⟩
      cases q <;> rfl
    intro q r heq
    have he := hfaces i ((hencode q).trans (heq.trans (hencode r).symm))
    rcases q with ⟨j, q⟩
    rcases r with ⟨k, r⟩
    cases q <;> cases r <;> simp [encode] at he ⊢ <;> exact he
  have hKfit : spaceTimeCylinder D a b ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hfit
  have hgweak : Coefficient.IsWeakSolution p A (spaceTimeCylinder D a b) g := by
    change Coefficient.IsWeakSolution p A (D ×ˢ Ioo a b) g
    simpa only [g, sub_eq_add_neg] using
      (hh.2.restrict (hDopen.prod isOpen_Ioo) hKfit).add_const (-c)
  have hle := fitted_union_comparison hn p hp ν Λ ν₁ A lo hi hbox hfaces' a b hab U hU hfit u hu g
    ((hh.1.mono hfit).sub continuousOn_const) hgweak hgbd (x, tstar) ⟨hcover hx, hat, htb⟩
  have hnot : ((h (x,tstar) : ℝ) : EReal) < ((g (x,tstar) + ε : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by dsimp only [g]; linarith only [hc])
  have hle' : ((g (x,tstar) + ε : ℝ) : EReal) ≤ u (x,tstar) + (ε : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add_left hle _
  exact hnot.not_ge (hle'.trans hx.2.2)

/-- The lower semicontinuous minimum paste is superparabolic for the common field. -/
theorem _root_.PParabolic.Coefficient.Internal.bbgpPastedMinimumSuperparabolic
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (G U : Set (Space n × ℝ)) (hGU : G ⊆ U) (v w : Space n × ℝ → EReal)
    (hv : Coefficient.IsSuperparabolic p A U v) (hw : Coefficient.IsSuperparabolic p A G w) :
    let f := G.piecewise (fun z => min (v z) (w z)) v
    LowerSemicontinuousOn f U → Coefficient.IsSuperparabolic p A U f := by
  classical
  dsimp only
  intro hf
  let f := G.piecewise (fun z => min (v z) (w z)) v
  have hfv (z : Space n × ℝ) : f z ≤ v z := by
    by_cases hz : z ∈ G
    · rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hz]
      exact min_le_left _ _
    · rw [show f z = v z from piecewise_eq_of_notMem G _ _ hz]
  have hfw {z : Space n × ℝ} (hz : z ∈ G) : f z ≤ w z := by
    rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hz]
    exact min_le_right _ _
  refine ⟨hv.1, hf, ?_, ?_, ?_⟩
  · intro z hz
    change f z ≠ ⊥
    by_cases hzG : z ∈ G
    · rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hzG]
      exact (lt_min (bot_lt_iff_ne_bot.mpr (hv.2.2.1 z (hGU hzG)))
        (bot_lt_iff_ne_bot.mpr (hw.2.2.1 z hzG))).ne'
    · simpa only [f, piecewise_eq_of_notMem _ _ _ hzG] using hv.2.2.1 z hz
  · exact hv.2.2.2.1.trans (closure_mono fun z hz =>
      ⟨hz.1, ne_top_of_le_ne_top hz.2 (hfv z)⟩)
  · intro lo hi s t hlohi hst hbox h hcont hpara hbd
    let Q := comparisonBox lo hi s t
    let O := Q ∩ G
    have hQopen : IsOpen Q := (spatialBox_isOpen lo hi).prod isOpen_Ioo
    have hOopen : IsOpen O := hQopen.inter hw.1
    have hOQ : O ⊆ Q := inter_subset_left
    have hOG : O ⊆ G := inter_subset_right
    have hOclQ : O ⊆ closure Q := hOQ.trans subset_closure
    have hObdd : Bornology.IsBounded O := by
      have hQcl : IsCompact (closure Q) := by
        rw [show Q = comparisonBox lo hi s t from rfl, comparisonBox_closure lo hi hst]
        exact (spatialBox_closure_isCompact lo hi).prod isCompact_Icc
      exact hQcl.isBounded.subset hOclQ
    have hleV : ∀ z ∈ Q, (h z : EReal) ≤ v z :=
      hv.2.2.2.2 lo hi s t hlohi hst hbox h hcont hpara fun z hz =>
        (hbd z hz).trans (hfv z)
    have hleQboundary {ζ : Space n × ℝ} (hζ : ζ ∈ closure Q) (hζt : ζ.2 < t)
        (hζQ : ζ ∉ Q) : ζ ∈ comparisonBoundary lo hi s t := by
      have hζprod : ζ ∈ closure (spatialBox lo hi) ×ˢ Icc s t := by
        simpa only [Q, comparisonBox_closure lo hi hst] using hζ
      rw [comparisonBoundary]
      rcases eq_or_lt_of_le hζprod.2.1 with htime | htime
      · exact Or.inl ⟨hζprod.1, htime.symm⟩
      · have hx : ζ.1 ∉ spatialBox lo hi := fun hx => hζQ ⟨hx, htime, hζt⟩
        have hfront : ζ.1 ∈ frontier (spatialBox lo hi) := by
          rw [(spatialBox_isOpen lo hi).frontier_eq]
          exact ⟨hζprod.1, hx⟩
        exact Or.inr ⟨hfront, hζprod.2⟩
    have hlower : ∀ ζ ∈ frontier O, ζ.2 < t →
        ⊥ < liminf w (𝓝[O] ζ) ∧
          limsup (fun z => (h z : EReal)) (𝓝[O] ζ) < ⊤ ∧
          limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ liminf w (𝓝[O] ζ) := by
      intro ζ hζ hζt
      have hζclQ : ζ ∈ closure Q := closure_mono hOQ (frontier_subset_closure hζ)
      have hζU := hbox hζclQ
      have hζO : ζ ∉ O := by
        rw [hOopen.frontier_eq] at hζ
        exact hζ.2
      have hζf : (h ζ : EReal) ≤ f ζ := by
        by_cases hζQ : ζ ∈ Q
        · have hζG : ζ ∉ G := fun hζG => hζO ⟨hζQ, hζG⟩
          simpa only [f, piecewise_eq_of_notMem _ _ _ hζG] using hleV ζ hζQ
        · exact hbd ζ (hleQboundary hζclQ hζt hζQ)
      have hlimf : f ζ ≤ liminf f (𝓝[O] ζ) :=
        lowerSemicontinuousWithinAt_iff_le_liminf.mp
          (((show LowerSemicontinuousOn f U from hf) ζ hζU).mono (hOclQ.trans hbox))
      have hlimw := hζf.trans (hlimf.trans (liminf_le_liminf
        (eventually_mem_nhdsWithin.mono fun y hy => hfw (hOG hy))))
      have hlimh : limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ (h ζ : EReal) :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp
          (((continuous_coe_real_ereal.comp_continuousOn hcont).upperSemicontinuousOn
            ζ hζclQ).mono hOclQ)
      exact ⟨(EReal.bot_lt_coe (h ζ)).trans_le hlimw,
        hlimh.trans_lt (EReal.coe_lt_top (h ζ)), hlimh.trans hlimw⟩
    have hparaO : Coefficient.IsParabolic p A O h :=
      ⟨hpara.1.mono hOQ, hpara.2.restrict hOopen hOQ⟩
    have hleW := stopped_parabolic_comparison hn p hp ν Λ ν₁ A O hOopen hObdd t w h
      (hw.restrict hOopen hOG) hparaO hlower
    intro z hz
    change (h z : EReal) ≤ f z
    by_cases hzG : z ∈ G
    · rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hzG]
      exact le_min (hleV z hz) (hleW z ⟨hz, hzG⟩ hz.2.2)
    · simpa only [f, piecewise_eq_of_notMem _ _ _ hzG] using hleV z hz

/-- The BBGP pasting step used in the sufficiency proof. -/
theorem _root_.PParabolic.Coefficient.Internal.pastedMinimumSuperparabolicOfBBGP
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (G U : Set (Space n × ℝ)) (hGU : G ⊆ U) (v w : Space n × ℝ → EReal)
    (hv : PParabolic.Coefficient.IsSuperparabolic p A U v)
    (hw : PParabolic.Coefficient.IsSuperparabolic p A G w) :
    let f := G.piecewise (fun z => min (v z) (w z)) v
    LowerSemicontinuousOn f U → PParabolic.Coefficient.IsSuperparabolic p A U f :=
  bbgpPastedMinimumSuperparabolic hn p hp ν Λ ν₁ A G U hGU v w hv hw

/-- A lower semicontinuous minimum paste is superparabolic for the common field. -/
theorem _root_.PParabolic.Coefficient.Internal.pastedMinimumSuperparabolic
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (G U : Set (Space n × ℝ)) (hGU : G ⊆ U) (v w : Space n × ℝ → EReal)
    (hv : PParabolic.Coefficient.IsSuperparabolic p A U v)
    (hw : PParabolic.Coefficient.IsSuperparabolic p A G w) :
    let f := G.piecewise (fun z => min (v z) (w z)) v
    LowerSemicontinuousOn f U → PParabolic.Coefficient.IsSuperparabolic p A U f :=
  pastedMinimumSuperparabolicOfBBGP hn p hp ν Λ ν₁ A G U hGU v w hv hw

/-- A continuous parabolic test satisfies comparison from above for the same field. -/
private theorem parabolic_test_is_subparabolic
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (O : Set (Space n × ℝ)) (hO : IsOpen O) (h : Space n × ℝ → ℝ)
    (hpara : Coefficient.IsParabolic p A O h) :
    Coefficient.IsSubparabolic p A O (fun z => (h z : EReal)) := by
  change Coefficient.IsSuperparabolic p A O (fun z => -(h z : EReal))
  simp only [← EReal.coe_neg]
  have hcont : ContinuousOn (fun z => -h z) O := hpara.1.neg
  have hbounded : locallyBoundedValues O (fun z => -h z) := by
    intro z hz
    refine ⟨|-h z| + 1, ?_⟩
    exact ((hcont z hz).abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hy => hy.le
  have hweak : Coefficient.IsWeakSupersolution p A O (fun z => -h z) := by
    have hneg : Coefficient.IsWeakSolution p A O (fun z => -h z) := by
      simpa only [zero_sub, neg_zero] using hpara.2.const_sub (ν := ν) (Λ := Λ) 0
    obtain ⟨gradient, hgradient⟩ := hneg
    exact ⟨gradient, hgradient.to_super_and_sub.1⟩
  refine ⟨hO, (continuous_coe_real_ereal.comp_continuousOn hcont).lowerSemicontinuousOn,
    fun z _ => EReal.coe_ne_bot (-h z), ?_, ?_⟩
  · intro z hz
    exact subset_closure ⟨hz, EReal.coe_ne_top (-h z)⟩
  · intro a b s t hab hst hR g hg hpar hbd z hz
    have hae := Internal.structuralWeakBoxComparison hn p hp ν Λ ν₁ A O hO _ hbounded hweak
      a b s t hab hst hR g hpar hg (fun y hy hyO => by
        rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt O hO
          (fun x => -h x) ⟨y, hyO⟩ ((hcont y hyO).continuousAt (hO.mem_nhds hyO))]
        exact hbd y hy)
    have hRopen : IsOpen (comparisonBox a b s t) := (spatialBox_isOpen a b).prod isOpen_Ioo
    have hnegR := hcont.mono (subset_closure.trans hR)
    have hgR := hg.mono subset_closure
    have heq : EqOn (fun y => min (g y) (-h y)) g (comparisonBox a b s t) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq (hae.mono fun _ hy => min_eq_left hy)
        hRopen (hgR.inf hnegR) hgR
    exact EReal.coe_le_coe_iff.mpr (min_eq_left_iff.mp (heq hz))

/-- Compare the box test on the open intersection up to the box top. -/
theorem _root_.PParabolic.Coefficient.Internal.pastedMinimumSuperparabolicOfStoppedComparison
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (G U : Set (Space n × ℝ)) (hGU : G ⊆ U) (v w : Space n × ℝ → EReal)
    (hv : PParabolic.Coefficient.IsSuperparabolic p A U v)
    (hw : PParabolic.Coefficient.IsSuperparabolic p A G w) :
    let f := G.piecewise (fun z => min (v z) (w z)) v
    LowerSemicontinuousOn f U → PParabolic.Coefficient.IsSuperparabolic p A U f := by
  classical
  dsimp only
  intro hf
  let f := G.piecewise (fun z => min (v z) (w z)) v
  have hfv (z : Space n × ℝ) : f z ≤ v z := by
    by_cases hz : z ∈ G
    · rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hz]
      exact min_le_left _ _
    · rw [show f z = v z from piecewise_eq_of_notMem G _ _ hz]
  have hfw {z : Space n × ℝ} (hz : z ∈ G) : f z ≤ w z := by
    rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hz]
    exact min_le_right _ _
  refine ⟨hv.1, hf, ?_, ?_, ?_⟩
  · intro z hz
    change f z ≠ ⊥
    by_cases hzG : z ∈ G
    · rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hzG]
      exact (lt_min (bot_lt_iff_ne_bot.mpr (hv.2.2.1 z (hGU hzG)))
        (bot_lt_iff_ne_bot.mpr (hw.2.2.1 z hzG))).ne'
    · simpa only [f, piecewise_eq_of_notMem _ _ _ hzG] using hv.2.2.1 z hz
  · exact hv.2.2.2.1.trans (closure_mono fun z hz =>
      ⟨hz.1, ne_top_of_le_ne_top hz.2 (hfv z)⟩)
  · intro lo hi s t hlohi hst hbox h hcont hpara hbd
    let Q := comparisonBox lo hi s t
    let O := Q ∩ G
    have hQopen : IsOpen Q := (spatialBox_isOpen lo hi).prod isOpen_Ioo
    have hOopen : IsOpen O := hQopen.inter hw.1
    have hOQ : O ⊆ Q := inter_subset_left
    have hOG : O ⊆ G := inter_subset_right
    have hOclQ : O ⊆ closure Q := hOQ.trans subset_closure
    have hObdd : Bornology.IsBounded O := by
      have hQcl : IsCompact (closure Q) := by
        rw [show Q = comparisonBox lo hi s t from rfl, comparisonBox_closure lo hi hst]
        exact (spatialBox_closure_isCompact lo hi).prod isCompact_Icc
      exact hQcl.isBounded.subset hOclQ
    have hleV : ∀ z ∈ Q, (h z : EReal) ≤ v z :=
      hv.2.2.2.2 lo hi s t hlohi hst hbox h hcont hpara fun z hz =>
        (hbd z hz).trans (hfv z)
    have hleQboundary {ζ : Space n × ℝ} (hζ : ζ ∈ closure Q) (hζt : ζ.2 < t)
        (hζQ : ζ ∉ Q) : ζ ∈ comparisonBoundary lo hi s t := by
      have hζprod : ζ ∈ closure (spatialBox lo hi) ×ˢ Icc s t := by
        simpa only [Q, comparisonBox_closure lo hi hst] using hζ
      rw [comparisonBoundary]
      rcases eq_or_lt_of_le hζprod.2.1 with htime | htime
      · exact Or.inl ⟨hζprod.1, htime.symm⟩
      · have hx : ζ.1 ∉ spatialBox lo hi := fun hx => hζQ ⟨hx, htime, hζt⟩
        have hfront : ζ.1 ∈ frontier (spatialBox lo hi) := by
          rw [(spatialBox_isOpen lo hi).frontier_eq]
          exact ⟨hζprod.1, hx⟩
        exact Or.inr ⟨hfront, hζprod.2⟩
    have hlower : ∀ ζ ∈ frontier O, ζ.2 < t →
        ⊥ < liminf w (𝓝[O] ζ) ∧
          limsup (fun z => (h z : EReal)) (𝓝[O] ζ) < ⊤ ∧
          limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ liminf w (𝓝[O] ζ) := by
      intro ζ hζ hζt
      have hζclQ : ζ ∈ closure Q := closure_mono hOQ (frontier_subset_closure hζ)
      have hζU := hbox hζclQ
      have hζO : ζ ∉ O := by
        rw [hOopen.frontier_eq] at hζ
        exact hζ.2
      have hζf : (h ζ : EReal) ≤ f ζ := by
        by_cases hζQ : ζ ∈ Q
        · have hζG : ζ ∉ G := fun hζG => hζO ⟨hζQ, hζG⟩
          simpa only [f, piecewise_eq_of_notMem _ _ _ hζG] using hleV ζ hζQ
        · exact hbd ζ (hleQboundary hζclQ hζt hζQ)
      have hlimf : f ζ ≤ liminf f (𝓝[O] ζ) :=
        lowerSemicontinuousWithinAt_iff_le_liminf.mp
          (((show LowerSemicontinuousOn f U from hf) ζ hζU).mono (hOclQ.trans hbox))
      have hlimw := hζf.trans (hlimf.trans (liminf_le_liminf
        (eventually_mem_nhdsWithin.mono fun y hy => hfw (hOG hy))))
      have hlimh : limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ (h ζ : EReal) :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp
          (((continuous_coe_real_ereal.comp_continuousOn hcont).upperSemicontinuousOn
            ζ hζclQ).mono hOclQ)
      exact ⟨(EReal.bot_lt_coe (h ζ)).trans_le hlimw,
        hlimh.trans_lt (EReal.coe_lt_top (h ζ)), hlimh.trans hlimw⟩
    have hparaO : Coefficient.IsParabolic p A O h :=
      ⟨hpara.1.mono hOQ, hpara.2.restrict hOopen hOQ⟩
    have hsub := parabolic_test_is_subparabolic hn p hp ν Λ ν₁ A O hOopen h hparaO
    have hleW := Internal.stoppedOpenSetComparison hn p hp ν Λ ν₁ A O hOopen hObdd t w
      (fun z => (h z : EReal)) (hw.restrict hOopen hOG) hsub hlower
    intro z hz
    change (h z : EReal) ≤ f z
    by_cases hzG : z ∈ G
    · rw [show f z = min (v z) (w z) from piecewise_eq_of_mem G _ _ hzG]
      exact le_min (hleV z hz) (hleW z ⟨hz, hzG⟩ hz.2.2)
    · simpa only [f, piecewise_eq_of_notMem _ _ _ hzG] using hleV z hz

set_option linter.unusedVariables false in
/-- The compact potential tends to zero at the artificial bottom and sides, including the top rim. -/
theorem _root_.PParabolic.Coefficient.Internal.potentialZeroAtArtificialBoundary
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n) (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (hQ : d.toReferenceCylinder = barrierCylinder n r τ hr hτ)
    (hK : (∀ z ∈ d.compactSet, z.2 < 0)) :
    ∀ z ∈ parabolicBoundary d.domain.carrier d.bottom d.top,
      Tendsto (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)
        (Filter.comap Subtype.val (𝓝[cylinder d.toReferenceCylinder] z)) (𝓝 0) ∧
      Tendsto (fun y => d.height - PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d y)
        (Filter.comap Subtype.val (𝓝[cylinder d.toReferenceCylinder] z)) (𝓝 d.height) := by
  intro z hz
  have hzK : z ∉ d.compactSet := by
    intro hzK
    have hzC := d.subset hzK
    rcases hz with hbottom | hside
    · exact (ne_of_gt hzC.2.1) (mem_singleton_iff.mp hbottom.2)
    · rw [d.domain.isOpen.frontier_eq] at hside
      exact hside.1.2 hzC.1
  let Q := d.toReferenceCylinder
  let approach : Filter (Space n × ℝ) := 𝓝[cylinder Q] z
  let V := PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
  have hC : range Q.rayInclusion ∈ comap Subtype.val approach := by
    have hmem : cylinder Q ∈ approach := self_mem_nhdsWithin
    refine mem_of_superset (preimage_mem_comap hmem) ?_
    intro y hy
    exact ⟨⟨y.val, hy⟩, Subtype.ext rfl⟩
  have hred := Internal.compactContinuousReferenceBoundary hn p hp ν Λ ν₁ A d z hz hzK
  have hvalue := (compactPotential_characterization hn p hp ν Λ ν₁ A d V).mpr rfl
  have hV : Tendsto V (comap Subtype.val approach) (𝓝 0) := by
    apply (tendsto_comap'_iff hC).mp
    rw [comap_comap]
    apply EReal.tendsto_coe.mp
    rw [EReal.coe_zero]
    exact hred.congr fun y => (hvalue (Q.rayInclusion y)).1.symm
  refine ⟨hV, ?_⟩
  simpa only [sub_zero] using tendsto_const_nhds.sub hV

set_option linter.unusedVariables false in
/-- At the joining time the retained ray value agrees with the past liminf. -/
theorem _root_.PParabolic.Coefficient.Internal.retainedTopValue
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier) (f : C(frontier Ω.carrier, ℝ))
    (ε : ℝ) (hε : 0 < ε)
    (d : PParabolic.Coefficient.CapacityDatum n) (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (hQ : d.toReferenceCylinder = barrierCylinder n r τ hr hτ)
    (hK : (∀ z ∈ d.compactSet, z.2 < 0))
    (M : ℝ) (hM : M < f ⟨0, hzero⟩ + ε + d.height) :
    ∀ z ∈ Ω.carrier, z.2 = d.top →
      ((∀ hz : z ∈ continuation d.domain d.bottom,
        (upperBarrier d (f ⟨0, hzero⟩ + ε) M
          (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)) z =
          (min M (f ⟨0, hzero⟩ + ε + d.height -
            PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d ⟨z, hz⟩) : ℝ)) ∧
       (z.1 ∉ d.domain.carrier →
          (upperBarrier d (f ⟨0, hzero⟩ + ε) M
            (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)) z = (M : EReal))) ∧
      (upperBarrier d (f ⟨0, hzero⟩ + ε) M
        (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)) z =
        liminf (upperBarrier d (f ⟨0, hzero⟩ + ε) M
          (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d))
          (𝓝[(Ω.carrier ∩ {z | z.2 < d.top})] z) := by
  classical
  let c := f ⟨0, hzero⟩ + ε
  let V := PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
  let B := upperBarrier d c M V
  intro z hz hzt
  let past := Ω.carrier ∩ {y : Space n × ℝ | y.2 < d.top}
  change ((∀ hy : z ∈ continuation d.domain d.bottom,
    B z = ((min M (c + d.height - V ⟨z, hy⟩) : ℝ) : EReal)) ∧
    (z.1 ∉ d.domain.carrier → B z = (M : EReal))) ∧ B z = liminf B (𝓝[past] z)
  have hbranch {y : Space n × ℝ} (hy : y ∈ continuation d.domain d.bottom)
      (ht : y.2 ≤ d.top) : B y = ((min M (c + d.height - V ⟨y, hy⟩) : ℝ) : EReal) := by
    exact dif_pos ⟨hy, ht⟩
  have hout {y : Space n × ℝ} (hy : y.1 ∉ d.domain.carrier) : B y = (M : EReal) := by
    exact dif_neg (fun h => hy h.1.1)
  refine ⟨⟨fun hy => hbranch hy hzt.le, hout⟩, ?_⟩
  -- Openness of Ω leaves a full left time filter through z.
  have : NeBot (𝓝[past] z) := by
    have hpast : past = Ω.carrier ∩ (univ ×ˢ Iio d.top) := by
      ext y
      simp [past]
    rw [hpast, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ω.isOpen.mem_nhds hz))]
    change NeBot (𝓝[univ ×ˢ Iio d.top] (z.1, z.2))
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    have : NeBot (𝓝[Iio d.top] z.2) := nhdsWithin_Iio_neBot hzt.le
    infer_instance
  suffices h : Tendsto B (𝓝[past] z) (𝓝 (B z)) from h.liminf_eq.symm
  by_cases hzD : z.1 ∈ d.domain.carrier
  · have hzray : z ∈ continuation d.domain d.bottom :=
      ⟨hzD, hzt ▸ d.bottom_lt_top⟩
    have hzoff : z ∈ continuation d.domain d.bottom \ d.compactSet :=
      ⟨hzray, fun hzK => (ne_of_lt (d.subset hzK).2.2) hzt⟩
    have hopen : IsOpen (continuation d.domain d.bottom \ d.compactSet) :=
      (isOpen_continuation _ _).sdiff d.isCompact.isClosed
    obtain ⟨u, _, hu, _, _, _, hcont⟩ := Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A d
    have hV : (fun y : continuation d.domain d.bottom => u y.val) = V :=
      (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hu
    have heq (y : continuation d.domain d.bottom) : V y = u y.val :=
      (congrFun hV y).symm
    have hc : ContinuousAt u z := (hcont z hzoff).continuousAt (hopen.mem_nhds hzoff)
    have hlim : Tendsto (fun y => min M (c + d.height - u y)) (𝓝 z)
        (𝓝 (min M (c + d.height - u z))) :=
      tendsto_const_nhds.min (tendsto_const_nhds.sub hc)
    rw [hbranch hzray hzt.le, heq]
    apply ((EReal.tendsto_coe.mpr hlim).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hzoff),
      self_mem_nhdsWithin (a := z) (s := past)] with y hy hyPast
    rw [hbranch hy.1 hyPast.2.le, heq]
  · rw [hout hzD]
    apply tendsto_const_nhds.congr'
    by_cases hzCl : z.1 ∈ closure d.domain.carrier
    · have hfront : z.1 ∈ frontier d.domain.carrier := by
        rw [d.domain.isOpen.frontier_eq]
        exact ⟨hzCl, hzD⟩
      have hzbd : z ∈ parabolicBoundary d.domain.carrier d.bottom d.top :=
        Or.inr ⟨hfront, hzt ▸ d.bottom_lt_top.le, hzt.le⟩
      have hlim := (potentialZeroAtArtificialBoundary hn p hp ν Λ ν₁ A d r τ hr hτ hQ hK z hzbd).1
      have hcut : ∀ᶠ y in comap (Subtype.val : continuation d.domain d.bottom → Space n × ℝ)
          (𝓝[cylinder d.toReferenceCylinder] z), V y < c + d.height - M :=
        hlim.eventually (Iio_mem_nhds (sub_pos.mpr hM))
      have hcap : {y | B y = (M : EReal)} ∈ 𝓝[cylinder d.toReferenceCylinder] z := by
        filter_upwards [eventually_comap.mp hcut, self_mem_nhdsWithin] with y hy hyC
        have hyRay := cylinder_subset_continuation d.toReferenceCylinder hyC
        have hsmall := hy ⟨y, hyRay⟩ rfl
        rw [hbranch hyRay hyC.2.2.le, min_eq_left (le_of_lt (lt_sub_comm.mp hsmall))]
      -- The same neighborhood works on the other branch, where the value is already M.
      obtain ⟨N, hN, hNC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hcap
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN,
        self_mem_nhdsWithin (a := z) (s := past)] with y hyN hyPast
      by_cases hyC : y ∈ cylinder d.toReferenceCylinder
      · exact (hNC ⟨hyN, hyC⟩).symm
      · exact (show B y = (M : EReal) from
          dif_neg (fun hy => hyC ⟨hy.1.1, hy.1.2, hyPast.2⟩)).symm
    · have hN : Prod.fst ⁻¹' (closure d.domain.carrier)ᶜ ∈ 𝓝 z :=
        (isClosed_closure.isOpen_compl.preimage continuous_fst).mem_nhds hzCl
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with y hy
      exact (hout (fun hyD => hy (subset_closure hyD))).symm

set_option linter.unusedVariables false in
/-- Saturation at the chosen reciprocal height supplies the local potential for sufficiency. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_sufficiencyPotential
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier) (f : C(frontier Ω.carrier, ℝ))
    (ε : ℝ) (hε : 0 < ε) (w : IntrinsicConstants) (hrec : ReceptionAt p A w)
    (k : ℕ) (hk : 0 < k) (d τ M H : ℝ) (hd : 0 < d) (hτ : 0 < τ)
    (hchosen : 1 / (k : ℝ) < ε ∧
      (∀ ξ : frontier Ω.carrier, ξ.val ∈ closure (cylinder (barrierCylinder n d τ hd hτ)) →
        |f ξ - f ⟨0,hzero⟩| < ε) ∧
      sSup (Set.range (fun ξ : frontier Ω.carrier => |f ξ|)) < M ∧
      1 / (k : ℝ) < H ∧ M < f ⟨0,hzero⟩ + ε + H)
    (hdiv : DivergesWienerSeries (PParabolic.Coefficient.intrinsicWienerTerm
      hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos
      (1 / (k : ℝ)) (by positivity))) :
    ∃ e : PParabolic.Coefficient.CapacityDatum n,
      e.toReferenceCylinder = barrierCylinder n d τ hd hτ ∧ e.height = H ∧
      e.compactSet ⊆ Ω.carrierᶜ ∩ {z | z.2 < 0} ∧
      ∀ᶠ z : continuation e.domain e.bottom in Filter.comap Subtype.val (𝓝 (0 : Space n × ℝ)),
        H - 1 / (k : ℝ) ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A e z := by
  have ha : 0 < 1 / (k : ℝ) := by positivity
  have hQzero : 0 ∈ cylinder (barrierCylinder n d τ hd hτ) := by
    change spatialLength (0 : Space n) < d ∧ -τ < 0 ∧ 0 < τ
    refine ⟨?_, neg_lt_zero.mpr hτ, hτ⟩
    rw [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_zero, norm_zero]
    exact hd
  obtain ⟨_, _, _, _, e, _, _, hQ, hheight, _, hsupport, hbound, _⟩ :=
    exists_saturatedCompactPotential hn p hp ν Λ ν₁ A Ω w hrec (1 / (k : ℝ)) ha hdiv
      H hchosen.2.2.2.1 (barrierCylinder n d τ hd hτ) hQzero 0
  exact ⟨e, hQ, hheight, hsupport, hbound⟩

open MeasureTheory in
set_option linter.unusedVariables false in
/-- The saturated compact potential and its height reflection solve the equation on the overlap. -/
theorem _root_.PParabolic.Coefficient.Internal.reflectSaturatedPotential
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
    (d : PParabolic.Coefficient.CapacityDatum n)
    (hE : d.compactSet ⊆ Ω.carrierᶜ ∩ {z | z.2 < 0})
    (V : Space n × ℝ → ℝ)
    (hV : ∀ z : continuation d.domain d.bottom,
      V z.val = PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d z)
    (a : ℝ)
    (hsat : ∀ᶠ z in (𝓝 (0 : Space n × ℝ)), ∀ hz : z ∈ continuation d.domain d.bottom,
      d.height - a ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d ⟨z,hz⟩) :
    let U := Ω.carrier ∩ cylinder d.toReferenceCylinder;
    PParabolic.Coefficient.IsParabolic p A U V ∧
      PParabolic.Coefficient.IsParabolic p A U (fun z => d.height - V z) ∧
      (∀ z ∈ U, 0 ≤ d.height - V z) ∧
      (∀ᶠ z in (𝓝 (0 : Space n × ℝ)), z ∈ U → d.height - V z ≤ a) := by
  let U := Ω.carrier ∩ cylinder d.toReferenceCylinder
  change Coefficient.IsParabolic p A U V ∧
    Coefficient.IsParabolic p A U (fun z => d.height - V z) ∧
    (∀ z ∈ U, 0 ≤ d.height - V z) ∧
    (∀ᶠ z in 𝓝 (0 : Space n × ℝ), z ∈ U → d.height - V z ≤ a)
  have hU : IsOpen U := Ω.isOpen.inter (isOpen_cylinder _)
  have hUray : U ⊆ continuation d.domain d.bottom :=
    fun _ hz => cylinder_subset_continuation _ hz.2
  have hUoff : U ⊆ continuation d.domain d.bottom \ d.compactSet :=
    fun _ hz => ⟨hUray hz, fun hzK => (hE hzK).1 hz.1⟩
  obtain ⟨u, _, hu, _, _, hsolution, hcontinuous⟩ :=
    Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  have hpotential : (fun z : continuation d.domain d.bottom => u z.val) =
      PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d :=
    (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hu
  have heq : EqOn u V U := fun z hz =>
    (congrFun hpotential ⟨z, hUray hz⟩).trans (hV ⟨z, hUray hz⟩).symm
  have hcont : ContinuousOn V U := (hcontinuous.mono hUoff).congr (fun z hz => (heq hz).symm)
  obtain ⟨G, hG⟩ := hsolution.restrict hU hUoff
  have hweak : Coefficient.IsWeakSolution p A U V := by
    have hae : u =ᵐ[volume.restrict U] V := (ae_restrict_mem hU.measurableSet).mono fun _ hz => heq hz
    refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU
      (Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hG.1.rawEnergy hae) hG.1.source_memLp, ?_⟩
    intro φ
    have hpair : weakIntegrand A u G φ =ᵐ[volume.restrict U] weakIntegrand A V G φ :=
      hae.mono fun z hz => by simp only [weakIntegrand, hz]
    rw [← integral_congr_ae hpair]
    exact hG.2 φ
  have hreflect : Coefficient.IsWeakSolution p A U (fun z => d.height - V z) :=
    (Internal.constantReflection p ν Λ A U hU V G (fun z => (V z : EReal)) d.height).2.2.1.mp hweak
  refine ⟨⟨hcont, hweak⟩, ⟨continuousOn_const.sub hcont, hreflect⟩, ?_, ?_⟩
  · intro z hz
    rw [← heq hz]
    exact sub_nonneg.mpr (hu ⟨z, hUray hz⟩).2.2
  · filter_upwards [hsat] with z hz hzU
    rw [hV ⟨z, hUray hzU⟩]
    exact sub_le_comm.mp (hz (hUray hzU))


/-- Pointwise equality on the domain preserves superparabolicity. -/
theorem superparabolic_congrOn {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {v w : Space n × ℝ → EReal}
    (hv : Coefficient.IsSuperparabolic p A U v) (heq : EqOn v w U) :
    Coefficient.IsSuperparabolic p A U w := by
  refine ⟨hv.1, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.2.1 z hz) hz
      (eventually_mem_nhdsWithin.mono fun _ hy => heq hy)
  · intro z hz
    rw [← heq hz]
    exact hv.2.2.1 z hz
  · exact hv.2.2.2.1.trans (closure_mono fun z hz => ⟨hz.1, heq hz.1 ▸ hz.2⟩)
  · intro l r s t hlr hst hbox q hq hpar hbd z hz
    rw [← heq (hbox (subset_closure hz))]
    refine hv.2.2.2.2 l r s t hlr hst hbox q hq hpar (fun y hy => ?_) z hz
    rw [heq (hbox (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      l r s t hst hy))]
    exact hbd y hy

set_option linter.unusedVariables false in
/-- Below the artificial top, the upper barrier is superparabolic and locally constant at the seam. -/
theorem _root_.PParabolic.Coefficient.Internal.pasteBelowTop
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier) (f : C(frontier Ω.carrier, ℝ))
    (ε : ℝ) (hε : 0 < ε) (d : PParabolic.Coefficient.CapacityDatum n)
    (hE : d.compactSet ⊆ Ω.carrierᶜ ∩ {z | z.2 < 0})
    (M : ℝ) (hM : M < f ⟨0,hzero⟩ + ε + d.height)
    (hzeroBoundary : ∀ z ∈ parabolicBoundary d.domain.carrier d.bottom d.top,
      Tendsto (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)
        (Filter.comap Subtype.val (𝓝[cylinder d.toReferenceCylinder] z)) (𝓝 0)) :
    PParabolic.Coefficient.IsSuperparabolic p A (Ω.carrier ∩ {z | z.2 < d.top})
      (upperBarrier d (f ⟨0,hzero⟩ + ε) M
        (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)) ∧
    ∀ z ∈ Ω.carrier ∩ {z | z.2 < d.top},
      z ∈ parabolicBoundary d.domain.carrier d.bottom d.top →
      ∀ᶠ y in 𝓝 z, (upperBarrier d (f ⟨0,hzero⟩ + ε) M
        (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)) y = (M : EReal) := by
  classical
  let c := f ⟨0, hzero⟩ + ε
  let V := PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
  let Q := cylinder d.toReferenceCylinder
  let U := Ω.carrier ∩ {z : Space n × ℝ | z.2 < d.top}
  let G := Ω.carrier ∩ Q
  let B := upperBarrier d c M V
  change Coefficient.IsSuperparabolic p A U B ∧
    ∀ z ∈ U, z ∈ parabolicBoundary d.domain.carrier d.bottom d.top →
      ∀ᶠ y in 𝓝 z, B y = (M : EReal)
  have hU : IsOpen U := Ω.isOpen.inter (isOpen_Iio.preimage continuous_snd)
  have hG : IsOpen G := Ω.isOpen.inter (isOpen_cylinder _)
  have hGU : G ⊆ U := fun _ hz => ⟨hz.1, hz.2.2.2⟩
  have hins {y : Space n × ℝ} (hy : y ∈ Q) :
      B y = ((min M (c + d.height - V ⟨y, cylinder_subset_continuation _ hy⟩) : ℝ) : EReal) :=
    dif_pos ⟨cylinder_subset_continuation _ hy, hy.2.2.le⟩
  have hout {y : Space n × ℝ} (ht : y.2 < d.top) (hy : y ∉ Q) : B y = (M : EReal) :=
    dif_neg (fun h => hy ⟨h.1.1, h.1.2, ht⟩)
  have hcollar : ∀ z ∈ U, z ∈ parabolicBoundary d.domain.carrier d.bottom d.top →
      ∀ᶠ y in 𝓝 z, B y = (M : EReal) := by
    intro z hz hzbd
    have hcut : ∀ᶠ y in comap (Subtype.val : continuation d.domain d.bottom → Space n × ℝ)
        (𝓝[Q] z), V y < c + d.height - M :=
      (hzeroBoundary z hzbd).eventually (Iio_mem_nhds (sub_pos.mpr hM))
    have hcap : {y | B y = (M : EReal)} ∈ 𝓝[Q] z := by
      filter_upwards [eventually_comap.mp hcut, self_mem_nhdsWithin] with y hy hyQ
      have hsmall := hy ⟨y, cylinder_subset_continuation _ hyQ⟩ rfl
      rw [hins hyQ, min_eq_left (le_of_lt (lt_sub_comm.mp hsmall))]
    obtain ⟨N, hN, hNQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hcap
    filter_upwards [hN, hU.mem_nhds hz] with y hyN hyU
    by_cases hyQ : y ∈ Q
    · exact hNQ ⟨hyN, hyQ⟩
    · exact hout hyU.2 hyQ
  refine ⟨?_, hcollar⟩
  let u : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ continuation d.domain d.bottom then V ⟨z, hz⟩ else 0
  have hu (z : continuation d.domain d.bottom) : u z.val = V z := dif_pos z.property
  have hvalue := (compactPotential_characterization hn p hp ν Λ ν₁ A d V).mpr rfl
  -- The height bound allows the reflection theorem to be used with tolerance d.height.
  have hsat : ∀ᶠ z in 𝓝 (0 : Space n × ℝ), ∀ hz : z ∈ continuation d.domain d.bottom,
      d.height - d.height ≤ V ⟨z, hz⟩ :=
    Eventually.of_forall fun z hz => sub_self d.height ▸ (hvalue ⟨z, hz⟩).2.1
  have hreflect := (reflectSaturatedPotential hn p hp ν Λ ν₁ A Ω hzero d hE u hu d.height hsat).2.1
  let w : Space n × ℝ → ℝ := fun z => d.height - u z + c
  have hwCont : ContinuousOn w G := hreflect.1.add continuousOn_const
  have hwBound : locallyBoundedValues G w := by
    intro z hz
    exact ⟨|w z| + 1, ((hwCont z hz).abs.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun _ hy => hy.le⟩
  have hwWeak : Coefficient.IsWeakSupersolution p A G w := by
    obtain ⟨D, hD⟩ := hreflect.2.add_const c
    exact ⟨D, hD.to_super_and_sub.1⟩
  have hwSuper : Coefficient.IsSuperparabolic p A G (fun z => (w z : EReal)) := by
    apply superparabolic_congrOn ((Internal.weakToComparison hn p hp ν Λ ν₁ A G hG w hwBound).1 hwWeak)
    intro z hz
    dsimp only
    rw [dif_pos hz]
    exact Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt G hG w ⟨z, hz⟩
      ((hwCont z hz).continuousAt (hG.mem_nhds hz))
  have hmin {z : Space n × ℝ} (hz : z ∈ G) :
      B z = ((min M (w z) : ℝ) : EReal) := by
    rw [hins hz.2, add_sub_assoc, add_comm c]
    simp only [w, hu ⟨z, cylinder_subset_continuation _ hz.2⟩]
  have hcont : ContinuousOn B U := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hzQ : z ∈ Q
    · have hzG : z ∈ G := ⟨hz.1, hzQ⟩
      have hc : ContinuousAt (fun y => ((min M (w y) : ℝ) : EReal)) z :=
        continuous_coe_real_ereal.continuousAt.comp
          (continuousAt_const.min ((hwCont z hzG).continuousAt (hG.mem_nhds hzG)))
      exact hc.congr_of_eventuallyEq (by
        filter_upwards [hG.mem_nhds hzG] with y hy
        exact hmin hy)
    · apply (continuousAt_const (y := (M : EReal))).congr_of_eventuallyEq
      by_cases hzcl : z ∈ closure Q
      · change z ∈ closure (d.domain.carrier ×ˢ Ioo d.bottom d.top) at hzcl
        rw [closure_prod_eq, closure_Ioo d.bottom_lt_top.ne] at hzcl
        have hbd : z ∈ parabolicBoundary d.domain.carrier d.bottom d.top := by
          rcases hzcl.2.1.eq_or_lt with ht | ht
          · exact Or.inl ⟨hzcl.1, ht.symm⟩
          · apply Or.inr
            rw [d.domain.isOpen.frontier_eq]
            exact ⟨⟨hzcl.1, fun hD => hzQ ⟨hD, ht, hz.2⟩⟩, hzcl.2⟩
        exact hcollar z hz hbd
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzcl, hU.mem_nhds hz] with y hy hyU
        exact hout hyU.2 fun hyQ => hy (subset_closure hyQ)
  let v : Space n × ℝ → EReal := fun _ => M
  let pasted : Space n × ℝ → EReal := by
    letI : ∀ z, Decidable (z ∈ G) := fun _ => Classical.propDecidable _
    exact G.piecewise (fun z => min (v z) (w z : EReal)) v
  have hEq : EqOn B pasted U := by
    intro z hz
    by_cases hzQ : z ∈ Q
    · have hzG : z ∈ G := ⟨hz.1, hzQ⟩
      rw [hmin hzG]
      simp only [pasted, Set.piecewise, if_pos hzG, v]
      exact EReal.coe_strictMono.monotone.map_min
    · have hzG : z ∉ G := fun h => hzQ h.2
      rw [hout hz.2 hzQ]
      simp only [pasted, Set.piecewise, if_neg hzG, v]
  have hv := (Internal.realConstants hn p hp ν Λ ν₁ A U hU M).2.1
  exact superparabolic_congrOn
    (pastedMinimumSuperparabolic hn p hp ν Λ ν₁ A G U hGU v (fun z => (w z : EReal))
      hv hwSuper (hcont.congr hEq.symm).lowerSemicontinuousOn) hEq.symm

set_option linter.unusedVariables false in
/-- Continue the upper competitor in `prop:sufficiency` by its constant cap. -/
theorem _root_.PParabolic.Coefficient.Internal.continueAcrossTop
    (p : Exponent) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier) (τ M : ℝ)
    (v : Space n × ℝ → EReal)
    (hv : PParabolic.Coefficient.IsSuperparabolic p A (Ω.carrier ∩ {z | z.2 < τ}) v)
    (hbelow : ∃ B : ℝ, ∀ z ∈ Ω.carrier, z.2 < τ → (B : EReal) ≤ v z)
    (habove : ∀ z ∈ Ω.carrier, z.2 < τ → v z ≤ (M : EReal))
    (htop : ∀ z ∈ Ω.carrier, z.2 = τ →
      v z = liminf v (𝓝[Ω.carrier ∩ {y | y.2 < τ}] z)) :
    PParabolic.Coefficient.IsSuperparabolic p A Ω.carrier
      (fun z => if z.2 ≤ τ then v z else (M : EReal)) := by
  let past := Ω.carrier ∩ {z : Space n × ℝ | z.2 < τ}
  let w (z : Space n × ℝ) : EReal := if z.2 ≤ τ then v z else (M : EReal)
  change Coefficient.IsSuperparabolic p A Ω.carrier w
  obtain ⟨B, hB⟩ := hbelow
  have hpastOpen : IsOpen past := Ω.isOpen.inter (isOpen_Iio.preimage continuous_snd)
  have hleft {z : Space n × ℝ} (hz : z ∈ Ω.carrier) (ht : z.2 = τ) :
      NeBot (𝓝[past] z) := by
    have hpast : past = Ω.carrier ∩ (univ ×ˢ Iio τ) := by
      ext y
      simp [past]
    rw [hpast, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ω.isOpen.mem_nhds hz))]
    change NeBot (𝓝[univ ×ˢ Iio τ] (z.1, z.2))
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    have : NeBot (𝓝[Iio τ] z.2) := nhdsWithin_Iio_neBot ht.le
    infer_instance
  have htopBounds {z : Space n × ℝ} (hz : z ∈ Ω.carrier) (ht : z.2 = τ) :
      (B : EReal) ≤ v z ∧ v z ≤ (M : EReal) := by
    have := hleft hz ht
    rw [htop z hz ht]
    have hmem : ∀ᶠ y in 𝓝[past] z, y ∈ past := self_mem_nhdsWithin
    exact ⟨le_liminf_of_le (h := hmem.mono fun y hy => hB y hy.1 hy.2),
      liminf_le_of_frequently_le' (hmem.mono (fun y hy => habove y hy.1 hy.2)).frequently⟩
  have hcap (z : Space n × ℝ) (hz : z ∈ Ω.carrier) : w z ≤ (M : EReal) := by
    rcases lt_trichotomy z.2 τ with ht | ht | ht
    · simpa only [w, if_pos ht.le] using habove z hz ht
    · simpa only [w, if_pos ht.le] using (htopBounds hz ht).2
    · simp only [w, if_neg (not_le_of_gt ht), le_rfl]
  refine ⟨Ω.isOpen, ?_, ?_, ?_, ?_⟩
  · intro z hz r hr
    rcases lt_trichotomy z.2 τ with ht | ht | ht
    · have hlocal := hv.2.1 z ⟨hz, ht⟩ r (by simpa only [w, if_pos ht.le] using hr)
      rw [nhdsWithin_eq_nhds.mpr (hpastOpen.mem_nhds ⟨hz, ht⟩)] at hlocal
      apply mem_nhdsWithin_of_mem_nhds
      filter_upwards [hlocal, hpastOpen.mem_nhds ⟨hz, ht⟩] with y hy hyp
      have hyt : y.2 < τ := hyp.2
      simpa only [w, if_pos hyt.le] using hy
    · have hrv : r < v z := by simpa only [w, if_pos ht.le] using hr
      obtain ⟨a, hra, hav⟩ := exists_between hrv
      have hev : ∀ᶠ y in 𝓝[past] z, a < v y :=
        eventually_lt_of_lt_liminf ((htop z hz ht) ▸ hav)
      have hlocal := eventually_nhds_nhdsWithin.mpr hev
      have hpoint := eventually_nhdsWithin_iff.mp hev
      filter_upwards [hlocal.filter_mono nhdsWithin_le_nhds,
        hpoint.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y hy hyp hyΩ
      rcases lt_trichotomy y.2 τ with hyt | hyt | hyt
      · simpa only [w, if_pos hyt.le] using hra.trans (hyp ⟨hyΩ, hyt⟩)
      · rw [show w y = v y from if_pos hyt.le, htop y hyΩ hyt]
        exact hra.trans_le (le_liminf_of_le (h := hy.mono fun _ h => h.le))
      · rw [show w y = (M : EReal) from if_neg (not_le_of_gt hyt)]
        exact hrv.trans_le (htopBounds hz ht).2
    · have hrM : r < (M : EReal) := by simpa only [w, if_neg (not_le_of_gt ht)] using hr
      apply mem_nhdsWithin_of_mem_nhds
      have hfuture : IsOpen {y : Space n × ℝ | τ < y.2} :=
        isOpen_Ioi.preimage continuous_snd
      filter_upwards [hfuture.mem_nhds ht] with y hy
      have hyt : τ < y.2 := hy
      simpa only [w, if_neg (not_le_of_gt hyt)] using hrM
  · intro z hz
    rcases lt_trichotomy z.2 τ with ht | ht | ht
    · simpa only [w, if_pos ht.le] using hv.2.2.1 z ⟨hz, ht⟩
    · rw [show w z = v z from if_pos ht.le]
      exact ((EReal.bot_lt_coe B).trans_le (htopBounds hz ht).1).ne'
    · simpa only [w, if_neg (not_le_of_gt ht)] using EReal.coe_ne_bot M
  · intro z hz
    exact subset_closure ⟨hz, ((hcap z hz).trans_lt (EReal.coe_lt_top M)).ne⟩
  · intro lo hi s t hlohi hst hbox q hq hpar hbd
    have hQopen : IsOpen (comparisonBox lo hi s t) := (spatialBox_isOpen lo hi).prod isOpen_Ioo
    -- Apply past comparison at a top time strictly between the evaluation point and the cut.
    have hpastOrder (z : Space n × ℝ) (hz : z ∈ comparisonBox lo hi s t) (hzt : z.2 < τ) :
        (q z : EReal) ≤ v z := by
      obtain ⟨c, hzc, hc⟩ := exists_between (lt_min hzt hz.2.2)
      have hsc := hz.2.1.trans hzc
      have hcτ := hc.trans_le (min_le_left _ _)
      have hct := hc.trans_le (min_le_right _ _)
      have hsmall : comparisonBox lo hi s c ⊆ comparisonBox lo hi s t :=
        fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.trans hct⟩
      have hclosed : closure (comparisonBox lo hi s c) ⊆ past := by
        intro y hy
        refine ⟨hbox (closure_mono hsmall hy), ?_⟩
        rw [comparisonBox_closure lo hi hsc] at hy
        exact hy.2.2.trans_lt hcτ
      apply hv.2.2.2.2 lo hi s c hlohi hsc hclosed q (hq.mono (closure_mono hsmall))
        ⟨hpar.1.mono hsmall, hpar.2.restrict ((spatialBox_isOpen lo hi).prod isOpen_Ioo) hsmall⟩
        ?_ z ⟨hz.1, hz.2.1, hzc⟩
      intro y hy
      have hyτ : y.2 ≤ τ := by
        rcases hy with hy | hy
        · exact (mem_singleton_iff.mp hy.2).trans_le (hsc.trans hcτ).le
        · exact hy.2.2.trans hcτ.le
      have hybd : y ∈ comparisonBoundary lo hi s t := by
        rcases hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr ⟨hy.1, hy.2.1, hy.2.2.trans hct.le⟩
      simpa only [w, if_pos hyτ] using hbd y hybd
    intro z hz
    rcases lt_trichotomy z.2 τ with ht | ht | ht
    · simpa only [w, if_pos ht.le] using hpastOrder z hz ht
    · have hzΩ := hbox (subset_closure hz)
      have := hleft hzΩ ht
      have hlim : Tendsto (fun y => (q y : EReal)) (𝓝[past] z) (𝓝 (q z : EReal)) :=
        (continuous_coe_real_ereal.continuousAt.comp
          ((hq.mono subset_closure z hz).continuousAt (hQopen.mem_nhds hz))).tendsto.mono_left
            nhdsWithin_le_nhds
      have horder : ∀ᶠ y in 𝓝[past] z, (q y : EReal) ≤ v y := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hQopen.mem_nhds hz), eventually_mem_nhdsWithin]
          with y hy hyp
        exact hpastOrder y hy hyp.2
      rw [show w z = v z from if_pos ht.le, htop z hzΩ ht, ← hlim.liminf_eq]
      exact liminf_le_liminf horder
    · rw [show w z = (M : EReal) from if_neg (not_le_of_gt ht)]
      apply EReal.coe_le_coe_iff.mpr
      refine Internal.comparisonBox_le_height (ν := ν) (Λ := Λ) hst hq hpar ?_ z hz
      intro y hy
      have hyΩ := hbox
        (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy)
      exact EReal.coe_le_coe_iff.mp ((hbd y hy).trans (hcap y hyΩ))

set_option linter.unusedVariables false in
/-- The continued barrier satisfies the upper Perron boundary condition and is small near zero. -/
theorem _root_.PParabolic.Coefficient.Internal.pastePerronCompetitor
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier) (f : C(frontier Ω.carrier, ℝ))
    (ε : ℝ) (hε : 0 < ε) (d : PParabolic.Coefficient.CapacityDatum n)
    (a M : ℝ) (ha : 0 < a) (haε : a < ε)
    (hclose : ∀ ξ : frontier Ω.carrier, ξ.val ∈ closure (cylinder d.toReferenceCylinder) →
      |f ξ - f ⟨0,hzero⟩| < ε)
    (hM : sSup (range (fun ξ : frontier Ω.carrier => |f ξ|)) < M)
    (hV : ∀ᶠ z : continuation d.domain d.bottom in Filter.comap Subtype.val (𝓝 (0 : Space n × ℝ)),
      d.height - a ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d z)
    (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (hQ : d.toReferenceCylinder = barrierCylinder n r τ hr hτ)
    (hE : d.compactSet ⊆ Ω.carrierᶜ ∩ {z | z.2 < 0})
    (hjoin : M < f ⟨0,hzero⟩ + ε + d.height) :
    (upperBarrier d (f ⟨0,hzero⟩ + ε) M
      (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)) ∈
      PParabolic.Coefficient.upperPerronClass p A Ω f ∧
    ∀ᶠ z in 𝓝[Ω.carrier] (0 : Space n × ℝ),
      (upperBarrier d (f ⟨0,hzero⟩ + ε) M
        (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)) z ≤
        (f ⟨0,hzero⟩ + ε + a : ℝ) := by
  classical
  let c := f ⟨0, hzero⟩ + ε
  let V := PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
  let Q := cylinder d.toReferenceCylinder
  let B := upperBarrier d c M V
  change B ∈ PParabolic.Coefficient.upperPerronClass p A Ω f ∧
    ∀ᶠ z in 𝓝[Ω.carrier] (0 : Space n × ℝ), B z ≤ ((c + a : ℝ) : EReal)
  have hbranch {z : Space n × ℝ} (hz : z ∈ continuation d.domain d.bottom)
      (ht : z.2 ≤ d.top) : B z = ((min M (c + d.height - V ⟨z, hz⟩) : ℝ) : EReal) :=
    dif_pos ⟨hz, ht⟩
  have hconstant {z : Space n × ℝ}
      (hz : ¬ (z ∈ continuation d.domain d.bottom ∧ z.2 ≤ d.top)) : B z = (M : EReal) :=
    dif_neg hz
  have hheight (z : continuation d.domain d.bottom) : V z ≤ d.height :=
    (((compactPotential_characterization hn p hp ν Λ ν₁ A d V).mpr rfl) z).2.2
  have hbounds (z : Space n × ℝ) : ((min M c : ℝ) : EReal) ≤ B z ∧ B z ≤ (M : EReal) := by
    by_cases hz : z ∈ continuation d.domain d.bottom ∧ z.2 ≤ d.top
    · rw [hbranch hz.1 hz.2]
      exact ⟨EReal.coe_le_coe_iff.mpr (min_le_min le_rfl (by
        rw [add_sub_assoc]
        exact le_add_of_nonneg_right (sub_nonneg.mpr (hheight ⟨z, hz.1⟩)))),
        EReal.coe_le_coe_iff.mpr (min_le_left _ _)⟩
    · rw [hconstant hz]
      exact ⟨EReal.coe_le_coe_iff.mpr (min_le_left _ _), le_rfl⟩
  have hK : ∀ z ∈ d.compactSet, z.2 < 0 := fun _ hz => (hE hz).2
  have hzeroBoundary := potentialZeroAtArtificialBoundary hn p hp ν Λ ν₁ A d r τ hr hτ hQ hK
  have hpast := (pasteBelowTop hn p hp ν Λ ν₁ A Ω hzero f ε hε d hE M hjoin
    (fun z hz => (hzeroBoundary z hz).1)).1
  have htop := retainedTopValue hn p hp ν Λ ν₁ A Ω hzero f ε hε d r τ hr hτ hQ hK M hjoin
  have hcontinued := continueAcrossTop p ν Λ ν₁ A Ω hzero d.top M B hpast
    ⟨min M c, fun z _ _ => (hbounds z).1⟩ (fun z _ _ => (hbounds z).2)
    (fun z hz ht => (htop z hz ht).2)
  have hsuper : PParabolic.Coefficient.IsSuperparabolic p A Ω.carrier B := by
    apply superparabolic_congrOn hcontinued
    intro z _
    change (if z.2 ≤ d.top then B z else (M : EReal)) = B z
    by_cases ht : z.2 ≤ d.top
    · exact if_pos ht
    · rw [if_neg ht, hconstant (fun hz => ht hz.2)]
  have hfrontier : IsCompact (frontier Ω.carrier) := by
    rw [Ω.isOpen.frontier_eq]
    exact Ω.isBounded.isCompact_closure.diff Ω.isOpen
  let : CompactSpace (frontier Ω.carrier) := isCompact_iff_compactSpace.mp hfrontier
  have hbound : BddAbove (range (fun ξ : frontier Ω.carrier => |f ξ|)) :=
    (isCompact_range f.continuous.abs).bddAbove
  refine ⟨⟨hsuper.2, ⟨min M c, fun z _ => (hbounds z).1⟩, ?_⟩, ?_⟩
  · intro ξ
    have hfM : f ξ ≤ M :=
      ((le_abs_self _).trans (le_csSup hbound (mem_range_self ξ))).trans hM.le
    refine le_liminf_of_le (h := ?_)
    by_cases hξ : ξ.val ∈ closure Q
    · have hfc : f ξ ≤ c := by
        simpa only [c, add_comm ε] using (sub_lt_iff_lt_add.mp (abs_lt.mp (hclose ξ hξ)).2).le
      exact Eventually.of_forall fun z =>
        (EReal.coe_le_coe_iff.mpr (le_min hfM hfc)).trans (hbounds z).1
    · have hcap {z : Space n × ℝ} (hz : z ∉ closure Q) : B z = (M : EReal) := by
        apply hconstant
        intro hz'
        apply hz
        change z ∈ closure (d.domain.carrier ×ˢ Ioo d.bottom d.top)
        rw [closure_prod_eq, closure_Ioo d.bottom_lt_top.ne]
        exact ⟨subset_closure hz'.1.1, hz'.1.2.le, hz'.2⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hξ)]
        with z hz
      rw [hcap hz]
      exact EReal.coe_le_coe_iff.mpr hfM
  · let u : Space n × ℝ → ℝ := fun z =>
      if hz : z ∈ continuation d.domain d.bottom then V ⟨z, hz⟩ else 0
    have hu (z : continuation d.domain d.bottom) : u z.val = V z := dif_pos z.property
    have hsat : ∀ᶠ z in 𝓝 (0 : Space n × ℝ), ∀ hz : z ∈ continuation d.domain d.bottom,
        d.height - a ≤ V ⟨z, hz⟩ :=
      (eventually_comap.mp hV).mono fun z hz hy => hz ⟨z, hy⟩ rfl
    have hreflect := (reflectSaturatedPotential hn p hp ν Λ ν₁ A Ω hzero d hE u hu a hsat).2.2.2
    have hQzero : (0 : Space n × ℝ) ∈ Q := by
      change (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder
      rw [hQ]
      change spatialLength (0 : Space n) < r ∧ -τ < 0 ∧ 0 < τ
      refine ⟨?_, neg_lt_zero.mpr hτ, hτ⟩
      rw [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_zero, norm_zero]
      exact hr
    filter_upwards [hreflect.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds ((isOpen_cylinder _).mem_nhds hQzero), eventually_mem_nhdsWithin]
      with z hsmall hzQ hzΩ
    have hzV := cylinder_subset_continuation _ hzQ
    have hle := hsmall ⟨hzΩ, hzQ⟩
    rw [hu ⟨z, hzV⟩] at hle
    rw [hbranch hzV hzQ.2.2.le]
    exact EReal.coe_le_coe_iff.mpr ((min_le_right _ _).trans (by
      rw [add_sub_assoc]
      exact add_le_add_right hle c))

/-- Negating the upper barrier for the opposite datum gives a lower competitor at the same reciprocal. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_lowerPerronCompetitor
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier) (f : C(frontier Ω.carrier, ℝ))
    (ε : ℝ) (hε : 0 < ε) (w : IntrinsicConstants) (hrec : ReceptionAt p A w)
    (k : ℕ) (hk : 0 < k) (hkε : 1 / (k : ℝ) < ε)
    (hdiv : DivergesWienerSeries (PParabolic.Coefficient.intrinsicWienerTerm
      hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos
      (1 / (k : ℝ)) (by positivity))) :
    ∃ v : Space n × ℝ → EReal, v ∈ PParabolic.Coefficient.lowerPerronClass p A Ω f ∧
      ∀ᶠ z in 𝓝[Ω.carrier] (0 : Space n × ℝ), (f ⟨0,hzero⟩ - ε - 1 / (k : ℝ) : ℝ) ≤ v z := by
  obtain ⟨_, _, r, τ, M, H₀, hr, hτ, _, hclose, hM, _, hjoin⟩ :=
    exists_barrierData Ω hzero (-f) ε hε
  -- Enlarge the preparation height to accommodate the supplied reciprocal.
  let H := max H₀ (1 / (k : ℝ) + 1)
  have hH₀ : H₀ ≤ H := le_max_left _ _
  have hH : 1 / (k : ℝ) < H :=
    (lt_add_one _).trans_le (le_max_right H₀ _)
  have hjoin' : M < (-f) ⟨0,hzero⟩ + ε + H := by linarith only [hjoin, hH₀]
  obtain ⟨d, hQ, hheight, hE, hV⟩ :=
    exists_sufficiencyPotential hn p hp ν Λ ν₁ A Ω hzero (-f) ε hε w hrec k hk
      r τ M H hr hτ ⟨hkε, hclose, hM, hH, hjoin'⟩ hdiv
  rw [← hheight] at hV hjoin'
  have hclose' (ξ : frontier Ω.carrier)
      (hξ : ξ.val ∈ closure (cylinder d.toReferenceCylinder)) :
      |(-f) ξ - (-f) ⟨0,hzero⟩| < ε :=
    hclose ξ (hQ ▸ hξ)
  obtain ⟨hupper, hnear⟩ :=
    pastePerronCompetitor hn p hp ν Λ ν₁ A Ω hzero (-f) ε hε d (1 / (k : ℝ)) M
      (by positivity) hkε hclose' hM hV r τ hr hτ hQ hE hjoin'
  let u := upperBarrier d ((-f) ⟨0,hzero⟩ + ε) M
    (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d)
  change u ∈ PParabolic.Coefficient.upperPerronClass p A Ω (-f) at hupper
  refine ⟨fun z => -u z, ?_, ?_⟩
  · rcases hupper with ⟨hu, ⟨c, hc⟩, hb⟩
    refine ⟨?_, ⟨-c, ?_⟩, ?_⟩
    · change IsSuperparabolic p A Ω.carrier (fun z => - -u z)
      simpa only [neg_neg] using hu
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ξ
      change limsup (-u) (𝓝[Ω.carrier] ξ.val) ≤ (f ξ : EReal)
      rw [EReal.limsup_neg]
      simpa only [ContinuousMap.neg_apply, EReal.coe_neg, neg_neg] using
        EReal.neg_le_neg_iff.mpr (hb ξ)
  · filter_upwards [hnear] with z hz
    have hvalue : -((-f) ⟨0,hzero⟩ + ε + 1 / (k : ℝ)) =
        f ⟨0,hzero⟩ - ε - 1 / (k : ℝ) := by
      simp only [ContinuousMap.neg_apply]
      ring
    simpa only [← EReal.coe_neg, hvalue] using EReal.neg_le_neg_iff.mpr hz

set_option linter.unusedVariables false in
/-- Nearby lower and upper competitors bound both Perron envelopes near the origin. -/
theorem _root_.PParabolic.Coefficient.Internal.squeezePerronEnvelopes
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier) (f : C(frontier Ω.carrier, ℝ))
    (ε : ℝ) (hε : 0 < ε) (a : ℝ) (haε : a < ε) (u v : Space n × ℝ → EReal)
    (hu : u ∈ PParabolic.Coefficient.upperPerronClass p A Ω f)
    (hv : v ∈ PParabolic.Coefficient.lowerPerronClass p A Ω f)
    (hu0 : ∀ᶠ z in 𝓝[Ω.carrier] (0 : Space n × ℝ), u z ≤ (f ⟨0,hzero⟩ + ε + a : ℝ))
    (hv0 : ∀ᶠ z in 𝓝[Ω.carrier] (0 : Space n × ℝ), (f ⟨0,hzero⟩ - ε - a : ℝ) ≤ v z) :
    ∀ᶠ z : Ω.carrier in Filter.comap Subtype.val (𝓝[Ω.carrier] (0 : Space n × ℝ)),
      (f ⟨0,hzero⟩ - ε - a : ℝ) ≤ PParabolic.Coefficient.lowerPerronEnvelope p A Ω f z ∧
        PParabolic.Coefficient.lowerPerronEnvelope p A Ω f z ≤
          PParabolic.Coefficient.upperPerronEnvelope p A Ω f z ∧
        PParabolic.Coefficient.upperPerronEnvelope p A Ω f z ≤ (f ⟨0,hzero⟩ + ε + a : ℝ) := by
  filter_upwards [(hv0.and hu0).comap (Subtype.val : Ω.carrier → Space n × ℝ)] with z hz
  have hlower : v z.val ≤ PParabolic.Coefficient.lowerPerronEnvelope p A Ω f z :=
    le_iSup (fun w : PParabolic.Coefficient.lowerPerronClass p A Ω f => w.val z.val) ⟨v, hv⟩
  have hupper : PParabolic.Coefficient.upperPerronEnvelope p A Ω f z ≤ u z.val :=
    iInf_le (fun w : PParabolic.Coefficient.upperPerronClass p A Ω f => w.val z.val) ⟨u, hu⟩
  exact ⟨hz.1.trans hlower, Internal.perronOrderWiener hn p hp ν Λ ν₁ A Ω f z,
    hupper.trans hz.2⟩

/-- Divergence at every positive reciprocal gives both Perron limits and regularity at zero. -/
theorem _root_.PParabolic.Coefficient.Internal.regularityOfReciprocalDivergence
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
    (w : IntrinsicConstants) (hrec : ReceptionAt p A w)
    (hdiv : ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries (PParabolic.Coefficient.intrinsicWienerTerm
      hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos
      (1 / (k : ℝ)) (by positivity))) :
    (∀ f : C(frontier Ω.carrier, ℝ),
      Tendsto (PParabolic.Coefficient.upperPerronEnvelope p A Ω f)
        (Filter.comap Subtype.val (𝓝[Ω.carrier] (0 : Space n × ℝ))) (𝓝 (f ⟨0,hzero⟩ : EReal)) ∧
      Tendsto (PParabolic.Coefficient.lowerPerronEnvelope p A Ω f)
        (Filter.comap Subtype.val (𝓝[Ω.carrier] (0 : Space n × ℝ))) (𝓝 (f ⟨0,hzero⟩ : EReal))) ∧
    PParabolic.Coefficient.IsRegularBoundaryPoint p A Ω ⟨0,hzero⟩ := by
  refine (fun hlimits => ⟨hlimits, fun f => (hlimits f).1⟩) ?_
  intro f
  let f₀ := f ⟨0, hzero⟩
  let F : Filter Ω.carrier := Filter.comap Subtype.val (𝓝[Ω.carrier] (0 : Space n × ℝ))
  let upper := PParabolic.Coefficient.upperPerronEnvelope p A Ω f
  let lower := PParabolic.Coefficient.lowerPerronEnvelope p A Ω f
  change Tendsto upper F (𝓝 (f₀ : EReal)) ∧ Tendsto lower F (𝓝 (f₀ : EReal))
  have hinterval (b : EReal × EReal) (hb : b.1 < (f₀ : EReal) ∧ (f₀ : EReal) < b.2) :
      ∀ᶠ z in F, upper z ∈ Ioo b.1 b.2 ∧ lower z ∈ Ioo b.1 b.2 := by
    obtain ⟨l, hbl, hlf⟩ := EReal.exists_between_coe_real hb.1
    obtain ⟨r, hfr, hrb⟩ := EReal.exists_between_coe_real hb.2
    have hl := EReal.coe_lt_coe_iff.mp hlf
    have hr := EReal.coe_lt_coe_iff.mp hfr
    let ε := min (f₀ - l) (r - f₀) / 4
    have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)) (by norm_num)
    obtain ⟨k, hk, ρ, τ, M, H, hρ, hτ, hchosen⟩ := exists_barrierData Ω hzero f ε hε
    have hkε := hchosen.1
    have hdivk := hdiv k hk
    obtain ⟨d, hQ, hheight, hE, hsat⟩ :=
      exists_sufficiencyPotential hn p hp ν Λ ν₁ A Ω hzero f ε hε w hrec k hk
        ρ τ M H hρ hτ hchosen hdivk
    have hjoin := hchosen.2.2.2.2
    rw [← hheight] at hsat hjoin
    have hclose (ξ : frontier Ω.carrier)
        (hξ : ξ.val ∈ closure (cylinder d.toReferenceCylinder)) :
        |f ξ - f ⟨0,hzero⟩| < ε :=
      hchosen.2.1 ξ (hQ ▸ hξ)
    obtain ⟨hu, hu0⟩ :=
      pastePerronCompetitor hn p hp ν Λ ν₁ A Ω hzero f ε hε d (1 / (k : ℝ)) M
        (by positivity) hkε hclose hchosen.2.2.1 hsat ρ τ hρ hτ hQ hE hjoin
    obtain ⟨v, hv, hv0⟩ :=
      exists_lowerPerronCompetitor hn p hp ν Λ ν₁ A Ω hzero f ε hε w hrec k hk hkε hdivk
    have hsqueeze := squeezePerronEnvelopes hn p hp ν Λ ν₁ A Ω hzero f ε hε
      (1 / (k : ℝ)) hkε _ v hu hv hu0 hv0
    have hεl : ε ≤ (f₀ - l) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hεr : ε ≤ (r - f₀) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hleft : l < f₀ - ε - 1 / (k : ℝ) := by linarith only [hεl, hε, hkε]
    have hright : f₀ + ε + 1 / (k : ℝ) < r := by linarith only [hεr, hε, hkε]
    filter_upwards [hsqueeze] with z hz
    have hlo : b.1 < lower z := (hbl.trans (EReal.coe_lt_coe_iff.mpr hleft)).trans_le hz.1
    have hup : upper z < b.2 := hz.2.2.trans_lt ((EReal.coe_lt_coe_iff.mpr hright).trans hrb)
    exact ⟨⟨hlo.trans_le hz.2.1, hup⟩, ⟨hlo, hz.2.1.trans_lt hup⟩⟩
  have hbasis := nhds_basis_Ioo' ⟨⊥, EReal.bot_lt_coe f₀⟩ ⟨⊤, EReal.coe_lt_top f₀⟩
  exact ⟨hbasis.tendsto_right_iff.mpr (fun b hb => (hinterval b hb).mono (fun _ hz => hz.1)),
    hbasis.tendsto_right_iff.mpr (fun b hb => (hinterval b hb).mono (fun _ hz => hz.2))⟩

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open PParabolic.Coefficient.Internal
  (IntrinsicConstants ReceptionAt regularityOfReciprocalDivergence)

variable {n : ℕ}

/-- Divergence at every positive reciprocal height implies regularity at the origin. -/
theorem coefficientSufficiency (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (w : IntrinsicConstants) (hrec : ReceptionAt p A w)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries (intrinsicWienerTerm
      hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos
      (1 / (k : ℝ)) (by positivity))) → Coefficient.IsRegularBoundaryPoint p A Θ ⟨0,hzero⟩ := by
  intro hdiv
  exact (regularityOfReciprocalDivergence hn p hp ν Λ ν₁ A Θ hzero w hrec hdiv).2

end PParabolic.Coefficient.Internal
