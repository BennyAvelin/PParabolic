/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Analysis.Geometry.DyadicCellIndices
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicCells
public import PParabolic.Supersolutions.Classes
import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic comparison estimates for the locally bounded supersolution proof.-/

public section
noncomputable section

open Set
open Filter MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

private theorem weakSolution_signs {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSubsolution p U u ∧ PParabolic.IsWeakSupersolution p U u := by
  rcases hu.2 with ⟨G, hG, hEq⟩
  refine ⟨⟨hu.1, G, hG, ?_⟩, ⟨hu.1, G, hG, ?_⟩⟩
  · intro φ hφ
    exact le_of_eq (hEq φ)
  · intro φ hφ
    exact ge_of_eq (hEq φ)

private theorem continuous_le_closure {α : Type*} [TopologicalSpace α]
    {s : Set α} {f g : α → ℝ}
    (hf : ContinuousOn f (closure s)) (hg : ContinuousOn g (closure s))
    (hfg : ∀ x ∈ s, f x ≤ g x) {x : α} (hx : x ∈ closure s) :
    f x ≤ g x := by
  let : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hft : Tendsto f (𝓝[s] x) (𝓝 (f x)) :=
    (hf x hx).mono (fun y hy => subset_closure hy)
  have hgt : Tendsto g (𝓝[s] x) (𝓝 (g x)) :=
    (hg x hx).mono (fun y hy => subset_closure hy)
  apply le_of_tendsto_of_tendsto hft hgt
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hfg y hy

private theorem fill_le_input_closed {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hvcont : ContinuousOn v U}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    (k : ℕ) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ outerClosed B) :
    F.fill k y ≤ v y := by
  have hycl : y ∈ closure (outerOpen B) := by
    simpa [outerClosed] using hy
  let : NeBot (𝓝[outerOpen B] y) :=
    mem_closure_iff_nhdsWithin_neBot.mp hycl
  have hfillCont : ContinuousOn (F.fill k) (outerClosed B) :=
    F.continuous k
  have hvCont : ContinuousOn v (outerClosed B) :=
    hvcont.mono B.outerClosed_subset_U
  have hfillT : Tendsto (F.fill k) (𝓝[outerOpen B] y)
      (𝓝 (F.fill k y)) :=
    (hfillCont y hy).mono (fun x hx => subset_closure hx)
  have hvT : Tendsto v (𝓝[outerOpen B] y) (𝓝 (v y)) :=
    (hvCont y hy).mono (fun x hx => subset_closure hx)
  apply le_of_tendsto_of_tendsto hfillT hvT
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxC : x ∈ outerClosed B := subset_closure hx
  have hxt : x.2 < B.topTime := by
    change x.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
      x.2 ∈ Ioo B.bottomTime B.topTime at hx
    exact hx.2.2
  exact F.le_input k x hxC hxt

private theorem test_time_bounds {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z)
    {a b : PParabolic.Space n} {s t : ℝ}
    (hwidth : ∀ i, a i < b i) (hst : s < t)
    (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆
      outerOpen B) :
    B.bottomTime < s ∧ t < B.topTime := by
  let x : PParabolic.Space n := fun i => (a i + b i) / 2
  have hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a b := by
    intro i
    constructor
    · dsimp [x]
      linarith [hwidth i]
    · dsimp [x]
      linarith [hwidth i]
  have hcl := PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst
  have hlow : (x, s) ∈ closure
      (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
    rw [hcl]
    exact ⟨subset_closure hx, ⟨le_rfl, hst.le⟩⟩
  have hhigh : (x, t) ∈ closure
      (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
    rw [hcl]
    exact ⟨subset_closure hx, ⟨hst.le, le_rfl⟩⟩
  have hlow' := hbox hlow
  have hhigh' := hbox hhigh
  change x ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
    s ∈ Ioo B.bottomTime B.topTime at hlow'
  change x ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
    t ∈ Ioo B.bottomTime B.topTime at hhigh'
  exact ⟨hlow'.2.1, hhigh'.2.2⟩

private theorem test_comparator_le_input {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v h : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {p : PParabolic.Exponent}
    (B : LocalBoxFrame U v z)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    {a b : PParabolic.Space n} {s t : ℝ}
    (hwidth : ∀ i, a i < b i) (hst : s < t)
    (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆
      outerOpen B)
    (hc : ContinuousOn h
      (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hvcont : ContinuousOn v U)
    (hpara : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h y : EReal) ≤ (v y : EReal)) :
    ∀ y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t),
      h y ≤ v y := by
  have hboxU : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U := by
    intro y hy
    exact B.outerClosed_subset_U (subset_closure (hbox hy))
  have hinner := hv.2.2.2 a b s t hwidth hst hboxU
    h hc hpara (fun y hy => hbd y hy)
  have hvC : ContinuousOn v
      (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) :=
    hvcont.mono hboxU
  intro y hy
  exact continuous_le_closure hc hvC
    (fun x hx => EReal.coe_le_coe_iff.mp (hinner x hx)) hy

private theorem test_cell_comparison {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v h : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {p : PParabolic.Exponent}
    {hn : 1 ≤ n} {B : LocalBoxFrame U v z}
    {hvcont : ContinuousOn v U}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    {a b : PParabolic.Space n} {s t : ℝ}
    (hwidth : ∀ i, a i < b i) (hst : s < t)
    (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆
      outerOpen B)
    (hc : ContinuousOn h
      (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hpara : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (k : ℕ)
    (hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h y : EReal) ≤ (F.fill k y : EReal))
    (i : PParabolic.Analysis.DyadicCellIndex n k)
    {y : PParabolic.Space n × ℝ}
    (hy : y ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t)
    (hyi : y ∈ dyadicCellOpen B k i) :
    h y ≤ F.fill k y := by
  let E := PParabolic.Analysis.Comparison.spatialBox a b
  let C := dyadicCellDomain B k i
  let D := E ∩ C
  have htimes := test_time_bounds B hwidth hst hbox
  have hDopen : IsOpen D := by
    dsimp [D, E, C, dyadicCellDomain]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b).inter
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen
        (dyadicCellLo B k i)
        (dyadicCellHi B k i))
  have hDbounded : Bornology.IsBounded D := by
    apply (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).isBounded.subset
    intro x hx
    exact subset_closure hx.1
  have hDclosureE : closure D ⊆ closure E :=
    closure_mono (by intro x hx; exact hx.1)
  have hDclosureC : closure D ⊆ closure C :=
    closure_mono (by intro x hx; exact hx.2)
  have htestClosure :
      closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) =
        closure E ×ˢ Icc s t :=
    PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst
  have hDprodTest : closure D ×ˢ Icc s t ⊆
      closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
    rw [htestClosure]
    exact Set.prod_mono hDclosureE Subset.rfl
  have hDprodOuter : closure D ×ˢ Icc s t ⊆ outerClosed B := by
    intro q hq
    exact subset_closure (hbox (hDprodTest hq))
  have hhCont : ContinuousOn h (closure D ×ˢ Icc s t) := hc.mono hDprodTest
  have hfillCont : ContinuousOn (F.fill k) (closure D ×ˢ Icc s t) :=
    (F.continuous k).mono hDprodOuter
  have hQopen : IsOpen (PParabolic.spaceTimeCylinder D s t) := by
    change IsOpen (D ×ˢ Ioo s t)
    exact hDopen.prod isOpen_Ioo
  have hQtest : PParabolic.spaceTimeCylinder D s t ⊆
      PParabolic.Analysis.Comparison.comparisonBox a b s t := by
    intro q hq
    change q.1 ∈ D ∧ q.2 ∈ Ioo s t at hq
    change q.1 ∈ E ∧ q.2 ∈ Ioo s t
    exact ⟨hq.1.1, hq.2⟩
  have hQcell : PParabolic.spaceTimeCylinder D s t ⊆
      dyadicCellOpen B k i := by
    intro q hq
    change q.1 ∈ D ∧ q.2 ∈ Ioo s t at hq
    change q.1 ∈ C ∧ q.2 ∈ Ioo B.bottomTime B.topTime
    exact ⟨hq.1.2,
      ⟨lt_trans htimes.1 hq.2.1, lt_trans hq.2.2 htimes.2⟩⟩
  have htestSol : PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.comparisonBox a b s t) h := hpara.2
  have htestSolRestr : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D s t) h :=
    (PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.1
      p h hQtest htestSol)
  have htestSub := (weakSolution_signs htestSolRestr).1
  have hcellSpec := dyadic_cell_replacement_spec
    hn p B hvcont hv k i
  have hcellSolRestr : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D s t)
      (dyadicCellReplacement hn p B k i) :=
    (PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.1
      p _ hQcell hcellSpec.2.1)
  have hEqAE : F.fill k =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D s t)]
      (dyadicCellReplacement hn p B k i) := by
    apply (MeasureTheory.ae_restrict_iff'
      (show MeasurableSet (PParabolic.spaceTimeCylinder D s t) from hQopen.measurableSet)).2
    filter_upwards with q hq
    exact F.cell_eq k i q (hQcell hq)
  have hfillSol : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D s t) (F.fill k) :=
    (PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.2.2.2.1 p
      (dyadicCellReplacement hn p B k i)
      (F.fill k) hcellSolRestr hEqAE.symm)
  have hfillSuper := (weakSolution_signs hfillSol).2
  have hboundary : ∀ q ∈
      (closure D ×ˢ {s}) ∪ (frontier D ×ˢ Icc s t),
      h q ≤ F.fill k q := by
    intro q hq
    have hq' := hq
    simp only [mem_union, mem_prod, mem_singleton_iff] at hq'
    rcases hq' with ⟨hx, hbottom⟩ | ⟨hx, htime⟩
    · have htestBoundary : q ∈
          PParabolic.Analysis.Comparison.comparisonBoundary a b s t := by
        simp only [PParabolic.Analysis.Comparison.comparisonBoundary, mem_union,
          mem_prod, mem_singleton_iff]
        exact Or.inl ⟨hDclosureE hx, hbottom⟩
      exact EReal.coe_le_coe_iff.mp (hbd q htestBoundary)
    · rcases frontier_inter_subset E C hx with htest | hcell
      · have htestBoundary : q ∈
            PParabolic.Analysis.Comparison.comparisonBoundary a b s t := by
          simp only [PParabolic.Analysis.Comparison.comparisonBoundary, mem_union,
            mem_prod]
          exact Or.inr ⟨htest.1, htime⟩
        exact EReal.coe_le_coe_iff.mp (hbd q htestBoundary)
      · have hqClosure : q ∈
            closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
          rw [htestClosure]
          exact ⟨hDclosureE (frontier_subset_closure hx), htime⟩
        have hface : q ∈ dyadicCellFace B k i := by
          simp only [dyadicCellFace,
            PParabolic.Analysis.Comparison.comparisonBoundary,
            PParabolic.Analysis.Comparison.comparisonBoundary, mem_union,
            mem_prod]
          right
          exact ⟨hcell.2,
            ⟨(le_of_lt htimes.1).trans (Set.mem_Icc.mp htime).1,
              (Set.mem_Icc.mp htime).2.trans (le_of_lt htimes.2)⟩⟩
        have hqv : h q ≤ v q :=
          test_comparator_le_input B hv hwidth hst hbox hc hvcont hpara
            (fun x hx => by
              have hxClosure : x ∈
                  closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
                rw [htestClosure]
                have hx' := hx
                simp only [PParabolic.Analysis.Comparison.comparisonBoundary,
                  mem_union, mem_prod, mem_singleton_iff] at hx'
                rcases hx' with ⟨hxspace, hxtime⟩ | ⟨hxfront, hxtime⟩
                · have hxIcc : x.2 ∈ Icc s t := by
                    rw [hxtime]
                    exact ⟨le_rfl, hst.le⟩
                  exact ⟨hxspace, hxIcc⟩
                · exact ⟨frontier_subset_closure hxfront, hxtime⟩
              have hxOuter := hbox hxClosure
              have hxC : x ∈ outerClosed B := subset_closure hxOuter
              have hxt : x.2 < B.topTime := by
                change x.1 ∈ PParabolic.Analysis.Comparison.spatialBox
                    B.outerLo B.outerHi ∧ x.2 ∈ Ioo B.bottomTime B.topTime at hxOuter
                exact hxOuter.2.2
              have hbdE : (h x : EReal) ≤ (F.fill k x : EReal) := hbd x hx
              have hfillE : (F.fill k x : EReal) ≤ (v x : EReal) :=
                EReal.coe_le_coe_iff.mpr (F.le_input k x hxC hxt)
              exact hbdE.trans hfillE)
            q hqClosure
        have hqvE : (h q : EReal) ≤ (v q : EReal) :=
          EReal.coe_le_coe_iff.mpr hqv
        rw [← F.face_eq k i q hface] at hqvE
        exact EReal.coe_le_coe_iff.mp hqvE
  have horder :=
    PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order
      p D hDopen hDbounded s t hst h (F.fill k) hhCont hfillCont htestSub
      hfillSuper hboundary
  have hy' : (∀ j, a j < y.1 j ∧ y.1 j < b j) ∧ s < y.2 ∧ y.2 < t := by
    simpa [PParabolic.Analysis.Comparison.comparisonBox] using hy
  have hyi' :
      (∀ j, dyadicCellLo B k i j < y.1 j ∧
        y.1 j < dyadicCellHi B k i j) ∧
      B.bottomTime < y.2 ∧ y.2 < B.topTime := by
    simpa [dyadicCellOpen,
      PParabolic.Analysis.Comparison.comparisonBox] using hyi
  have hyD : y.1 ∈ D := by
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox a b ∧
      y.1 ∈ dyadicCellDomain B k i
    exact ⟨hy'.1, hyi'.1⟩
  have hytime : y.2 ∈ Ioo s t := ⟨hy'.2.1, hy'.2.2⟩
  have hyOrder : y ∈ closure D ×ˢ Icc s t := by
    exact ⟨subset_closure hyD, ⟨hytime.1.le, hytime.2.le⟩⟩
  have hout := horder y hyOrder
  exact hout

private theorem grid_eq_input_of_no_active {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    (B : LocalBoxFrame U v z) (k : ℕ)
    {y : PParabolic.Space n × ℝ}
    (hy : y ∈ outerClosed B)
    (hnot : ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
      (⟨y, hy⟩ : {q : PParabolic.Space n × ℝ //
        q ∈ outerClosed B}) ∉
          dyadicCellActive B k i) :
    dyadicGridPaste hn p B k y = v y := by
  classical
  let q : {q : PParabolic.Space n × ℝ //
      q ∈ outerClosed B} := ⟨y, hy⟩
  have hext : ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
      dyadicCellExtension hn p B k i q = v y := by
    intro i
    simp [q, dyadicCellExtension, hnot i]
  have hne := PParabolic.Analysis.dyadic_index_univ_nonempty n k
  have hinf : Finset.univ.inf' hne
      (fun i => dyadicCellExtension hn p B k i q) = v y := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hne
      exact (Finset.inf'_le _ hi).trans (hext i).le
    · apply (Finset.le_inf'_iff hne
        (fun i => dyadicCellExtension hn p B k i q)).2
      intro i hi
      rw [hext i]
  unfold dyadicGridPaste
  rw [dif_pos hy]
  change dyadicGridPasteOn hn p B k q = v y
  unfold dyadicGridPasteOn
  exact hinf

private def parentIndex {n k : ℕ}
    (j : PParabolic.Analysis.DyadicCellIndex n (k + 1)) :
    PParabolic.Analysis.DyadicCellIndex n k :=
  fun d => ⟨(j d).val / 2, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
    have hj := (j d).isLt
    calc
      (j d).val < 2 ^ (k + 1) := hj
      _ = 2 ^ k * 2 := by rw [pow_succ]⟩


private theorem fine_cell_lo_parent_le {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (j : PParabolic.Analysis.DyadicCellIndex n (k + 1)) (d : Fin n) :
    dyadicCellLo B k (parentIndex j) d ≤
      dyadicCellLo B (k + 1) j d := by
  let m := (j d).val
  let q := m / 2
  let D : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hD : 0 < D := by positivity
  have hden : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * D := by
    simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hqNat : q * 2 ≤ m := by
    dsimp [q, m]
    exact Nat.div_mul_le_self _ _
  have hqReal : 2 * (q : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using hqNat)
  have hfrac : (q : ℝ) / D ≤ (m : ℝ) / (2 * D) := by
    calc
      (q : ℝ) / D = (2 * (q : ℝ)) / (2 * D) := by
        field_simp [ne_of_gt hD]
      _ ≤ (m : ℝ) / (2 * D) :=
        (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hD)).2 hqReal
  have hside : 0 ≤ B.outerHi d - B.outerLo d :=
    (sub_pos.mpr (B.outerPositiveWidth d)).le
  have hparent :
      dyadicCellLo B k (parentIndex j) d =
        B.outerLo d + (B.outerHi d - B.outerLo d) * (q : ℝ) / D := by
    simp [dyadicCellLo, parentIndex, D, q, m]
  have hchild :
      dyadicCellLo B (k + 1) j d =
        B.outerLo d + (B.outerHi d - B.outerLo d) * (m : ℝ) / (2 * D) := by
    simp [dyadicCellLo, D, m, hden]
  have hmul := mul_le_mul_of_nonneg_left hfrac hside
  calc
    dyadicCellLo B k (parentIndex j) d =
        B.outerLo d + (B.outerHi d - B.outerLo d) * (q : ℝ) / D := hparent
    _ = B.outerLo d + (B.outerHi d - B.outerLo d) * ((q : ℝ) / D) := by ring
    _ ≤ B.outerLo d + (B.outerHi d - B.outerLo d) * ((m : ℝ) / (2 * D)) :=
      add_le_add_right hmul (B.outerLo d)
    _ = dyadicCellLo B (k + 1) j d := by rw [hchild]; ring

private theorem fine_cell_hi_parent_ge {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (j : PParabolic.Analysis.DyadicCellIndex n (k + 1)) (d : Fin n) :
    dyadicCellHi B (k + 1) j d ≤
      dyadicCellHi B k (parentIndex j) d := by
  let m := (j d).val
  let q := m / 2
  let D : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hD : 0 < D := by positivity
  have hden : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * D := by
    simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hqSuccNat : m + 1 ≤ 2 * (q + 1) := by
    have hq : m / 2 < q + 1 := by dsimp [q]; exact Nat.lt_succ_self _
    have hm : m < (q + 1) * 2 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hq
    exact Nat.succ_le_iff.mpr (by simpa [Nat.mul_comm] using hm)
  have hqSuccReal : (m : ℝ) + 1 ≤ 2 * ((q : ℝ) + 1) := by
    exact_mod_cast hqSuccNat
  have hfrac : ((m : ℝ) + 1) / (2 * D) ≤ ((q : ℝ) + 1) / D := by
    calc
      ((m : ℝ) + 1) / (2 * D) ≤ (2 * ((q : ℝ) + 1)) / (2 * D) :=
        (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hD)).2 hqSuccReal
      _ = ((q : ℝ) + 1) / D := by
        field_simp [ne_of_gt hD]
  have hside : 0 ≤ B.outerHi d - B.outerLo d :=
    (sub_pos.mpr (B.outerPositiveWidth d)).le
  have hparent :
      dyadicCellHi B k (parentIndex j) d =
        B.outerLo d + (B.outerHi d - B.outerLo d) * ((q : ℝ) + 1) / D := by
    simp [dyadicCellHi, parentIndex, D, q, m]
  have hchild :
      dyadicCellHi B (k + 1) j d =
        B.outerLo d + (B.outerHi d - B.outerLo d) * ((m : ℝ) + 1) / (2 * D) := by
    simp [dyadicCellHi, D, m, hden]
  have hmul := mul_le_mul_of_nonneg_left hfrac hside
  calc
    dyadicCellHi B (k + 1) j d =
        B.outerLo d + (B.outerHi d - B.outerLo d) * ((m : ℝ) + 1) / (2 * D) := hchild
    _ = B.outerLo d + (B.outerHi d - B.outerLo d) * (((m : ℝ) + 1) / (2 * D)) := by ring
    _ ≤ B.outerLo d + (B.outerHi d - B.outerLo d) * (((q : ℝ) + 1) / D) :=
      add_le_add_right hmul (B.outerLo d)
    _ = dyadicCellHi B k (parentIndex j) d := by
      rw [hparent]
      ring

private theorem fine_cell_domain_subset_parent {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (j : PParabolic.Analysis.DyadicCellIndex n (k + 1)) :
    dyadicCellDomain B (k + 1) j ⊆
      dyadicCellDomain B k (parentIndex j) := by
  intro x hx
  change ∀ d, dyadicCellLo B (k + 1) j d < x d ∧
    x d < dyadicCellHi B (k + 1) j d at hx
  change ∀ d, dyadicCellLo B k (parentIndex j) d < x d ∧
    x d < dyadicCellHi B k (parentIndex j) d
  intro d
  specialize hx d
  exact ⟨lt_of_le_of_lt (fine_cell_lo_parent_le B k j d) hx.1,
    lt_of_lt_of_le hx.2 (fine_cell_hi_parent_ge B k j d)⟩

private theorem fine_cell_open_subset_parent {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (j : PParabolic.Analysis.DyadicCellIndex n (k + 1)) :
    dyadicCellOpen B (k + 1) j ⊆
      dyadicCellOpen B k (parentIndex j) := by
  intro y hy
  change y.1 ∈ dyadicCellDomain B (k + 1) j ∧
    y.2 ∈ Ioo B.bottomTime B.topTime at hy
  change y.1 ∈ dyadicCellDomain B k (parentIndex j) ∧
    y.2 ∈ Ioo B.bottomTime B.topTime
  exact ⟨fine_cell_domain_subset_parent B k j hy.1, hy.2⟩

private theorem fine_cell_fill_order {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hvcont : ContinuousOn v U}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv) (k : ℕ)
    (j : PParabolic.Analysis.DyadicCellIndex n (k + 1))
    {y : PParabolic.Space n × ℝ}
    (hy : y ∈ dyadicCellOpen B (k + 1) j) :
    F.fill k y ≤ F.fill (k + 1) y := by
  let i := parentIndex j
  let D := dyadicCellDomain B (k + 1) j
  let C := dyadicCellOpen B (k + 1) j
  let R := dyadicCellReplacement hn p B (k + 1) j
  let Q := dyadicCellReplacement hn p B k i
  have hwidth : ∀ d, dyadicCellLo B (k + 1) j d <
      dyadicCellHi B (k + 1) j d :=
    dyadic_cell_width_pos B (k + 1) j
  have hDopen : IsOpen D := by
    dsimp [D, dyadicCellDomain]
    exact PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hDbounded : Bornology.IsBounded D := by
    apply (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact
      (dyadicCellLo B (k + 1) j)
      (dyadicCellHi B (k + 1) j)).isBounded.subset
    intro x hx
    exact subset_closure hx
  have hQopen : IsOpen (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime) := by
    change IsOpen (D ×ˢ Ioo B.bottomTime B.topTime)
    exact hDopen.prod isOpen_Ioo
  have hparentChild : PParabolic.spaceTimeCylinder D B.bottomTime B.topTime ⊆
      dyadicCellOpen B k i := by
    intro q hq
    change q.1 ∈ D ∧ q.2 ∈ Ioo B.bottomTime B.topTime at hq
    change q.1 ∈ dyadicCellDomain B k i ∧
      q.2 ∈ Ioo B.bottomTime B.topTime
    exact ⟨fine_cell_domain_subset_parent B k j hq.1, hq.2⟩
  have hparentSpec := dyadic_cell_replacement_spec
    hn p B hvcont hv k i
  have hchildSpec := dyadic_cell_replacement_spec
    hn p B hvcont hv (k + 1) j
  have hparentSol : PParabolic.IsWeakSolution p
      (dyadicCellOpen B k i) Q := by
    simpa [Q] using hparentSpec.2.1
  have hchildSol : PParabolic.IsWeakSolution p C R := by
    simpa [C, R] using hchildSpec.2.1
  have hparentSolRestr : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime) Q :=
    PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.1
      p Q hparentChild hparentSol
  have hparentEq : F.fill k =ᵐ[volume.restrict
      (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime)] Q := by
    apply (MeasureTheory.ae_restrict_iff'
      (show MeasurableSet (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime) from
        hQopen.measurableSet)).2
    filter_upwards with q hq
    exact F.cell_eq k i q (fine_cell_open_subset_parent B k j hq)
  have hchildEq : F.fill (k + 1) =ᵐ[volume.restrict
      (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime)] R := by
    apply (MeasureTheory.ae_restrict_iff'
      (show MeasurableSet (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime) from
        hQopen.measurableSet)).2
    filter_upwards with q hq
    exact F.cell_eq (k + 1) j q hq
  have holdSol : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime) (F.fill k) :=
    PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.2.2.2.1
      p Q (F.fill k) hparentSolRestr hparentEq.symm
  have hnewSol : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D B.bottomTime B.topTime) (F.fill (k + 1)) :=
    PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.2.2.2.1
      p R (F.fill (k + 1)) hchildSol hchildEq.symm
  have holdSub := (weakSolution_signs holdSol).1
  have hnewSuper := (weakSolution_signs hnewSol).2
  have hprodOuter : closure D ×ˢ Icc B.bottomTime B.topTime ⊆
      outerClosed B := by
    intro q hq
    have hqCell : q ∈ dyadicCellClosed B (k + 1) j := by
      rw [dyadicCellClosed,
        PParabolic.Dirichlet.Comparison.closedComparisonBox]
      exact hq
    exact dyadic_cell_closed_subset_outer B (k + 1) j hqCell
  have holdCont : ContinuousOn (F.fill k) (closure D ×ˢ Icc B.bottomTime B.topTime) :=
    (F.continuous k).mono hprodOuter
  have hnewCont : ContinuousOn (F.fill (k + 1))
      (closure D ×ˢ Icc B.bottomTime B.topTime) :=
    (F.continuous (k + 1)).mono hprodOuter
  have hboundary : ∀ q ∈ (closure D ×ˢ {B.bottomTime}) ∪
      (frontier D ×ˢ Icc B.bottomTime B.topTime),
      F.fill k q ≤ F.fill (k + 1) q := by
    intro q hq
    have hq' := hq
    simp only [mem_union, mem_prod, mem_singleton_iff] at hq'
    rcases hq' with ⟨hx, htime⟩ | ⟨hx, htime⟩
    · have hchildFace : q ∈ dyadicCellFace B (k + 1) j := by
        simp only [dyadicCellFace,
          PParabolic.Analysis.Comparison.comparisonBoundary,
          PParabolic.Analysis.Comparison.comparisonBoundary, mem_union,
          mem_prod, mem_singleton_iff]
        exact Or.inl ⟨hx, htime⟩
      have hparentX : q.1 ∈ closure
          (dyadicCellDomain B k i) :=
        closure_mono (fine_cell_domain_subset_parent B k j) hx
      have hparentFace : q ∈ dyadicCellFace B k i := by
        simp only [dyadicCellFace,
          PParabolic.Analysis.Comparison.comparisonBoundary,
          PParabolic.Analysis.Comparison.comparisonBoundary, mem_union,
          mem_prod, mem_singleton_iff]
        exact Or.inl ⟨hparentX, htime⟩
      rw [F.face_eq k i q hparentFace, F.face_eq (k + 1) j q hchildFace]
    · have hchildFace : q ∈ dyadicCellFace B (k + 1) j := by
        simp only [dyadicCellFace,
          PParabolic.Analysis.Comparison.comparisonBoundary,
          PParabolic.Analysis.Comparison.comparisonBoundary, mem_union,
          mem_prod]
        exact Or.inr ⟨hx, htime⟩
      have hqCell : q ∈ dyadicCellClosed B (k + 1) j :=
        (dyadic_cell_face_subset_closed B (k + 1) j) hchildFace
      have hqOuter :=
        dyadic_cell_closed_subset_outer B (k + 1) j hqCell
      have hnewEq := F.face_eq (k + 1) j q hchildFace
      have holdLe := fill_le_input_closed (hvcont := hvcont) F k hqOuter
      rw [hnewEq]
      exact holdLe
  have horder :=
    PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order
      p D hDopen hDbounded B.bottomTime B.topTime B.timePositive
      (F.fill k) (F.fill (k + 1)) holdCont hnewCont holdSub hnewSuper hboundary
  have hy' : y.1 ∈ D ∧ y.2 ∈ Ioo B.bottomTime B.topTime := by
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
        (dyadicCellLo B (k + 1) j)
        (dyadicCellHi B (k + 1) j) ∧
      y.2 ∈ Ioo B.bottomTime B.topTime at hy
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
        (dyadicCellLo B (k + 1) j)
        (dyadicCellHi B (k + 1) j) ∧
      y.2 ∈ Ioo B.bottomTime B.topTime
    exact hy
  have hyOrder : y ∈ closure D ×ˢ Icc B.bottomTime B.topTime :=
    ⟨subset_closure hy'.1, hy'.2.1.le, hy'.2.2.le⟩
  exact horder y hyOrder

private theorem dyadic_fill_comparison {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    (B : LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) :
    PParabolic.IsSuperparabolic p (outerOpen B)
      (fun y => ((PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily
        hn p B hvcont hv).fill k y : EReal)) := by
  let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
  have hcastCont : ContinuousOn (fun y => (F.fill k y : EReal))
      (outerClosed B) :=
    continuous_coe_real_ereal.comp_continuousOn (F.continuous k)
  have hopenCont : ContinuousOn (fun y => (F.fill k y : EReal))
      (outerOpen B) :=
    hcastCont.mono subset_closure
  refine ⟨hopenCont.lowerSemicontinuousOn, ?_, ?_, ?_⟩
  · intro y hy
    exact EReal.coe_ne_bot (F.fill k y)
  · intro y hy
    apply subset_closure
    exact ⟨hy, EReal.coe_ne_top (F.fill k y)⟩
  · intro a b s t hwidth hst hbox h hc hpara hbd y hy
    have htimes := test_time_bounds B hwidth hst hbox
    have hbdV : ∀ x ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        (h x : EReal) ≤ (v x : EReal) := by
      intro x hx
      have hxClosure : x ∈
          closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
        have hx' := hx
        simp only [PParabolic.Analysis.Comparison.comparisonBoundary, mem_union,
          mem_prod, mem_singleton_iff] at hx'
        rcases hx' with ⟨hxspace, hxtime⟩ | ⟨hxfront, hxtime⟩
        · have hxIcc : x.2 ∈ Icc s t := by
            rw [hxtime]
            exact ⟨le_rfl, hst.le⟩
          exact ⟨hxspace, hxIcc⟩
        · exact ⟨frontier_subset_closure hxfront, hxtime⟩
      have hxOuter := hbox hxClosure
      have hxClosed : x ∈ outerClosed B := subset_closure hxOuter
      have hxtop : x.2 < B.topTime := by
        change x.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
          x.2 ∈ Ioo B.bottomTime B.topTime at hxOuter
        exact hxOuter.2.2
      have hreal : h x ≤ F.fill k x :=
        EReal.coe_le_coe_iff.mp (hbd x hx)
      have hreal' := hreal.trans (F.le_input k x hxClosed hxtop)
      exact EReal.coe_le_coe_iff.mpr hreal'
    have hleV := test_comparator_le_input B hv hwidth hst hbox hc hvcont
      hpara hbdV
    by_cases hactive : ∃ j : PParabolic.Analysis.DyadicCellIndex n k,
        y ∈ dyadicCellOpen B k j
    · obtain ⟨j, hyj⟩ := hactive
      exact EReal.coe_le_coe_iff.mpr
        (test_cell_comparison (hvcont := hvcont) (hv := hv) F
          hwidth hst hbox hc hpara k hbd j hy hyj)
    · have hyOuter : y ∈ outerOpen B := hbox (subset_closure hy)
      have hyClosed : y ∈ outerClosed B := subset_closure hyOuter
      have hnot : ∀ j : PParabolic.Analysis.DyadicCellIndex n k,
          (⟨y, hyClosed⟩ : {q : PParabolic.Space n × ℝ //
            q ∈ outerClosed B}) ∉
              dyadicCellActive B k j := by
        intro j hj
        have hj' := hj
        change y.1 ∈ dyadicCellDomain B k j ∧
          y.2 ∈ Ioc B.bottomTime B.topTime at hj'
        have ht : y.2 ∈ Ioo B.bottomTime B.topTime := by
          change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox
              B.outerLo B.outerHi ∧ y.2 ∈ Ioo B.bottomTime B.topTime at hyOuter
          exact ⟨hj'.2.1, hyOuter.2.2⟩
        apply hactive
        refine ⟨j, ?_⟩
        change y.1 ∈ dyadicCellDomain B k j ∧
          y.2 ∈ Ioo B.bottomTime B.topTime
        exact ⟨hj'.1, ht⟩
      have hgrid := grid_eq_input_of_no_active (hn := hn) (p := p)
        B k hyClosed hnot
      have hfillEq : F.fill k y = v y := by
        change dyadicGridPaste hn p B k y = v y
        exact hgrid
      change (h y : EReal) ≤ (F.fill k y : EReal)
      rw [hfillEq]
      exact EReal.coe_le_coe_iff.mpr (hleV y (subset_closure hy))

private theorem dyadic_fill_monotonic {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    (B : LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (k : ℕ) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ outerOpen B) :
    (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv).fill k y ≤
      (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv).fill (k + 1) y := by
  let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
  by_cases hactive : ∃ j : PParabolic.Analysis.DyadicCellIndex n (k + 1),
      y ∈ dyadicCellOpen B (k + 1) j
  · obtain ⟨j, hyj⟩ := hactive
    exact fine_cell_fill_order (hvcont := hvcont) F k j hyj
  · have hyOuter := hy
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
      y.2 ∈ Ioo B.bottomTime B.topTime at hyOuter
    have hyClosed : y ∈ outerClosed B := subset_closure hy
    have hnot : ∀ j : PParabolic.Analysis.DyadicCellIndex n (k + 1),
        (⟨y, hyClosed⟩ : {q : PParabolic.Space n × ℝ //
          q ∈ outerClosed B}) ∉
            dyadicCellActive B (k + 1) j := by
      intro j hj
      have hj' := hj
      change y.1 ∈ dyadicCellDomain B (k + 1) j ∧
        y.2 ∈ Ioc B.bottomTime B.topTime at hj'
      have htime : y.2 ∈ Ioo B.bottomTime B.topTime := hyOuter.2
      have hopen : y ∈ dyadicCellOpen B (k + 1) j := by
        change y.1 ∈ dyadicCellDomain B (k + 1) j ∧
          y.2 ∈ Ioo B.bottomTime B.topTime
        exact ⟨hj'.1, htime⟩
      exact hactive ⟨j, hopen⟩
    have hgrid := grid_eq_input_of_no_active (hn := hn) (p := p)
      B (k + 1) hyClosed hnot
    have hfillEq : F.fill (k + 1) y = v y := by
      change dyadicGridPaste hn p B (k + 1) y = v y
      exact hgrid
    have hle : F.fill k y ≤ v y := F.le_input k y hyClosed hyOuter.2.2
    rw [hfillEq]
    exact hle

/-- Each member
of the fixed dyadic fill family is comparison-superparabolic on the working
interior, and the same family is pointwise increasing there.-/
theorem dyadic_fills_superparabolic_and_monotone {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))) :
    let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
    (∀ k, PParabolic.IsSuperparabolic p (outerOpen B)
      (fun y => (F.fill k y : EReal))) ∧
    (∀ k y, y ∈ outerOpen B → F.fill k y ≤ F.fill (k + 1) y) := by
  dsimp only
  let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
  refine ⟨?_, ?_⟩
  · intro k
    exact dyadic_fill_comparison (hn := hn) (p := p)
      B hvcont hv k
  · intro k y hy
    exact dyadic_fill_monotonic (hn := hn) (p := p)
      B hvcont hv k hy

end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

end
