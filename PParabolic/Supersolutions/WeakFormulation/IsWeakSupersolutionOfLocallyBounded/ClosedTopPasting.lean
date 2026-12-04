/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.Comparison.ClosedTopPasting
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import Mathlib.Topology.Piecewise

/-! Continuity and boundary control for closed-top pasting on the selected local box.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

private theorem min_top_paste_eq_neg_max {n : ℕ} (lo hi : PParabolic.Space n)
    (s T : ℝ) (v q : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s T v q z =
      -PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T (fun y => -v y) (fun y => -q y) z := by
  classical
  by_cases hz : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc s T
  · simp only [PParabolic.Supersolutions.Comparison.minClosedTopPaste, PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hz]
    rw [max_neg_neg, neg_neg]
  · simp only [PParabolic.Supersolutions.Comparison.minClosedTopPaste, PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_neg hz, neg_neg]

private theorem max_top_paste_global_continuous {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a s T : ℝ)
    (lo hi : PParabolic.Space n)
    (hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a T))
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T))
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T,
      q z ≤ v z) :
    ContinuousOn (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T v q) (closure D ×ˢ Icc a T) := by
  classical
  by_cases hsa : s = a
  · subst s
    have hgeom :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_box_max_paste_geometry
        D hD a T lo hi hsub v q hvC hqC hbd
    change ContinuousOn (fun z =>
      @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a T)
        (Classical.propDecidable _) (max (v z) (q z)) (v z)) (closure D ×ˢ Icc a T)
    exact hgeom.1
  ·
    let E := PParabolic.Analysis.Comparison.spatialBox lo hi
    let C := closure D ×ˢ Icc a T
    let S := E ×ˢ Ioi s
    have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
    have hS : IsOpen S := hE.prod isOpen_Ioi
    have hcl : closure S = closure E ×ˢ Ici s := by
      rw [closure_prod_eq, closure_Ioi]
    have hleft : ContinuousOn (fun z => max (v z) (q z)) (C ∩ closure S) := by
      apply (hvC.mono inter_subset_left).sup'
      apply hqC.mono
      intro z hz
      refine ⟨(hcl ▸ hz.2).1, ?_⟩
      exact ⟨(hcl ▸ hz.2).2, hz.1.2.2⟩
    have hinterface : ∀ z ∈ C ∩ frontier S, max (v z) (q z) = v z := by
      intro z hz
      have hzc : z ∈ closure E ×ˢ Ici s := hcl ▸ frontier_subset_closure hz.2
      have hznot : z ∉ S := by
        rw [hS.frontier_eq] at hz
        exact hz.2.2
      apply max_eq_left
      by_cases hx : z.1 ∈ E
      · have ht : z.2 = s := by
          have hh : ¬s < z.2 := fun hh => hznot ⟨hx, hh⟩
          exact le_antisymm (le_of_not_gt hh) hzc.2
        apply hbd
        exact Or.inl ⟨hzc.1, ht⟩
      · have htime : z.2 ∈ Icc s T := ⟨hzc.2, hz.1.2.2⟩
        apply hbd
        apply Or.inr
        exact ⟨by rw [hE.frontier_eq]; exact ⟨hzc.1, hx⟩, htime⟩
    letI : DecidablePred (fun z : PParabolic.Space n × ℝ => z ∈ S) :=
      fun z => Classical.propDecidable _
    have hcont : ContinuousOn
        (fun z => @ite ℝ (z ∈ S) (Classical.propDecidable _) (max (v z) (q z)) (v z)) C :=
      hleft.if hinterface (hvC.mono inter_subset_left)
    have hresult : ContinuousOn (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T v q) C := by
      refine hcont.congr ?_
      intro z hz
      change @ite ℝ (z.1 ∈ E ∧ z.2 ∈ Ioc s T) (Classical.propDecidable _)
          (max (v z) (q z)) (v z) =
        @ite ℝ (z ∈ S) (Classical.propDecidable _) (max (v z) (q z)) (v z)
      have he : (z.1 ∈ E ∧ z.2 ∈ Ioc s T) ↔ z ∈ S := by
        constructor
        · rintro ⟨hx, ht⟩
          exact ⟨hx, ht.1⟩
        · rintro ⟨hx, ht⟩
          exact ⟨hx, ht, hz.2.2⟩
      by_cases hs : z ∈ S
      · have ha : z.1 ∈ E ∧ z.2 ∈ Ioc s T := he.mpr hs
        simp only [if_pos hs, if_pos ha]
      · have ha : ¬(z.1 ∈ E ∧ z.2 ∈ Ioc s T) := fun h => hs (he.mp h)
        simp only [if_neg hs, if_neg ha]
    exact hresult

private theorem max_top_paste_local_continuous {n : ℕ}
    (D : Set (PParabolic.Space n)) (lo hi : PParabolic.Space n) (a s T : ℝ)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a T))
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T))
    (O : Set (PParabolic.Space n × ℝ)) (_hO : IsOpen O)
    (hOsub : O ⊆ D ×ˢ Ioo a T)
    (hbd : ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T →
      q z ≤ v z) :
    ContinuousOn (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T v q) O := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let S := E ×ˢ Ioi s
  have hOclose : O ⊆ closure D ×ˢ Icc a T := by
    intro z hz
    refine ⟨subset_closure (hOsub hz).1, ?_⟩
    exact ⟨le_of_lt (hOsub hz).2.1, (hOsub hz).2.2.le⟩
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hS : IsOpen S := hE.prod isOpen_Ioi
  have hcl : closure S = closure E ×ˢ Ici s := by
    rw [closure_prod_eq, closure_Ioi]
  have hleft : ContinuousOn (fun z => max (v z) (q z)) (O ∩ closure S) := by
    apply (hvC.mono (inter_subset_left.trans hOclose)).sup'
    apply hqC.mono
    intro z hz
    refine ⟨(hcl ▸ hz.2).1, ?_⟩
    exact ⟨(hcl ▸ hz.2).2, (hOsub hz.1).2.2.le⟩
  have hinterface : ∀ z ∈ O ∩ frontier S, max (v z) (q z) = v z := by
    intro z hz
    have hzc : z ∈ closure E ×ˢ Ici s := hcl ▸ frontier_subset_closure hz.2
    have hznot : z ∉ S := by
      rw [hS.frontier_eq] at hz
      exact hz.2.2
    apply max_eq_left
    by_cases hx : z.1 ∈ E
    · have ht : z.2 = s := by
        have hh : ¬s < z.2 := fun hh => hznot ⟨hx, hh⟩
        exact le_antisymm (le_of_not_gt hh) hzc.2
      apply hbd z hz.1
      exact Or.inl ⟨hzc.1, ht⟩
    · have htime : z.2 ∈ Icc s T := ⟨hzc.2, (hOsub hz.1).2.2.le⟩
      apply hbd z hz.1
      apply Or.inr
      exact ⟨by rw [hE.frontier_eq]; exact ⟨hzc.1, hx⟩, htime⟩
  letI : DecidablePred (fun z : PParabolic.Space n × ℝ => z ∈ S) :=
    fun z => Classical.propDecidable _
  have hcont : ContinuousOn
      (fun z => @ite ℝ (z ∈ S) (Classical.propDecidable _) (max (v z) (q z)) (v z)) O :=
    hleft.if hinterface (hvC.mono (inter_subset_left.trans hOclose))
  refine hcont.congr ?_
  intro z hz
  change @ite ℝ (z.1 ∈ E ∧ z.2 ∈ Ioc s T) (Classical.propDecidable _)
      (max (v z) (q z)) (v z) =
    @ite ℝ (z ∈ S) (Classical.propDecidable _) (max (v z) (q z)) (v z)
  have he : (z.1 ∈ E ∧ z.2 ∈ Ioc s T) ↔ z ∈ S := by
    constructor
    · rintro ⟨hx, ht⟩
      exact ⟨hx, ht.1⟩
    · rintro ⟨hx, ht⟩
      exact ⟨hx, ht, (hOsub hz).2.2.le⟩
  by_cases hs : z ∈ S
  · have ha : z.1 ∈ E ∧ z.2 ∈ Ioc s T := he.mpr hs
    simp only [if_pos hs, if_pos ha]
  · have ha : ¬(z.1 ∈ E ∧ z.2 ∈ Ioc s T) := fun h => hs (he.mp h)
    simp only [if_neg hs, if_neg ha]

private theorem min_top_paste_global_continuous {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a s T : ℝ)
    (lo hi : PParabolic.Space n)
    (hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a T))
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T))
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T,
      v z ≤ q z) :
    ContinuousOn (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s T v q) (closure D ×ˢ Icc a T) := by
  have hneg := max_top_paste_global_continuous D hD a s T lo hi hsub
    (fun z => -v z) (fun z => -q z) hvC.neg hqC.neg (by
      intro z hz
      exact neg_le_neg (hbd z hz))
  have hEq : ∀ z,
      PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s T v q z =
        -PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T (fun y => -v y) (fun y => -q y) z :=
    fun z => min_top_paste_eq_neg_max lo hi s T v q z
  exact hneg.neg.congr (fun z _ => hEq z)

private theorem min_top_paste_local_continuous {n : ℕ}
    (D : Set (PParabolic.Space n)) (lo hi : PParabolic.Space n) (a s T : ℝ)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a T))
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T))
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (hOsub : O ⊆ D ×ˢ Ioo a T)
    (hbd : ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T →
      v z ≤ q z) :
    ContinuousOn (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s T v q) O := by
  have hneg := max_top_paste_local_continuous D lo hi a s T
    (fun z => -v z) (fun z => -q z) hvC.neg hqC.neg O hO hOsub (by
      intro z hzO hzbd
      exact neg_le_neg (hbd z hzO hzbd))
  have hEq : ∀ z,
      PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s T v q z =
        -PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T (fun y => -v y) (fun y => -q y) z :=
    fun z => min_top_paste_eq_neg_max lo hi s T v q z
  exact hneg.neg.congr (fun z _ => hEq z)

/-- for the
fixed working frame, define one literal maximum and minimum paste through
the common top. the theorem gives closed-cylinder continuity from bottom and
lateral domination, the active/unchanged and face formulas, and local
continuity on any open subregion using only the interface condition where it
meets that subregion. The general time condition `bottom ≤ s < T` includes both
strictly internal replacements and a replacement sharing the working bottom;
the minimum assertions follow by negating the maximum argument.-/
theorem closed_top_paste_continuous_and_bounds {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (lo hi : PParabolic.Space n) (s : ℝ)
    (hspace : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
    (hbottom : B.bottomTime ≤ s) (_htop : s < B.topTime)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
        Icc B.bottomTime B.topTime))
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s B.topTime)) :
    ((∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime,
        q y ≤ v y) →
      ContinuousOn (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q)
        (closure (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
          Icc B.bottomTime B.topTime)) ∧
    ((∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime,
        v y ≤ q y) →
      ContinuousOn (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v q)
        (closure (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
          Icc B.bottomTime B.topTime)) ∧
    (∀ y, PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q y =
      @ite ℝ (y.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ y.2 ∈ Ioc s B.topTime)
        (Classical.propDecidable _) (max (v y) (q y)) (v y)) ∧
    (∀ y, PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v q y =
      @ite ℝ (y.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ y.2 ∈ Ioc s B.topTime)
        (Classical.propDecidable _) (min (v y) (q y)) (v y)) ∧
    (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime,
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q y = v y) ∧
    (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime,
      PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v q y = v y) ∧
    (∀ y ∈ (closure (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
        {B.bottomTime}) ∪ (frontier (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
          Icc B.bottomTime B.topTime),
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q y = v y) ∧
    (∀ y ∈ (closure (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
        {B.bottomTime}) ∪ (frontier (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
          Icc B.bottomTime B.topTime),
      PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v q y = v y) ∧
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O →
      O ⊆ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
        Ioo B.bottomTime B.topTime →
      (∀ y ∈ O, y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
        q y ≤ v y) →
      ContinuousOn (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q) O) ∧
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O →
      O ⊆ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
        Ioo B.bottomTime B.topTime →
      (∀ y ∈ O, y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
        v y ≤ q y) →
      ContinuousOn (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v q) O) := by
  classical
  let D := PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen
    B.outerLo B.outerHi
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbd
    exact max_top_paste_global_continuous D hD B.bottomTime s B.topTime lo hi
      hspace v q hvC hqC hbd
  · intro hbd
    exact min_top_paste_global_continuous D hD B.bottomTime s B.topTime lo hi
      hspace v q hvC hqC hbd
  · intro y
    rfl
  · intro y
    rfl
  · intro y hy
    have hnot : ¬(y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) := by
      intro h
      change y ∈ (closure E ×ˢ {s}) ∪ (frontier E ×ˢ Icc s B.topTime) at hy
      rcases hy with hy | hy
      · have ht : y.2 = s := hy.2
        rw [ht] at h
        exact (not_lt_of_ge le_rfl) h.2.1
      · have hyE : y.1 ∉ E := by
          rw [hE.frontier_eq] at hy
          exact hy.1.2
        exact hyE h.1
    change @ite ℝ (y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) (Classical.propDecidable _)
      (max (v y) (q y)) (v y) = v y
    rw [if_neg hnot]
  · intro y hy
    have hnot : ¬(y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) := by
      intro h
      change y ∈ (closure E ×ˢ {s}) ∪ (frontier E ×ˢ Icc s B.topTime) at hy
      rcases hy with hy | hy
      · have ht : y.2 = s := hy.2
        rw [ht] at h
        exact (not_lt_of_ge le_rfl) h.2.1
      · have hyE : y.1 ∉ E := by
          rw [hE.frontier_eq] at hy
          exact hy.1.2
        exact hyE h.1
    change @ite ℝ (y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) (Classical.propDecidable _)
      (min (v y) (q y)) (v y) = v y
    rw [if_neg hnot]
  · intro y hy
    have hnot : ¬(y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) := by
      intro h
      change y ∈ (closure D ×ˢ {B.bottomTime}) ∪ (frontier D ×ˢ Icc B.bottomTime B.topTime) at hy
      rcases hy with hy | hy
      · have ht : y.2 = B.bottomTime := hy.2
        rw [ht] at h
        exact (not_lt_of_ge hbottom) h.2.1
      · have hyD : y.1 ∉ D := by
          rw [hD.frontier_eq] at hy
          exact hy.1.2
        exact hyD (hspace h.1)
    change @ite ℝ (y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) (Classical.propDecidable _)
      (max (v y) (q y)) (v y) = v y
    rw [if_neg hnot]
  · intro y hy
    have hnot : ¬(y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) := by
      intro h
      change y ∈ (closure D ×ˢ {B.bottomTime}) ∪ (frontier D ×ˢ Icc B.bottomTime B.topTime) at hy
      rcases hy with hy | hy
      · have ht : y.2 = B.bottomTime := hy.2
        rw [ht] at h
        exact (not_lt_of_ge hbottom) h.2.1
      · have hyD : y.1 ∉ D := by
          rw [hD.frontier_eq] at hy
          exact hy.1.2
        exact hyD (hspace h.1)
    change @ite ℝ (y.1 ∈ E ∧ y.2 ∈ Ioc s B.topTime) (Classical.propDecidable _)
      (min (v y) (q y)) (v y) = v y
    rw [if_neg hnot]
  · intro O hO hOsub hbd
    exact max_top_paste_local_continuous D lo hi B.bottomTime s B.topTime
      v q hvC hqC O hO hOsub hbd
  · intro O hO hOsub hbd
    exact min_top_paste_local_continuous D lo hi B.bottomTime s B.topTime
      v q hvC hqC O hO hOsub hbd


end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

end
