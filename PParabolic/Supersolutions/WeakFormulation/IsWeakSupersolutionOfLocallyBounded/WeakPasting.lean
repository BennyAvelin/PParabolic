/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.Comparison.ClosedTopPasting
import PParabolic.Equation.Weak.DomainLocality
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weak sign preservation for boundary-order and strict-gap pasting.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded



private theorem weakSubsolution_to_with {n : ℕ} (p : PParabolic.Exponent)
    {O : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (h : PParabolic.IsWeakSubsolution p O u) :
    ∃ G, PParabolic.IsWeakSubsolutionWith p O u G := by
  obtain ⟨G, hG, hsign⟩ := h.2
  exact ⟨G, ⟨PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
    h.1.1 hG, hsign⟩⟩

private theorem abs_max_shift_le {M δ a b : ℝ} (_hM : 0 ≤ M) (hδ : 0 < δ)
    (ha : |a| ≤ M) (hb : |b| ≤ M) : |max a (b - δ)| ≤ M + δ := by
  rw [abs_le]
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  constructor
  · calc
      -(M + δ) ≤ -M := by linarith
      _ ≤ a := ha'.1
      _ ≤ max a (b - δ) := le_max_left _ _
  · exact max_le (by linarith) (by linarith)


private theorem exists_open_subcylinder {n : ℕ}
    {W : Set (PParabolic.Space n × ℝ)} (hW : IsOpen W)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ W) :
    ∃ (D : Set (PParabolic.Space n)) (a b : ℝ), IsOpen D ∧ a < b ∧
      z ∈ PParabolic.spaceTimeCylinder D a b ∧
      PParabolic.spaceTimeCylinder D a b ⊆ W := by
  have hzN : W ∈ 𝓝 z := hW.mem_nhds hz
  rw [nhds_prod_eq] at hzN
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hzN
  obtain ⟨D, ⟨hxD, hDopen⟩, hDA⟩ := (nhds_basis_opens z.1).mem_iff.mp hA
  obtain ⟨ab, ⟨ha, hb⟩, hIab⟩ := (nhds_basis_Ioo z.2).mem_iff.mp hB
  refine ⟨D, ab.1, ab.2, hDopen, ha.trans hb, ?_, ?_⟩
  · change z.1 ∈ D ∧ z.2 ∈ Set.Ioo ab.1 ab.2
    exact ⟨hxD, ⟨ha, hb⟩⟩
  · intro y hy
    change y.1 ∈ D ∧ y.2 ∈ Set.Ioo ab.1 ab.2 at hy
    exact hAB ⟨hDA hy.1, hIab hy.2⟩

private structure StrictGapActiveCylinder {n : ℕ}
    (W : Set (PParabolic.Space n × ℝ)) where
  space : Set (PParabolic.Space n)
  lower : ℝ
  upper : ℝ
  space_open : IsOpen space
  time_order : lower < upper
  inside : PParabolic.spaceTimeCylinder space lower upper ⊆ W

private theorem strict_gap_seam_neighborhood {n : ℕ}
    {lo hi : PParabolic.Space n} {s T : ℝ}
    {O : Set (PParabolic.Space n × ℝ)}
    (hE : IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hOtop : ∀ z ∈ O, z.2 < T)
    {v q : PParabolic.Space n × ℝ → ℝ}
    (hvC : ContinuousOn v O)
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T))
    (δ : ℝ) (hδ : 0 < δ)
    (hface : ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T →
      q z ≤ v z)
    (z : PParabolic.Space n × ℝ) (hzO : z ∈ O)
    (hzS : z ∉ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioi s) :
    ∃ N, N ∈ 𝓝 z ∧ ∀ y ∈ N ∩ O,
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T v
        (fun w => q w - δ) y = v y := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let S : Set (PParabolic.Space n × ℝ) := E ×ˢ Ioi s
  let f := PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T v
    (fun w => q w - δ)
  by_cases hzcl : z ∈ closure S
  · have hclS : closure S = closure E ×ˢ Ici s := by
      dsimp [S]
      rw [closure_prod_eq, closure_Ioi]
    have hzc : z.1 ∈ closure E ∧ s ≤ z.2 := by
      have := hzcl
      rw [hclS] at this
      exact this
    have hznot : ¬(z.1 ∈ E ∧ s < z.2) := by
      simpa [S] using hzS
    have hzbd : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T := by
      change z ∈ (closure E ×ˢ {s}) ∪ (frontier E ×ˢ Icc s T)
      by_cases hx : z.1 ∈ E
      · have htime : z.2 = s := by
          apply le_antisymm (le_of_not_gt ?_) hzc.2
          intro h
          exact hznot ⟨hx, h⟩
        exact Or.inl ⟨hzc.1, htime⟩
      · have hfrontE : z.1 ∈ frontier E := by
          rw [hE.frontier_eq]
          exact ⟨hzc.1, hx⟩
        have htime : z.2 ∈ Icc s T :=
          ⟨hzc.2, (hOtop z hzO).le⟩
        exact Or.inr ⟨hfrontE, htime⟩
    have hgap : q z - v z < δ := by
      have := hface z hzO hzbd
      linarith
    let C : Set (PParabolic.Space n × ℝ) := O ∩ (closure E ×ˢ Icc s T)
    have hzC : z ∈ C := ⟨hzO, hzc.1, hzc.2, (hOtop z hzO).le⟩
    have hdiff : ContinuousOn (fun y => q y - v y) C := by
      exact (hqC.mono inter_subset_right).sub (hvC.mono inter_subset_left)
    have hstrict : {y | q y - v y < δ} ∈ 𝓝[C] z := by
      have htend := hdiff.continuousWithinAt hzC
      exact htend (isOpen_Iio.mem_nhds hgap)
    obtain ⟨N, hN, hNsub⟩ :=
      (mem_nhdsWithin_iff_exists_mem_nhds_inter).mp hstrict
    refine ⟨N, hN, ?_⟩
    intro y hy
    have hyO : y ∈ O := hy.2
    change @ite ℝ (y.1 ∈ E ∧ y.2 ∈ Ioc s T)
      (Classical.propDecidable _) (max (v y) (q y - δ)) (v y) = v y
    by_cases hya : y.1 ∈ E ∧ y.2 ∈ Ioc s T
    · have hyC : y ∈ C := by
        refine ⟨hyO, subset_closure hya.1, hya.2.1.le, (hOtop y hyO).le⟩
      have hstrict' : q y - v y < δ := hNsub ⟨hy.1, hyC⟩
      rw [if_pos hya]
      apply max_eq_left
      linarith
    · rw [if_neg hya]
  · let N := (closure S)ᶜ
    have hNopen : IsOpen N := isClosed_closure.isOpen_compl
    have hzN : z ∈ N := hzcl
    refine ⟨N, hNopen.mem_nhds hzN, ?_⟩
    intro y hy
    have hyO : y ∈ O := hy.2
    have hyActive : ¬(y.1 ∈ E ∧ y.2 ∈ Ioc s T) := by
      intro hh
      have hmem : y ∈ S := by
        change y.1 ∈ E ∧ y.2 ∈ Ioi s
        exact ⟨hh.1, hh.2.1⟩
      exact hy.1 (subset_closure hmem)
    change @ite ℝ (y.1 ∈ E ∧ y.2 ∈ Ioc s T)
      (Classical.propDecidable _) (max (v y) (q y - δ)) (v y) = v y
    rw [if_neg hyActive]

private theorem strict_gap_max_seam {n : ℕ}
    {lo hi : PParabolic.Space n} {s T : ℝ}
    {O : Set (PParabolic.Space n × ℝ)}
    (hE : IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hOtop : ∀ z ∈ O, z.2 < T)
    {v q : PParabolic.Space n × ℝ → ℝ}
    (hvC : ContinuousOn v O)
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T))
    (δ : ℝ) (hδ : 0 < δ)
    (hface : ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T →
      q z ≤ v z) :
    ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T →
      ∃ N, N ∈ 𝓝 z ∧ ∀ y ∈ N ∩ O,
        PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T v
          (fun w => q w - δ) y = v y := by
  intro z hzO hzbd
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hznot : z ∉ E ×ˢ Ioi s := by
    intro hzactive
    change z ∈ (closure E ×ˢ {s}) ∪ (frontier E ×ˢ Icc s T) at hzbd
    rcases hzbd with hzbottom | hzside
    · have htime : z.2 = s := hzbottom.2
      have hlt : s < s := by simpa [htime] using hzactive.2
      exact (lt_irrefl s) hlt
    · have hnotE : z.1 ∉ E := by
        rw [hE.frontier_eq] at hzside
        exact hzside.1.2
      exact hnotE hzactive.1
  exact strict_gap_seam_neighborhood hE hOtop hvC hqC δ hδ hface z hzO hznot

private theorem strict_gap_max {n : ℕ}
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (lo hi : PParabolic.Space n) (s : ℝ)
    (_hspace : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
    (_hbottom : B.bottomTime ≤ s) (_htop : s < B.topTime)
    {O : Set (PParabolic.Space n × ℝ)} (hOopen : IsOpen O)
    (hOsub : O ⊆ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
      Ioo B.bottomTime B.topTime)
    {v q : PParabolic.Space n × ℝ → ℝ}
    (hvC : ContinuousOn v O)
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc s B.topTime))
    (hvWeak : PParabolic.IsWeakSubsolution p O v)
    (hqWeak : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime) q)
    (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hvBound : ∀ z ∈ O, |v z| ≤ M)
    (hqBound : ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc s B.topTime, |q z| ≤ M)
    (hface : ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
      q z ≤ v z) :
    PParabolic.IsWeakSubsolution p O
      (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v
        (fun z => q z - δ)) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let S := O ∩ (E ×ˢ Ioi s)
  let f := PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v
    (fun z => q z - δ)
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hS : IsOpen S := hOopen.inter (hE.prod isOpen_Ioi)
  have hOlocal : ∀ z ∈ O, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ K : ℝ, ∀ y ∈ V ∩ O, |f y| ≤ K := by
    have hForm (y : PParabolic.Space n × ℝ) : f y =
        @ite ℝ (y.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
          y.2 ∈ Ioc s B.topTime) (Classical.propDecidable _) (max (v y) (q y - δ)) (v y) := rfl
    intro z hz
    refine ⟨univ, Filter.univ_mem, M + δ, ?_⟩
    intro y hy
    have hyO : y ∈ O := hy.2
    rw [hForm y]
    by_cases hyA : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        y.2 ∈ Ioc s B.topTime
    · have hyq : y ∈ closure E ×ˢ Icc s B.topTime := by
        refine ⟨subset_closure hyA.1, hyA.2.1.le, (hOsub hyO).2.2.le⟩
      rw [if_pos hyA]
      exact abs_max_shift_le hM hδ (hvBound y hyO) (hqBound y hyq)
    · rw [if_neg hyA]
      exact (hvBound y hyO).trans (by linarith)
  let Bad : Type := {z : PParabolic.Space n × ℝ // z ∈ O ∧ z ∉ S}
  have hBadData : ∀ z : Bad, ∃ N, IsOpen N ∧ z.1 ∈ N ∧
      ∀ y ∈ N ∩ O, f y = v y := by
    intro z
    have hznotActive : z.1 ∉ E ×ˢ Ioi s := by
      intro hzA
      exact z.2.2 ⟨z.2.1, hzA⟩
    obtain ⟨N, hN, heq⟩ := strict_gap_seam_neighborhood hE
      (fun y hy => (hOsub hy).2.2) hvC hqC δ hδ hface z.1 z.2.1 hznotActive
    obtain ⟨V, ⟨hzV, hVopen⟩, hVN⟩ := (nhds_basis_opens z.1).mem_iff.mp hN
    exact ⟨V, hVopen, hzV, fun y hy => heq y ⟨hVN hy.1, hy.2⟩⟩
  choose N hNopen hNz hNeq using hBadData
  let Active : Type := StrictGapActiveCylinder S
  let ι : Type := Active ⊕ Bad
  let C : ι → Set (PParabolic.Space n × ℝ) := fun i =>
    match i with
    | Sum.inl A => PParabolic.spaceTimeCylinder A.space A.lower A.upper
    | Sum.inr z => N z ∩ O
  have hCopen : ∀ i, IsOpen (C i) := by
    intro i
    cases i with
    | inl A => exact A.space_open.prod isOpen_Ioo
    | inr z => exact (hNopen z).inter hOopen
  have hCO : ∀ i, C i ⊆ O := by
    intro i y hy
    cases i with
    | inl A => exact A.inside hy |>.1
    | inr z => exact hy.2
  have hCover : O ⊆ ⋃ i, C i := by
    intro z hz
    by_cases hzS : z ∈ S
    · obtain ⟨V, a, b, hV, hab, hzV, hVW⟩ :=
        exists_open_subcylinder hS z hzS
      let A : Active := ⟨V, a, b, hV, hab, hVW⟩
      exact mem_iUnion.mpr ⟨Sum.inl A, hzV⟩
    · let z' : Bad := ⟨z, hz, hzS⟩
      exact mem_iUnion.mpr ⟨Sum.inr z', ⟨hNz z', hz⟩⟩
  have hVsub : PParabolic.IsWeakSubsolution p O v := hvWeak
  have hQraw : ∃ G, PParabolic.IsWeakSubsolutionWith p
      (PParabolic.spaceTimeCylinder E s B.topTime) q G :=
    weakSubsolution_to_with p hqWeak
  obtain ⟨Gq, hQraw⟩ := hQraw
  rcases PParabolic.Equation.weak_equation_locality.{0, 0, 0} with
    ⟨_, _, _, _, _, _, _, hShiftSubRaw, _, _, hCoverSubRaw, _⟩
  have hRestrSub : ∀ {V W : Set (PParabolic.Space n × ℝ)}
      (w : PParabolic.Space n × ℝ → ℝ), V ⊆ W →
      PParabolic.IsWeakSubsolution p W w → PParabolic.IsWeakSubsolution p V w := by
    intro V W w hVW hw
    exact PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.1
      (n := n) p w hVW hw
  have hCongrSub : ∀ {W : Set (PParabolic.Space n × ℝ)}
      (w w' : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSubsolution p W w →
      w =ᵐ[volume.restrict W] w' → PParabolic.IsWeakSubsolution p W w' := by
    intro W w w' hw hEq
    exact PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.2.2.1
      (n := n) p w w' hw hEq
  have hShiftSub : ∀ {D : Set (PParabolic.Space n)} {a b : ℝ}
      {w : PParabolic.Space n × ℝ → ℝ}
      {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (c : ℝ),
      PParabolic.IsWeakSubsolutionWith p (PParabolic.spaceTimeCylinder D a b) w G →
      PParabolic.IsWeakSubsolutionWith p (PParabolic.spaceTimeCylinder D a b)
        (fun y => w y + c) G := by
    intro D a b w G c hw
    exact hShiftSubRaw
      (n := n) (p := p) (D := D) (a := a) (b := b) c hw
  have hCoverSub : ∀ (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ i, PParabolic.IsWeakSubsolutionWith p (C i) f (G i)) →
      PParabolic.IsWeakSubsolution p O f := by
    intro G hG
    exact hCoverSubRaw (n := n) p f hOopen hOlocal C hCopen hCO hCover G hG
  have hQshiftRaw := hShiftSub (-δ) hQraw
  have hQshift : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder E s B.topTime) (fun z => q z - δ) := by
    refine ⟨hQshiftRaw.1.localBochnerSobolev, Gq, hQshiftRaw.1.coherent, ?_⟩
    intro φ hφ
    simpa only [sub_eq_add_neg] using hQshiftRaw.2 φ hφ
  have hLocalExists : ∀ i, ∃ G, PParabolic.IsWeakSubsolutionWith p (C i) f G := by
    intro i
    cases i with
    | inl A =>
        have hVC : PParabolic.IsWeakSubsolution p (C (Sum.inl A)) v :=
          hRestrSub v (hCO (Sum.inl A)) hVsub
        have hCA : C (Sum.inl A) ⊆ PParabolic.spaceTimeCylinder E s B.topTime := by
          intro z hz
          have hzW : z ∈ S := A.inside hz
          exact ⟨hzW.2.1, hzW.2.2, (hOsub hzW.1).2.2⟩
        have hQC : PParabolic.IsWeakSubsolution p (C (Sum.inl A)) (fun z => q z - δ) :=
          hRestrSub (fun z => q z - δ) hCA hQshift
        have hMx := PParabolic.IsWeakSubsolution.Internal.max_on_cylinder p
          A.space_open A.time_order hVC hQC
        have hEq : ∀ z ∈ C (Sum.inl A), f z = max (v z) (q z - δ) := by
          intro z hz
          have hzW : z ∈ S := A.inside hz
          have hzActive : z.1 ∈ E ∧ z.2 ∈ Ioc s B.topTime := by
            exact ⟨hzW.2.1, hzW.2.2, (hOsub hzW.1).2.2.le⟩
          change @ite ℝ (z.1 ∈ E ∧ z.2 ∈ Ioc s B.topTime)
            (Classical.propDecidable _) (max (v z) (q z - δ)) (v z) = _
          rw [if_pos hzActive]
        have hAE : (fun z => max (v z) (q z - δ)) =ᵐ[volume.restrict (C (Sum.inl A))] f := by
          apply (MeasureTheory.ae_restrict_iff' (hCopen (Sum.inl A)).measurableSet).2
          exact Filter.Eventually.of_forall (fun z hz => (hEq z hz).symm)
        have hActiveWeak : PParabolic.IsWeakSubsolution p (C (Sum.inl A)) f :=
          hCongrSub (fun z => max (v z) (q z - δ)) f hMx hAE
        exact weakSubsolution_to_with p hActiveWeak
    | inr z =>
        have hVz : PParabolic.IsWeakSubsolution p (C (Sum.inr z)) v :=
          hRestrSub v (hCO (Sum.inr z)) hVsub
        have hAE : v =ᵐ[volume.restrict (C (Sum.inr z))] f := by
          apply (MeasureTheory.ae_restrict_iff' (hCopen (Sum.inr z)).measurableSet).2
          exact Filter.Eventually.of_forall (fun y hy => (hNeq z y hy).symm)
        have hInactiveWeak : PParabolic.IsWeakSubsolution p (C (Sum.inr z)) f :=
          hCongrSub v f hVz hAE
        exact weakSubsolution_to_with p hInactiveWeak
  choose G hLocal using hLocalExists
  exact hCoverSub G hLocal

private theorem min_paste_neg_max_paste {n : ℕ}
    (lo hi : PParabolic.Space n) (s T : ℝ)
    (v q : PParabolic.Space n × ℝ → ℝ) (δ : ℝ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s T v
      (fun y => q y + δ) z =
    -PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T (fun y => -v y)
      (fun y => -q y - δ) z := by
  classical
  by_cases hz : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
      z.2 ∈ Ioc s T
  · simp only [PParabolic.Supersolutions.Comparison.minClosedTopPaste,
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste, if_pos hz]
    calc
      min (v z) (q z + δ) = -max (-v z) (-(q z + δ)) := by
        have h := max_neg_neg (v z) (q z + δ)
        linarith
      _ = -max (-v z) (-q z - δ) := by
        congr 2
        ring
  · have hnot : ¬ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        s < z.2 ∧ z.2 ≤ T) := by
      intro h
      exact hz ⟨h.1, ⟨h.2.1, h.2.2⟩⟩
    simp [PParabolic.Supersolutions.Comparison.minClosedTopPaste,
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste, hnot]

private theorem strict_gap_min_seam {n : ℕ}
    {lo hi : PParabolic.Space n} {s T : ℝ}
    {O : Set (PParabolic.Space n × ℝ)}
    (hE : IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hOtop : ∀ z ∈ O, z.2 < T)
    {v q : PParabolic.Space n × ℝ → ℝ}
    (hvC : ContinuousOn v O)
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T))
    (δ : ℝ) (hδ : 0 < δ)
    (hface : ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T →
      v z ≤ q z) :
    ∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T →
      ∃ N, N ∈ 𝓝 z ∧ ∀ y ∈ N ∩ O,
        PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s T v
          (fun w => q w + δ) y = v y := by
  intro z hzO hzbd
  obtain ⟨N, hN, hEq⟩ := strict_gap_max_seam hE hOtop hvC.neg hqC.neg δ hδ
    (fun y hyO hybd => neg_le_neg (hface y hyO hybd)) z hzO hzbd
  have hEq' : ∀ y ∈ N ∩ O,
      PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s T
        (fun w => -v w) (fun w => -q w - δ) y = -v y := by
    intro y hy
    simpa only [PParabolic.Supersolutions.Comparison.maxClosedTopPaste, Pi.neg_apply] using hEq y hy
  refine ⟨N, hN, ?_⟩
  intro y hy
  rw [min_paste_neg_max_paste lo hi s T v q δ y, hEq' y hy]
  simp

/-- separately for
each weak sign of the old branch and its matching face order, the strict-shift
paste has the corresponding weak sign and agrees with the old branch near each
bottom or lateral seam point in the open region.-/
theorem weak_signs_of_paste_with_strict_gap {n : ℕ}
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (lo hi : PParabolic.Space n) (s : ℝ)
    (hspace : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
    (hbottom : B.bottomTime ≤ s) (htop : s < B.topTime)
    {O : Set (PParabolic.Space n × ℝ)} (hOopen : IsOpen O)
    (hOsub : O ⊆ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
      Ioo B.bottomTime B.topTime)
    {v q : PParabolic.Space n × ℝ → ℝ}
    (hvC : ContinuousOn v O)
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc s B.topTime))
    (hqWeak : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime) q)
    (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hvBound : ∀ z ∈ O, |v z| ≤ M)
    (hqBound : ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc s B.topTime, |q z| ≤ M)
    :
    (PParabolic.IsWeakSubsolution p O v →
      (∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
        q z ≤ v z) →
      PParabolic.IsWeakSubsolution p O
        (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v
          (fun z => q z - δ)) ∧
      (∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
        ∃ N, N ∈ 𝓝 z ∧ ∀ y ∈ N ∩ O,
          PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v
            (fun w => q w - δ) y = v y)) ∧
    (PParabolic.IsWeakSupersolution p O v →
      (∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
        v z ≤ q z) →
      PParabolic.IsWeakSupersolution p O
        (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v
          (fun z => q z + δ)) ∧
      (∀ z ∈ O, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
        ∃ N, N ∈ 𝓝 z ∧ ∀ y ∈ N ∩ O,
          PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v
            (fun w => q w + δ) y = v y)) := by
  classical
  have hqSub : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime) q := by
    rcases hqWeak.2 with ⟨G, hG, heq⟩
    exact ⟨hqWeak.1, G, hG, fun φ _ => (heq φ).le⟩
  have hqSuper : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime)
      q := by
    rcases hqWeak.2 with ⟨G, hG, heq⟩
    exact ⟨hqWeak.1, G, hG, fun φ _ => (heq φ).symm.le⟩
  have hE : IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hOtop : ∀ z ∈ O, z.2 < B.topTime := fun z hz => (hOsub hz).2.2
  constructor
  · intro hvSub hmaxFace
    have hmax := strict_gap_max p B lo hi s hspace hbottom htop hOopen hOsub
      hvC hqC hvSub hqSub M δ hM hδ hvBound hqBound hmaxFace
    have hmaxSeam := strict_gap_max_seam hE hOtop hvC hqC δ hδ hmaxFace
    exact ⟨hmax, hmaxSeam⟩
  · intro hvSuper hminFace
    have hnegV : PParabolic.IsWeakSubsolution p O (fun z => -v z) :=
      (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p O v).mp hvSuper
    have hnegQ : PParabolic.IsWeakSubsolution p
        (PParabolic.spaceTimeCylinder
          (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime)
        (fun z => -q z) :=
      (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p
        (PParabolic.spaceTimeCylinder
          (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime) q).mp hqSuper
    have hminNeg := strict_gap_max p B lo hi s hspace hbottom htop hOopen hOsub
      hvC.neg hqC.neg hnegV hnegQ M δ hM hδ
      (fun z hz => by simpa only [Pi.neg_apply, abs_neg] using hvBound z hz)
      (fun z hz => by simpa only [Pi.neg_apply, abs_neg] using hqBound z hz)
      (fun z hzO hzbd => neg_le_neg (hminFace z hzO hzbd))
    have hCongrSub : ∀ {W : Set (PParabolic.Space n × ℝ)}
        (w w' : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSubsolution p W w →
        w =ᵐ[volume.restrict W] w' → PParabolic.IsWeakSubsolution p W w' := by
      intro W w w' hw hEq
      exact PParabolic.Equation.weak_equation_locality.{0, 0, 0}.2.2.2.2.1
        (n := n) p w w' hw hEq
    let m := PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v
      (fun z => q z + δ)
    have hnegEq : ∀ z, -m z =
        PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime
          (fun y => -v y) (fun y => -q y - δ) z := by
      intro z
      have hh := min_paste_neg_max_paste lo hi s B.topTime v q δ z
      change -PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v
        (fun y => q y + δ) z = _
      rw [hh, neg_neg]
    have hminSub : PParabolic.IsWeakSubsolution p O (fun z => -m z) :=
      hCongrSub
        (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime
          (fun y => -v y) (fun y => -q y - δ))
        (fun z => -m z) hminNeg
        (Filter.Eventually.of_forall (fun z => (hnegEq z).symm))
    have hminWeak := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub
      p O m).2 hminSub
    have hminSeam := strict_gap_min_seam hE hOtop hvC hqC δ hδ hminFace
    exact ⟨hminWeak, hminSeam⟩


private theorem exact_abs_max_error {a b δ : ℝ} (hδ : 0 ≤ δ) :
    |max a (b - δ) - max a b| ≤ δ := by
  have hupper : max a (b - δ) ≤ max a b :=
    max_le_max le_rfl (sub_le_self b hδ)
  have hlower : max a b - δ ≤ max a (b - δ) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_max_right a (b - δ)
    · rw [max_eq_left hba]
      exact (sub_le_self a hδ).trans (le_max_left a (b - δ))
  rw [abs_le]
  constructor <;> linarith

private theorem exact_abs_min_error {a b δ : ℝ} (hδ : 0 ≤ δ) :
    |min a (b + δ) - min a b| ≤ δ := by
  have hmin (x y : ℝ) : min x y = -max (-x) (-y) := by
    have h := max_neg_neg x y
    linarith
  rw [hmin a (b + δ), hmin a b, neg_add]
  have hrewrite :
      -max (-a) ((-b) + (-δ)) - -max (-a) (-b) =
        -(max (-a) ((-b) + (-δ)) - max (-a) (-b)) := by ring
  rw [hrewrite, abs_neg]
  exact exact_abs_max_error hδ

private theorem exact_abs_max_shift_le {M a b δ : ℝ}
    (_hM : 0 ≤ M) (hδ : 0 ≤ δ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |max a (b - δ)| ≤ M := by
  rw [abs_le] at ha hb ⊢
  constructor
  · exact ha.1.trans (le_max_left _ _)
  · exact max_le ha.2 ((sub_le_self b hδ).trans hb.2)

private theorem exact_abs_min_shift_le {M a b δ : ℝ}
    (_hM : 0 ≤ M) (hδ : 0 ≤ δ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |min a (b + δ)| ≤ M := by
  rw [abs_le] at ha hb ⊢
  constructor
  · exact le_min ha.1 (hb.1.trans (le_add_of_nonneg_right hδ))
  · exact min_le_left _ _ |>.trans ha.2

private theorem exact_open_subcylinder {n : ℕ}
    {W : Set (PParabolic.Space n × ℝ)} (hW : IsOpen W)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ W) :
    ∃ (D : Set (PParabolic.Space n)) (a b : ℝ), IsOpen D ∧ a < b ∧
      z ∈ PParabolic.spaceTimeCylinder D a b ∧
      PParabolic.spaceTimeCylinder D a b ⊆ W := by
  have hzN : W ∈ 𝓝 z := hW.mem_nhds hz
  rw [nhds_prod_eq] at hzN
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hzN
  obtain ⟨D, ⟨hxD, hDopen⟩, hDA⟩ := (nhds_basis_opens z.1).mem_iff.mp hA
  obtain ⟨ab, ⟨ha, hb⟩, hIab⟩ := (nhds_basis_Ioo z.2).mem_iff.mp hB
  refine ⟨D, ab.1, ab.2, hDopen, ha.trans hb, ?_, ?_⟩
  · change z.1 ∈ D ∧ z.2 ∈ Set.Ioo ab.1 ab.2
    exact ⟨hxD, ⟨ha, hb⟩⟩
  · intro y hy
    change y.1 ∈ D ∧ y.2 ∈ Set.Ioo ab.1 ab.2 at hy
    exact hAB ⟨hDA hy.1, hIab hy.2⟩

private theorem exact_weak_super_add_const_open {n : ℕ}
    (p : PParabolic.Exponent) {O : Set (PParabolic.Space n × ℝ)}
    (hO : IsOpen O) {u : PParabolic.Space n × ℝ → ℝ}
    (K : ℝ) (huBound : ∀ z ∈ O, |u z| ≤ K)
    (hu : PParabolic.IsWeakSupersolution p O u) (c : ℝ) :
    PParabolic.IsWeakSupersolution p O (fun z => u z + c) := by
  classical
  let ι := {z : PParabolic.Space n × ℝ // z ∈ O}
  have hbox (i : ι) : ∃ (D : Set (PParabolic.Space n)) (a b : ℝ),
      IsOpen D ∧ a < b ∧ i.1 ∈ PParabolic.spaceTimeCylinder D a b ∧
        PParabolic.spaceTimeCylinder D a b ⊆ O :=
    exact_open_subcylinder hO i.1 i.2
  choose D a b hD hab hmem hsub using hbox
  let C (i : ι) := PParabolic.spaceTimeCylinder (D i) (a i) (b i)
  have hCopen (i : ι) : IsOpen (C i) := (hD i).prod isOpen_Ioo
  have hCsub (i : ι) : C i ⊆ O := hsub i
  have hcover : O ⊆ ⋃ i : ι, C i := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
  have hloc : ∀ z ∈ O, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ K : ℝ, ∀ y ∈ V ∩ O, |u y + c| ≤ K := by
    intro z hz
    refine ⟨univ, Filter.univ_mem, K + |c|, ?_⟩
    intro y hy
    calc
      |u y + c| = ‖u y + c‖ := Real.norm_eq_abs _
      _ ≤ ‖u y‖ + ‖c‖ := norm_add_le _ _
      _ = |u y| + |c| := by simp only [Real.norm_eq_abs]
      _ ≤ K + |c| := add_le_add (huBound y hy.2) le_rfl
  obtain ⟨_, _, _, _, _, _, hSuperShift, _, _, hSuperCover, _, _⟩ :=
    PParabolic.Equation.weak_equation_locality.{0, 0, 0}
  have hLocal : ∀ i : ι, ∃ G,
      PParabolic.IsWeakSupersolutionWith p (C i) (fun z => u z + c) G := by
    intro i
    have hrest : PParabolic.IsWeakSupersolution p (C i) u :=
      PParabolic.IsWeakSupersolution.restrict_open p O (C i) hO (hCopen i)
        (hCsub i) u hu
    obtain ⟨G, hraw⟩ :=
      (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
        p (C i) (hCopen i) u).mp hrest
    exact ⟨G, hSuperShift c hraw⟩
  choose G hG using hLocal
  exact hSuperCover p (fun z => u z + c) hO hloc C hCopen hCsub hcover G hG

private theorem exact_weak_sub_add_const_open {n : ℕ}
    (p : PParabolic.Exponent) {O : Set (PParabolic.Space n × ℝ)}
    (hO : IsOpen O) {u : PParabolic.Space n × ℝ → ℝ}
    (K : ℝ) (huBound : ∀ z ∈ O, |u z| ≤ K)
    (hu : PParabolic.IsWeakSubsolution p O u) (c : ℝ) :
    PParabolic.IsWeakSubsolution p O (fun z => u z + c) := by
  have hneg : PParabolic.IsWeakSupersolution p O (fun z => -u z) := by
    exact (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub
      p O (fun z => -u z)).2 (by simpa using hu)
  have hnegBound : ∀ z ∈ O, |(-u z)| ≤ K := by
    intro z hz
    simpa only [abs_neg] using huBound z hz
  have hshift := exact_weak_super_add_const_open p hO K hnegBound hneg (-c)
  have hshift' : PParabolic.IsWeakSupersolution p O (fun z => -(u z + c)) := by
    simpa only [neg_add] using hshift
  simpa only [neg_neg] using
    (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub
      p O (fun z => -(u z + c))).mp hshift'

private theorem exact_shifted_bounds {n : ℕ}
    {O : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (M : ℝ) (hf : ∀ z ∈ O, |f z| ≤ M) :
    ∀ z ∈ O, 0 ≤ -f z + M ∧ -f z + M ≤ 2 * M := by
  intro z hz
  have h := abs_le.mp (hf z hz)
  constructor <;> linarith

private theorem exact_shifted_min_bounds {n : ℕ}
    {O : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (M : ℝ) (hf : ∀ z ∈ O, |f z| ≤ M) :
    ∀ z ∈ O, 0 ≤ f z + M ∧ f z + M ≤ 2 * M := by
  intro z hz
  have h := abs_le.mp (hf z hz)
  constructor <;> linarith

private theorem exact_pointwise_tendsto {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} {v : α} {δ : ℕ → ℝ}
    (hδpos : ∀ j, 0 < δ j) (hδ : Tendsto δ atTop (𝓝 0))
    (herror : ∀ j, dist (u j) v ≤ δ j) : Tendsto u atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hδ.eventually (Metric.ball_mem_nhds 0 hε)] with j hj
  have hδj : δ j < ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (hδpos j)] using hj
  exact (herror j).trans_lt hδj

/-! The same reciprocal sequence and common height shift handle both paste signs.-/
/-- On an arbitrary open subregion below the replacement top, each unshifted paste
conclusion takes its own weak sign and interface order.
-/
theorem weak_signs_of_paste_of_boundary_order {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z₀ : PParabolic.Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (lo hi : PParabolic.Space n) (s : ℝ)
    (hspace : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
    (hbottom : B.bottomTime ≤ s) (htop : s < B.topTime)
    {O : Set (PParabolic.Space n × ℝ)} (hOopen : IsOpen O)
    (hOsub : O ⊆ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
      Ioo B.bottomTime B.topTime)
    {v q : PParabolic.Space n × ℝ → ℝ}
    (hvC : ContinuousOn v O)
    (hqC : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
        Icc s B.topTime))
    (hqWeak : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder
        (PParabolic.Analysis.Comparison.spatialBox lo hi) s B.topTime) q)
    (M : ℝ) (hM : 0 ≤ M)
    (hvBound : ∀ z ∈ O, |v z| ≤ M)
    (hqBound : ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc s B.topTime, |q z| ≤ M) :
    (PParabolic.IsWeakSubsolution p O v →
      (∀ z ∈ O,
        z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
          q z ≤ v z) →
      PParabolic.IsWeakSubsolution p O
        (PParabolic.Supersolutions.Comparison.maxClosedTopPaste lo hi s B.topTime v q)) ∧
    (PParabolic.IsWeakSupersolution p O v →
      (∀ z ∈ O,
        z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s B.topTime →
          v z ≤ q z) →
      PParabolic.IsWeakSupersolution p O
        (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi s B.topTime v q)) := by
  classical
  let δ : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hδpos (j : ℕ) : 0 < δ j := by
    dsimp [δ]
    exact inv_pos.mpr (by positivity)
  have hδanti : Antitone δ := by
    intro i j hij
    dsimp [δ]
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    simpa [add_comm] using add_le_add_right (Nat.cast_le.mpr hij) (1 : ℝ)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let maxPaste := PParabolic.Supersolutions.Comparison.maxClosedTopPaste
    lo hi s B.topTime v q
  let minPaste := PParabolic.Supersolutions.Comparison.minClosedTopPaste
    lo hi s B.topTime v q
  let maxApprox (j : ℕ) := PParabolic.Supersolutions.Comparison.maxClosedTopPaste
    lo hi s B.topTime v (fun z => q z - δ j)
  let minApprox (j : ℕ) := PParabolic.Supersolutions.Comparison.minClosedTopPaste
    lo hi s B.topTime v (fun z => q z + δ j)
  let maxShift (j : ℕ) := fun z => -maxApprox j z + M
  let minShift (j : ℕ) := fun z => minApprox j z + M
  let maxLimitShift := fun z => -maxPaste z + M
  let minLimitShift := fun z => minPaste z + M
  have hmaxApproxBound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      |maxApprox j z| ≤ M := by
    by_cases ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        z.2 ∈ Ioc s B.topTime
    · have hzq : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
          Icc s B.topTime := by
        exact ⟨subset_closure ha.1, ha.2.1.le, (hOsub hz).2.2.le⟩
      simp only [maxApprox, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
        if_pos ha]
      exact exact_abs_max_shift_le hM (le_of_lt (hδpos j))
        (hvBound z hz) (hqBound z hzq)
    · simp only [maxApprox, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
        if_neg ha]
      exact hvBound z hz
  have hminApproxBound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      |minApprox j z| ≤ M := by
    by_cases ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        z.2 ∈ Ioc s B.topTime
    · have hzq : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
          Icc s B.topTime := by
        exact ⟨subset_closure ha.1, ha.2.1.le, (hOsub hz).2.2.le⟩
      simp only [minApprox, PParabolic.Supersolutions.Comparison.minClosedTopPaste,
        if_pos ha]
      exact exact_abs_min_shift_le hM (le_of_lt (hδpos j))
        (hvBound z hz) (hqBound z hzq)
    · simp only [minApprox, PParabolic.Supersolutions.Comparison.minClosedTopPaste,
        if_neg ha]
      exact hvBound z hz
  have hmaxPasteBound (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      |maxPaste z| ≤ M := by
    by_cases ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        z.2 ∈ Ioc s B.topTime
    · have hzq : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
          Icc s B.topTime := by
        exact ⟨subset_closure ha.1, ha.2.1.le, (hOsub hz).2.2.le⟩
      simp only [maxPaste, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
        if_pos ha]
      simpa using exact_abs_max_shift_le hM (show 0 ≤ (0 : ℝ) by norm_num)
        (hvBound z hz) (hqBound z hzq)
    · simp only [maxPaste, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
        if_neg ha]
      exact hvBound z hz
  have hminPasteBound (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      |minPaste z| ≤ M := by
    by_cases ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        z.2 ∈ Ioc s B.topTime
    · have hzq : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
          Icc s B.topTime := by
        exact ⟨subset_closure ha.1, ha.2.1.le, (hOsub hz).2.2.le⟩
      simp only [minPaste, PParabolic.Supersolutions.Comparison.minClosedTopPaste,
        if_pos ha]
      simpa using exact_abs_min_shift_le hM (show 0 ≤ (0 : ℝ) by norm_num)
        (hvBound z hz) (hqBound z hzq)
    · simp only [minPaste, PParabolic.Supersolutions.Comparison.minClosedTopPaste,
        if_neg ha]
      exact hvBound z hz
  have hmaxShiftBound (j : ℕ) : ∀ z ∈ O, 0 ≤ maxShift j z ∧ maxShift j z ≤ 2 * M :=
    exact_shifted_bounds M (hmaxApproxBound j)
  have hminShiftBound (j : ℕ) : ∀ z ∈ O, 0 ≤ minShift j z ∧ minShift j z ≤ 2 * M :=
    exact_shifted_min_bounds M (hminApproxBound j)
  have hmaxLimitShiftBound : ∀ z ∈ O, 0 ≤ maxLimitShift z ∧
      maxLimitShift z ≤ 2 * M := exact_shifted_bounds M hmaxPasteBound
  have hminLimitShiftBound : ∀ z ∈ O, 0 ≤ minLimitShift z ∧
      minLimitShift z ≤ 2 * M := exact_shifted_min_bounds M hminPasteBound
  have hmaxError (j : ℕ) (z : PParabolic.Space n × ℝ) :
      |maxApprox j z - maxPaste z| ≤ δ j := by
    by_cases ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        z.2 ∈ Ioc s B.topTime
    · simp only [maxApprox, maxPaste, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
        if_pos ha]
      exact exact_abs_max_error (le_of_lt (hδpos j))
    · simp only [maxApprox, maxPaste, PParabolic.Supersolutions.Comparison.maxClosedTopPaste,
        if_neg ha]
      simpa using (hδpos j).le
  have hminError (j : ℕ) (z : PParabolic.Space n × ℝ) :
      |minApprox j z - minPaste z| ≤ δ j := by
    by_cases ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧
        z.2 ∈ Ioc s B.topTime
    · simp only [minApprox, minPaste, PParabolic.Supersolutions.Comparison.minClosedTopPaste,
        if_pos ha]
      exact exact_abs_min_error (le_of_lt (hδpos j))
    · simp only [minApprox, minPaste, PParabolic.Supersolutions.Comparison.minClosedTopPaste,
        if_neg ha]
      simpa using (hδpos j).le
  have hmaxPoint (z : PParabolic.Space n × ℝ) :
      Tendsto (fun j => maxShift j z) atTop (𝓝 (maxLimitShift z)) := by
    apply exact_pointwise_tendsto hδpos hδlim
    intro j
    dsimp [maxShift, maxLimitShift]
    rw [Real.dist_eq]
    have h := hmaxError j z
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hminPoint (z : PParabolic.Space n × ℝ) :
      Tendsto (fun j => minShift j z) atTop (𝓝 (minLimitShift z)) := by
    apply exact_pointwise_tendsto hδpos hδlim
    intro j
    dsimp [minShift, minLimitShift]
    rw [Real.dist_eq]
    have h := hminError j z
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hmaxAE : ∀ j, ∀ᵐ z ∂volume.restrict O,
      0 ≤ maxShift j z ∧ maxShift j z ≤ 2 * M := by
    intro j
    apply (ae_restrict_iff' hOopen.measurableSet).2
    exact Filter.Eventually.of_forall (hmaxShiftBound j)
  have hminAE : ∀ j, ∀ᵐ z ∂volume.restrict O,
      0 ≤ minShift j z ∧ minShift j z ≤ 2 * M := by
    intro j
    apply (ae_restrict_iff' hOopen.measurableSet).2
    exact Filter.Eventually.of_forall (hminShiftBound j)
  have hmaxLimAE : ∀ᵐ z ∂volume.restrict O,
      Tendsto (fun j => maxShift j z) atTop (𝓝 (maxLimitShift z)) := by
    filter_upwards [ae_restrict_mem hOopen.measurableSet] with z hz
    exact hmaxPoint z
  have hminLimAE : ∀ᵐ z ∂volume.restrict O,
      Tendsto (fun j => minShift j z) atTop (𝓝 (minLimitShift z)) := by
    filter_upwards [ae_restrict_mem hOopen.measurableSet] with z hz
    exact hminPoint z
  constructor
  · intro hvSub hmaxFace
    have hmaxStrict (j : ℕ) :
        PParabolic.IsWeakSubsolution p O (maxApprox j) := by
      have hgap := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.weak_signs_of_paste_with_strict_gap p B lo hi s
        hspace hbottom htop hOopen hOsub hvC hqC hqWeak M (δ j) hM (hδpos j)
        hvBound hqBound
      exact (hgap.1 hvSub hmaxFace).1
    have hmaxSuper (j : ℕ) : PParabolic.IsWeakSupersolution p O (maxShift j) := by
      have hneg : PParabolic.IsWeakSupersolution p O (fun z => -maxApprox j z) := by
        exact (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub
          p O (fun z => -maxApprox j z)).2 (by simpa using hmaxStrict j)
      have hbound : ∀ z ∈ O, |-(maxApprox j z)| ≤ M := by
        intro z hz
        simpa only [abs_neg] using hmaxApproxBound j z hz
      simpa only [maxShift] using
        exact_weak_super_add_const_open p hOopen M hbound hneg M
    have hmaxWithExists (j : ℕ) : ∃ G,
        PParabolic.IsWeakSupersolutionWith p O (maxShift j) G :=
      (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
        p O hOopen (maxShift j)).mp (hmaxSuper j)
    choose Gmax hGmax using hmaxWithExists
    obtain ⟨Hmax, hmaxLimit, _⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
        hn p O hOopen (2 * M) maxShift Gmax maxLimitShift hGmax hmaxAE hmaxLimAE
    have hmaxLimitSub : PParabolic.IsWeakSubsolution p O
        (fun z => -maxLimitShift z) := by
      have hsuper : PParabolic.IsWeakSupersolution p O maxLimitShift :=
        (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
          p O hOopen maxLimitShift).mpr ⟨Hmax, hmaxLimit⟩
      exact (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub
        p O maxLimitShift).mp hsuper
    have hmaxLimitBound : ∀ z ∈ O, |-(maxLimitShift z)| ≤ 2 * M := by
      intro z hz
      have h := hmaxLimitShiftBound z hz
      rw [abs_le]
      constructor <;> linarith
    have hmaxOut := exact_weak_sub_add_const_open p hOopen
      (2 * M) hmaxLimitBound hmaxLimitSub M
    convert hmaxOut using 1
    ext z
    dsimp [maxLimitShift]
    ring
  · intro hvSuper hminFace
    have hminStrict (j : ℕ) :
        PParabolic.IsWeakSupersolution p O (minApprox j) := by
      have hgap := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.weak_signs_of_paste_with_strict_gap p B lo hi s
        hspace hbottom htop hOopen hOsub hvC hqC hqWeak M (δ j) hM (hδpos j)
        hvBound hqBound
      exact (hgap.2 hvSuper hminFace).1
    have hminSuper (j : ℕ) : PParabolic.IsWeakSupersolution p O (minShift j) := by
      have hbound : ∀ z ∈ O, |minApprox j z| ≤ M := hminApproxBound j
      simpa only [minShift] using
        exact_weak_super_add_const_open p hOopen M hbound (hminStrict j) M
    have hminWithExists (j : ℕ) : ∃ G,
        PParabolic.IsWeakSupersolutionWith p O (minShift j) G :=
      (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
        p O hOopen (minShift j)).mp (hminSuper j)
    choose Gmin hGmin using hminWithExists
    obtain ⟨Hmin, hminLimit, _⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
        hn p O hOopen (2 * M) minShift Gmin minLimitShift hGmin hminAE hminLimAE
    have hminLimitBound : ∀ z ∈ O, |minLimitShift z| ≤ 2 * M := by
      intro z hz
      have h := hminLimitShiftBound z hz
      rw [abs_le]
      constructor <;> linarith
    have hminOut := exact_weak_super_add_const_open p hOopen
      (2 * M) hminLimitBound
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
        p O hOopen minLimitShift).mpr ⟨Hmin, hminLimit⟩) (-M)
    convert hminOut using 1
    ext z
    dsimp [minLimitShift]
    ring
end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

end
