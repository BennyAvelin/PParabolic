/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Comparison.FittedGeometry
import PParabolic.Dirichlet.Resolutivity.Perron.EarliestSliceCoverAndSeparator
import PParabolic.Supersolutions.BoundarySeparator
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover
import PParabolic.Coefficient.Obstacle.Schwarz
import PParabolic.Coefficient.Dirichlet.ContinuousData
import PParabolic.Equation.Weak.OpenDomain.Locality

/-! Compact localization for coefficient comparison. -/

open Set Filter
open scoped Topology

namespace PParabolic.Coefficient.Internal

/-- On a Perron domain, assume the bounded upper competitor is lower semicontinuous, the
bounded lower competitor is upper semicontinuous, and the two are ordered on the frontier in
the limsup–liminf sense. For each ε > 0, the set where the lower competitor exceeds the upper
one by at least ε is compact and contained in the domain. -/
private theorem compact_bad_set_of_semicontinuous {n : ℕ} (Θ : PerronDomain n)
    (u v : Space n × ℝ → EReal)
    (huLower : LowerSemicontinuousOn u Θ.carrier)
    (hvUpper : UpperSemicontinuousOn v Θ.carrier)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val))
    (ε : ℝ) (hε : 0 < ε) :
    IsCompact (comparisonBadSet Θ u v ε) ∧ comparisonBadSet Θ u v ε ⊆ Θ.carrier := by
  obtain ⟨Mu, hMu⟩ := hbu
  obtain ⟨Mv, hMv⟩ := hbv
  have hubot (z) (hz : z ∈ Θ.carrier) : u z ≠ ⊥ :=
    ((EReal.bot_lt_coe (-Mu)).trans_le (hMu z hz).1).ne'
  have hutop (z) (hz : z ∈ Θ.carrier) : u z ≠ ⊤ :=
    ((hMu z hz).2.trans_lt (EReal.coe_lt_top Mu)).ne
  have hvtop (z) (hz : z ∈ Θ.carrier) : v z ≠ ⊤ :=
    ((hMv z hz).2.trans_lt (EReal.coe_lt_top Mv)).ne
  have huNeg : UpperSemicontinuousOn (fun z => -u z) Θ.carrier :=
    continuous_neg.comp_lowerSemicontinuousOn_antitone huLower EReal.neg_strictAnti.antitone
  have hdiff : UpperSemicontinuousOn (fun z => v z - u z) Θ.carrier := by
    simpa only [sub_eq_add_neg] using hvUpper.add' huNeg (fun z hz =>
      EReal.continuousAt_add (Or.inl (hvtop z hz))
        (Or.inr (fun he => hubot z hz (EReal.neg_eq_top_iff.mp he))))
  let K := comparisonBadSet Θ u v ε
  have hKsub : K ⊆ Θ.carrier := fun _ hz => hz.1
  have hgap (z) (hz : z ∈ Θ.carrier) :
      (ε : EReal) ≤ v z - u z ↔ u z + (ε : EReal) ≤ v z := by
    rw [add_comm]
    exact EReal.le_sub_iff_add_le (Or.inl (hubot z hz)) (Or.inl (hutop z hz))
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset ?_)
      (Θ.isBounded.subset hKsub)
    intro z hz
    have hzcl : z ∈ closure Θ.carrier := closure_mono hKsub hz
    have hfreq : ∃ᶠ y in 𝓝[Θ.carrier] z, (ε : EReal) ≤ v y - u y := by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.mp hz).mono fun y hy =>
        ⟨(hgap y hy.1).mpr hy.2, hy.1⟩
    have hlim := le_limsup_of_frequently_le' hfreq
    by_cases hzin : z ∈ Θ.carrier
    · have hle := upperSemicontinuousWithinAt_iff_limsup_le.mp (hdiff z hzin)
      exact ⟨hzin, (hgap z hzin).mp (hlim.trans hle)⟩
    · have hzfront : z ∈ frontier Θ.carrier := by
        rw [Θ.isOpen.frontier_eq]
        exact ⟨hzcl, hzin⟩
      have hUevent : ∀ᶠ y in 𝓝[Θ.carrier] z, (-Mu : EReal) ≤ u y :=
        eventually_of_mem self_mem_nhdsWithin fun y hy => (hMu y hy).1
      have hVevent : ∀ᶠ y in 𝓝[Θ.carrier] z, v y ≤ (Mv : EReal) :=
        eventually_of_mem self_mem_nhdsWithin fun y hy => (hMv y hy).2
      have hbot : ⊥ < liminf u (𝓝[Θ.carrier] z) :=
        (EReal.bot_lt_coe (-Mu)).trans_le (le_liminf_of_le (by isBoundedDefault) hUevent)
      have htop : limsup v (𝓝[Θ.carrier] z) < ⊤ :=
        (limsup_le_of_le (h := hVevent)).trans_lt (EReal.coe_lt_top Mv)
      have hnegTop : limsup (fun y => -u y) (𝓝[Θ.carrier] z) ≠ ⊤ := by
        rw [show (fun y => -u y) = -u from rfl, EReal.limsup_neg]
        exact fun he => hbot.ne' (EReal.neg_eq_top_iff.mp he)
      have horder : limsup (fun y => v y - u y) (𝓝[Θ.carrier] z) ≤ 0 := by
        calc
          _ ≤ limsup v (𝓝[Θ.carrier] z) + limsup (fun y => -u y) (𝓝[Θ.carrier] z) :=
            EReal.limsup_add_le (Or.inr hnegTop) (Or.inl htop.ne)
          _ = limsup v (𝓝[Θ.carrier] z) - liminf u (𝓝[Θ.carrier] z) := by
            rw [show (fun y => -u y) = -u from rfl, EReal.limsup_neg]
            rfl
          _ ≤ 0 := EReal.sub_nonpos.mpr (hfront ⟨z, hzfront⟩)
      exact (not_le_of_gt (EReal.coe_pos.mpr hε) (hlim.trans horder)).elim
  exact ⟨hK, hKsub⟩

set_option linter.unusedVariables false in
/-- In dimension at least one, bounded structural superparabolic and subparabolic competitors on a
Perron domain are assumed ordered on the frontier in the limsup–liminf sense. For each ε > 0,
the set where the lower competitor exceeds the upper one by at least ε is compact and contained
in the domain. -/
public theorem isCompact_comparison_bad_set {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val))
    (ε : ℝ) (hε : 0 < ε) :
    IsCompact (comparisonBadSet Θ u v ε) ∧ (comparisonBadSet Θ u v ε) ⊆ Θ.carrier := by
  have hneg : LowerSemicontinuousOn (fun z => -v z) Θ.carrier := hv.2.1
  have hvUpper : UpperSemicontinuousOn v Θ.carrier := by
    simpa only [Function.comp_def, neg_neg] using
      continuous_neg.comp_lowerSemicontinuousOn_antitone hneg EReal.neg_strictAnti.antitone
  exact compact_bad_set_of_semicontinuous Θ u v hu.2.1 hvUpper hbu hbv hfront ε hε

/-- In dimension zero the single empty-product box is the whole space. -/
private theorem exists_first_slice_cylinder_dim_zero (Θ : PerronDomain 0)
    (E : Set (Space 0 × ℝ)) (hsub : E ⊆ Θ.carrier) (t₀ : ℝ) (z : Space 0 × ℝ)
    (hz : z ∈ E) (hzt : z.2 = t₀) (hleast : ∀ w ∈ E, t₀ ≤ w.2) :
    ∃ (F : FittedBoxes 0) (b c : ℝ), b < t₀ ∧ t₀ < c ∧
      closure (spaceTimeCylinder F.base b c) ⊆ Θ.carrier ∧
      E ∩ {z | z.2 = t₀} ⊆ (spaceTimeCylinder F.base b c) ∧
      Disjoint (parabolicBoundary F.base b c) E := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Θ.isOpen z (hsub hz)
  let F : FittedBoxes 0 := ⟨1, fun _ => 0, fun _ => 0, fun _ i => i.elim0,
    fun i => i.elim0⟩
  have hbase : F.base = univ := by
    ext x
    simp only [FittedBoxes.base, Analysis.Comparison.spatialBox, mem_iUnion, mem_univ,
      iff_true]
    exact ⟨0, by simp⟩
  have hb : t₀ - r / 2 < t₀ := sub_lt_self _ (half_pos hr)
  have hc : t₀ < t₀ + r / 2 := lt_add_of_pos_right _ (half_pos hr)
  refine ⟨F, t₀ - r / 2, t₀ + r / 2, hb, hc, ?_, ?_, ?_⟩
  · rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo (hb.trans hc).ne, hbase]
    rintro w ⟨-, hw⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Subsingleton.elim w.1 z.1, dist_self,
      Real.dist_eq, hzt]
    refine max_lt hr ((abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩).trans_lt
      (half_lt_self hr))
  · rintro w ⟨-, hw⟩
    refine ⟨hbase ▸ mem_univ _, ?_, ?_⟩ <;> rw [mem_ofPred_eq.mp hw] <;> assumption
  · rw [parabolicBoundary, hbase, frontier_univ, empty_prod, union_empty]
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨-, hw⟩ hwE
    have := hleast w hwE
    rw [mem_singleton_iff.mp hw] at this
    linarith

/-- The earliest slice of a nonempty compact subset of a Perron domain lies in a fitted
cylinder whose parabolic boundary avoids the set. -/
public theorem exists_cylinder_around_first_bad_slice {n : ℕ} (Θ : PerronDomain n)
    (E : Set (Space n × ℝ)) (hE : IsCompact E) (hsub : E ⊆ Θ.carrier)
    (hne : E.Nonempty) :
    ∃ t₀ : ℝ, IsLeast (Prod.snd '' E) t₀ ∧
      ∃ (F : FittedBoxes n) (b c : ℝ), b < t₀ ∧ t₀ < c ∧
        closure (spaceTimeCylinder F.base b c) ⊆ Θ.carrier ∧
        E ∩ {z | z.2 = t₀} ⊆ (spaceTimeCylinder F.base b c) ∧
        Disjoint (parabolicBoundary F.base b c) E := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨t, _, ht, ⟨x, hx⟩, hfirst, _⟩ :=
    Supersolutions.Internal.Comparison.exists_earliest_compact_slice E hE
      z₀ hz₀ (z₀.2 + 1) (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨t, ⟨⟨(x, t), hx, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hfirst w hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact exists_first_slice_cylinder_dim_zero Θ E hsub t (x, t) hx rfl hfirst
  obtain ⟨m, lo, hi, b, c, D, _, hstrict, hdistinct, _, _, hD,
    hcover, hbt, htc, _, hslab, havoid, _⟩ :=
    Dirichlet.Internal.Resolutivity.Perron.exists_earliest_slice_cover_and_separator.{0}
      hn Θ.carrier E Θ.isOpen hE hsub t (z₀.2 + 1) ht ⟨(x, t), hx, rfl⟩ hfirst
  let F : FittedBoxes n := ⟨m, lo, hi, hstrict, hdistinct⟩
  change D = F.base at hD
  subst D
  have hbc := hbt.trans htc
  have hclosure : closure (spaceTimeCylinder F.base b c) = closure F.base ×ˢ Icc b c := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbc.ne]
  refine ⟨F, b, c, hbt, htc, hclosure.symm ▸ hslab, ?_, havoid.symm⟩
  rintro w ⟨hw, hwt⟩
  have hwt' : w.2 = t := hwt
  refine ⟨hcover (show (w.1, t) ∈ E from hwt' ▸ hw), ?_, ?_⟩ <;> rw [hwt'] <;> assumption

set_option linter.unusedVariables false in
/-- On the parabolic boundary of the fitted cylinder, a bounded upper semicontinuous lower
competitor and bounded lower semicontinuous upper competitor with discrepancy strictly less than
the positive allowance admit a continuous datum between the lower competitor and the upper
competitor shifted by less than the allowance. -/
public theorem exists_continuous_bad_set_boundary_insertion {n : ℕ} (F : FittedBoxes n)
    (b c : ℝ) (hbc : b < c) (u v : Space n × ℝ → EReal)
    (hu : LowerSemicontinuousOn u (parabolicBoundary F.base b c))
    (hv : UpperSemicontinuousOn v (parabolicBoundary F.base b c))
    (hbu : BoundedCompetitor (parabolicBoundary F.base b c) u)
    (hbv : BoundedCompetitor (parabolicBoundary F.base b c) v)
    (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ z ∈ parabolicBoundary F.base b c, v z - u z < (ε : EReal)) :
    ∃ c₀ : ℝ, c₀ < ε ∧ ∃ g : C(parabolicBoundary F.base b c, ℝ),
      ∀ z : parabolicBoundary F.base b c, v z ≤ (g z : EReal) ∧
        (g z : EReal) ≤ u z + (c₀ : EReal) := by
  have hbase : IsCompact (closure F.base) := by
    rw [FittedBoxes.base, closure_iUnion_of_finite]
    exact isCompact_iUnion fun j =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo j) (F.hi j)
  have hP : IsCompact (parabolicBoundary F.base b c) :=
    (hbase.prod isCompact_singleton).union
      ((hbase.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc)
  obtain ⟨Mu, hMu⟩ := hbu
  obtain ⟨Mv, hMv⟩ := hbv
  obtain ⟨δ, g, hδ, _, hg⟩ :=
    Supersolutions.Internal.Comparison.exists_compact_boundary_separator
      _ hP u v hu hv
      (fun z hz => ((EReal.bot_lt_coe (-Mu)).trans_le (hMu z hz).1).ne')
      (fun z hz => ((hMv z hz).2.trans_lt (EReal.coe_lt_top Mv)).ne) ε hs
  exact ⟨ε - δ / 2, sub_lt_self _ (half_pos hδ), g, hg⟩

/-- A positive comparison gap yields an interior fitted cylinder whose parabolic
boundary admits separating data at a strictly smaller gap. -/
private theorem exists_first_bad_cylinder {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val))
    (z₀ : Θ.carrier) (hbad : u z₀ < v z₀) :
    ∃ (F : FittedBoxes n) (b c ε η : ℝ), b < c ∧ η < ε ∧
      closure (spaceTimeCylinder F.base b c) ⊆ Θ.carrier ∧
      (∃ z ∈ spaceTimeCylinder F.base b c, u z + (ε : EReal) ≤ v z) ∧
      ∃ g : C(parabolicBoundary F.base b c, ℝ),
        ∀ ζ : parabolicBoundary F.base b c, v ζ ≤ (g ζ : EReal) ∧
          (g ζ : EReal) ≤ u ζ + (η : EReal) := by
  obtain ⟨Mu, hMu⟩ := hbu
  obtain ⟨Mv, hMv⟩ := hbv
  have hubot (z) (hz : z ∈ Θ.carrier) : u z ≠ ⊥ :=
    ((EReal.bot_lt_coe (-Mu)).trans_le (hMu z hz).1).ne'
  have hutop (z) (hz : z ∈ Θ.carrier) : u z ≠ ⊤ :=
    ((hMu z hz).2.trans_lt (EReal.coe_lt_top Mu)).ne
  have huLower := hu.2.1
  have hneg : LowerSemicontinuousOn (fun z => -v z) Θ.carrier := hv.2.1
  have hvUpper : UpperSemicontinuousOn v Θ.carrier := by
    simpa only [Function.comp_def, neg_neg] using
      continuous_neg.comp_lowerSemicontinuousOn_antitone hneg EReal.neg_strictAnti.antitone
  obtain ⟨ε, hε, hεgap⟩ := EReal.exists_between_coe_real (EReal.sub_pos.mpr hbad)
  let K := comparisonBadSet Θ u v ε
  have hgap (z) (hz : z ∈ Θ.carrier) :
      (ε : EReal) ≤ v z - u z ↔ u z + (ε : EReal) ≤ v z := by
    rw [add_comm]
    exact EReal.le_sub_iff_add_le (Or.inl (hubot z hz)) (Or.inl (hutop z hz))
  have hz₀ : z₀.val ∈ K := ⟨z₀.property, (hgap z₀ z₀.property).mp hεgap.le⟩
  obtain ⟨hK, hKsub⟩ :=
    isCompact_comparison_bad_set hn p ν Λ A Θ u v hu hv ⟨Mu, hMu⟩ ⟨Mv, hMv⟩
      hfront ε (EReal.coe_pos.mp hε)
  obtain ⟨t, hleast, F, b, c, hbt, htc, hclosure, hcover, havoid⟩ :=
    exists_cylinder_around_first_bad_slice Θ K hK hKsub ⟨z₀.val, hz₀⟩
  obtain ⟨z, hz, hzt⟩ := hleast.1
  have hzC := hcover ⟨hz, hzt⟩
  have hbc := hbt.trans htc
  have hPsub : parabolicBoundary F.base b c ⊆ Θ.carrier := by
    apply Subset.trans _ hclosure
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbc.ne]
    rintro w (⟨hw, ht⟩ | ⟨hw, ht⟩)
    · exact ⟨hw, (mem_singleton_iff.mp ht).symm ▸ left_mem_Icc.mpr hbc.le⟩
    · exact ⟨frontier_subset_closure hw, ht⟩
  have hPgap (w) (hw : w ∈ parabolicBoundary F.base b c) : v w - u w < (ε : EReal) := by
    apply lt_of_not_ge
    intro hge
    exact Set.disjoint_left.mp havoid hw ⟨hPsub hw, (hgap w (hPsub hw)).mp hge⟩
  obtain ⟨η, hη, g, hg⟩ := exists_continuous_bad_set_boundary_insertion F b c hbc u v
    (huLower.mono hPsub) (hvUpper.mono hPsub)
    ⟨Mu, fun w hw => hMu w (hPsub hw)⟩ ⟨Mv, fun w hw => hMv w (hPsub hw)⟩
    ε (EReal.coe_pos.mp hε) hPgap
  exact ⟨F, b, c, ε, η, hbc, hη, hclosure, ⟨z, hzC, hz.2⟩, g, hg⟩

open MeasureTheory

open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox)

/-- The constituent Dirichlet solve uses the one-box case of the fitted cylinder. -/
private theorem exists_schwarz_box_replacement {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (i : Fin F.count)
    (v : Space n × ℝ → ℝ) (hv : ContinuousOn v (closure (spaceTimeCylinder F.base b c))) :
    ∃ s : Space n × ℝ → ℝ,
      ContinuousOn s (closure (comparisonBox (F.lo i) (F.hi i) b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo i) (F.hi i) b c) s ∧
      EqOn s v (comparisonBoundary (F.lo i) (F.hi i) b c) := by
  let G : FittedBoxes n :=
    ⟨1, fun _ => F.lo i, fun _ => F.hi i, fun _ => F.strict i, by
      intro j x y hxy
      have hxy' : x.2 = y.2 := by
        cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy] at hxy ⊢
        · exact ((F.strict i j).ne hxy).elim
        · exact ((F.strict i j).ne hxy.symm).elim
      exact Prod.ext (Subsingleton.elim _ _) hxy'⟩
  have hbase : G.base = spatialBox (F.lo i) (F.hi i) := by
    change (⋃ _ : Fin 1, spatialBox (F.lo i) (F.hi i)) = _
    rw [iUnion_const]
  have hQ : spaceTimeCylinder G.base b c = comparisonBox (F.lo i) (F.hi i) b c := by
    rw [hbase]
    rfl
  have hB : parabolicBoundary G.base b c = comparisonBoundary (F.lo i) (F.hi i) b c := by
    rw [hbase, comparisonBoundary_eq_parabolicBoundary]
  have hQU : comparisonBox (F.lo i) (F.hi i) b c ⊆ spaceTimeCylinder F.base b c :=
    Set.prod_mono (subset_iUnion (fun j => spatialBox (F.lo j) (F.hi j)) i)
      (Subset.rfl : Ioo b c ⊆ Ioo b c)
  have hBU : parabolicBoundary G.base b c ⊆ closure (spaceTimeCylinder F.base b c) := by
    rw [hB]
    exact (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box _ _ _ _
      hbc).trans (closure_mono hQU)
  let g : C(parabolicBoundary G.base b c, ℝ) :=
    ⟨fun z => v z, continuousOn_iff_continuous_domRestrict.mp (hv.mono hBU)⟩
  obtain ⟨s, hs, hsol, hdata⟩ := exists_continuous_fitted_dirichlet hn p ν Λ A G b c hbc g
  exact ⟨s, hQ ▸ hs, hQ ▸ hsol, fun z hz => hdata ⟨z, hB.symm ▸ hz⟩⟩

/-- Extending a solution by its continuous trace preserves its equation inside. -/
private theorem schwarz_solution_congr {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {w W : Space n × ℝ → ℝ} (hU : IsOpen U)
    (hw : PParabolic.Coefficient.IsWeakSolution p A U w) (hEq : EqOn W w U) :
    PParabolic.Coefficient.IsWeakSolution p A U W := by
  obtain ⟨J, hJ⟩ := hw
  have heq : w =ᵐ[volume.restrict U] W :=
    (ae_restrict_mem hU.measurableSet).mono fun _ hz => (hEq hz).symm
  have hraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hJ.1.rawEnergy heq
  have hpair (φ : Analysis.smoothTestSubmodule U) :
      weakIntegrand A w J φ =ᵐ[volume.restrict U] weakIntegrand A W J φ :=
    heq.mono fun z hz => by simp only [weakIntegrand, hz]
  refine ⟨J, ⟨hU, hraw.localBochnerSobolev, hraw.coherent,
    fun φ => (hJ.1.integrableTests φ).congr (hpair φ), hJ.1.source_memLp⟩, ?_⟩
  intro φ
  rw [← integral_congr_ae (hpair φ)]
  exact hJ.2 φ

/-- The preterminal parabolic trace extends the limit continuously on each shortened closure. -/
private theorem schwarz_continuous_on_shortening {n : ℕ} {D : Set (Space n)} (hD : IsOpen D)
    {b d c : ℝ} (hbd : b < d) (hdc : d < c) {w v : Space n × ℝ → ℝ}
    (hw : ContinuousOn w (spaceTimeCylinder D b c))
    (hv : ContinuousOn v (closure (spaceTimeCylinder D b c)))
    (htrace : ∀ z ∈ parabolicBoundary D b c, z.2 < c →
      Tendsto w (𝓝[spaceTimeCylinder D b c] z) (𝓝 (v z))) :
    ContinuousOn (parabolicModification (spaceTimeCylinder D b c) v w)
      (closure (spaceTimeCylinder D b d)) := by
  classical
  let U := spaceTimeCylinder D b c
  let K := closure (spaceTimeCylinder D b d)
  let W := parabolicModification U v w
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hK : K = closure D ×ˢ Icc b d := by
    change closure (D ×ˢ Ioo b d) = _
    rw [closure_prod_eq, closure_Ioo hbd.ne]
  have hKU : K ⊆ closure U := closure_mono (Set.prod_mono_right (Ioo_subset_Ioo_right hdc.le))
  have hEq : EqOn W w U := fun z hz => piecewise_eq_of_mem U w v hz
  have hOff : EqOn W v (K \ U) := fun z hz => by
    exact piecewise_eq_of_notMem U w v hz.2
  intro z hz
  change ContinuousWithinAt W K z
  by_cases hzU : z ∈ U
  · have hcont := (hw z hzU).continuousAt (hU.mem_nhds hzU)
    exact (hcont.congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hzU)
      fun y hy => hEq hy)).continuousWithinAt
  · have hzK : z ∈ closure D ×ˢ Icc b d := hK ▸ (show z ∈ K from hz)
    have hzc := hzK.2.2.trans_lt hdc
    have hzB : z ∈ parabolicBoundary D b c := by
      rcases hzK.2.1.eq_or_lt with hb | hb
      · exact Or.inl ⟨hzK.1, hb.symm⟩
      · have hzD : z.1 ∉ D := fun hmem => hzU ⟨hmem, hb, hzc⟩
        exact Or.inr ⟨hD.frontier_eq.symm ▸ ⟨hzK.1, hzD⟩, hzK.2.1, hzc.le⟩
    have hleft : ContinuousWithinAt W U z := by
      change Tendsto W (𝓝[U] z) (𝓝 (W z))
      rw [hOff ⟨hz, hzU⟩]
      exact (htrace z hzB hzc).congr' (eventually_of_mem self_mem_nhdsWithin
        fun y hy => (hEq hy).symm)
    have hright : ContinuousWithinAt W (K \ U) z :=
      ((hv z (hKU hz)).mono (sdiff_subset.trans hKU)).congr_of_mem hOff ⟨hz, hzU⟩
    exact (hleft.union hright).mono fun y hy =>
      if hyU : y ∈ U then Or.inl hyU else Or.inr ⟨hy, hyU⟩

/-- In dimension at least one, a structural weak solution continuous on the closed fitted
cylinder lies below a bounded structural superparabolic majorant at every interior point when
the cylinder closure lies in the majorant's domain and their parabolic boundary values are
ordered. -/
public theorem fitted_cylinder_superparabolic_comparison {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (Θ : PerronDomain n)
    (hc : closure (spaceTimeCylinder F.base b c) ⊆ Θ.carrier)
    (u : Space n × ℝ → EReal) (h : Space n × ℝ → ℝ)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hbu : BoundedCompetitor Θ.carrier u)
    (hh : ContinuousOn h (closure (spaceTimeCylinder F.base b c)))
    (hsol : PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) h)
    (hb : ∀ z ∈ parabolicBoundary F.base b c, (h z : EReal) ≤ u z) :
    ∀ z ∈ spaceTimeCylinder F.base b c, (h z : EReal) ≤ u z := by
  classical
  let U := spaceTimeCylinder F.base b c
  have hD : IsOpen F.base :=
    isOpen_iUnion fun i => Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)
  intro z hz
  by_contra! hbad
  obtain ⟨a, ha, hah⟩ := EReal.exists_between_coe_real hbad
  let δ := h z - a
  have hδ : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hah)
  obtain ⟨v₀, hv₀, hw₀, hv₀u, hseed⟩ :=
    exists_schwarz_seed hn p ν Λ A F b c hbc Θ hc u h hu hbu hh hsol hb δ hδ
  obtain ⟨i, _⟩ := mem_iUnion.mp hz.1
  have hcount : 0 < F.count := (Nat.zero_le i.val).trans_lt i.isLt
  let ι (j : ℕ) : Fin F.count := ⟨j % F.count, Nat.mod_lt _ hcount⟩
  have hrec (i : Fin F.count) (j : ℕ) : ∃ k ≥ j, ι k = i := by
    refine ⟨i.val + j * F.count, by
      exact (Nat.le_mul_of_pos_right j hcount).trans (Nat.le_add_left _ _), ?_⟩
    apply Fin.ext
    change (i.val + j * F.count) % F.count = i.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  let State := {v : Space n × ℝ → ℝ // ContinuousOn v (closure U) ∧
    PParabolic.Coefficient.IsWeakSubsolution p A U v}
  let solve (i : Fin F.count) (v : State) :=
    Classical.choose (exists_schwarz_box_replacement hn p ν Λ A F b c hbc i v.val v.prop.1)
  have hsolve (i : Fin F.count) (v : State) :
      ContinuousOn (solve i v) (closure (comparisonBox (F.lo i) (F.hi i) b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo i) (F.hi i) b c) (solve i v) ∧
      EqOn (solve i v) v.val (comparisonBoundary (F.lo i) (F.hi i) b c) :=
    Classical.choose_spec (exists_schwarz_box_replacement hn p ν Λ A F b c hbc i v.val v.prop.1)
  let next (i : Fin F.count) (v : State) : State := by
    have hm := schwarz_single_modification hn p ν Λ A F b c hbc v.val (solve i v)
      v.prop.1 v.prop.2 i (hsolve i v).1 (hsolve i v).2.1 (hsolve i v).2.2
    exact ⟨parabolicModification (spatialBox (F.lo i) (F.hi i) ×ˢ Ioc b c) v.val (solve i v),
      hm.1, hm.2.1⟩
  let states (j : ℕ) : State := Nat.rec ⟨v₀, hv₀, hw₀⟩ (fun k v => next (ι k) v) j
  let v (j : ℕ) : Space n × ℝ → ℝ := (states j).val
  let s (j : ℕ) : Space n × ℝ → ℝ := solve (ι j) (states j)
  have hstep (j : ℕ) : v (j + 1) = parabolicModification
      (spatialBox (F.lo (ι j)) (F.hi (ι j)) ×ˢ Ioc b c) (v j) (s j) := rfl
  obtain ⟨hordered, hdata⟩ := schwarz_iterates_order hn p ν Λ A F b c hbc Θ hc v ι s
    hrec (fun j => hsolve (ι j) (states j)) hstep u hu hv₀ hw₀ hv₀u
  obtain ⟨M, hM⟩ := hbu
  have hcompact : IsCompact (closure U) := by
    change IsCompact (closure (F.base ×ˢ Ioo b c))
    rw [closure_prod_eq, closure_Ioo hbc.ne, FittedBoxes.base, closure_iUnion_of_finite]
    exact (isCompact_iUnion fun j =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo j) (F.hi j)).prod
      isCompact_Icc
  obtain ⟨L, hL⟩ := hcompact.exists_bound_of_continuousOn hv₀
  have hbounded : ∃ C : ℝ, ∀ j y, y ∈ U → |v j y| ≤ C := by
    refine ⟨max L M, fun j y hy => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlow : -L ≤ v₀ y :=
        (abs_le.mp (by simpa only [Real.norm_eq_abs] using hL y (subset_closure hy))).1
      exact (neg_le_neg (le_max_left L M)).trans (hlow.trans ((hordered y hy).1 (Nat.zero_le j)))
    · have hhigh : (v j y : EReal) ≤ (M : EReal) :=
        ((hordered y hy).2 j).trans (hM y (hc (subset_closure hy))).2
      exact (EReal.coe_le_coe_iff.mp hhigh).trans (le_max_right L M)
  obtain ⟨w, hwlim, hwc, hwsol, hwtrace⟩ := schwarz_homogeneous_limit hn p ν Λ A F b c hbc v ι s
    hrec (fun j => hsolve (ι j) (states j)) hstep hbounded
    (fun y hy => (hordered y hy).1) hdata hv₀ hw₀
  have hwu : (w z : EReal) ≤ u z := le_of_tendsto
    (continuous_coe_real_ereal.continuousAt.tendsto.comp (hwlim.tendsto_at hz))
    (Eventually.of_forall (hordered z hz).2)
  obtain ⟨d, hzd, hdc⟩ := exists_between hz.2.2
  have hbd := hz.2.1.trans hzd
  let V := spaceTimeCylinder F.base b d
  let W := parabolicModification U v₀ w
  have hV : IsOpen V := hD.prod isOpen_Ioo
  have hVU : V ⊆ U := Set.prod_mono_right (Ioo_subset_Ioo_right hdc.le)
  have hW : ContinuousOn W (closure V) :=
    schwarz_continuous_on_shortening hD hbd hdc hwc hv₀ hwtrace
  have hWEq : EqOn W w U := fun y hy => by
    exact piecewise_eq_of_mem U w v₀ hy
  have hWsol := schwarz_solution_congr hV (hwsol.restrict hV hVU) (hWEq.mono hVU)
  have hshift : PParabolic.Coefficient.IsWeakSolution p A V (fun y => h y - δ) := by
    simpa only [sub_eq_add_neg] using (hsol.restrict hV hVU).add_const (-δ)
  have hboundary : ∀ y ∈ parabolicBoundary F.base b d, h y - δ ≤ W y := by
    intro y hy
    have hyB : y ∈ parabolicBoundary F.base b c := by
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr ⟨hy.1, Icc_subset_Icc_right hdc.le hy.2⟩
    have hyU : y ∉ U := by
      intro hyU
      rcases hyB with ⟨_, hyb⟩ | ⟨hys, _⟩
      · exact hyU.2.1.ne (mem_singleton_iff.mp hyb).symm
      · exact ((hD.frontier_eq ▸ hys) : y.1 ∈ closure F.base \ F.base).2 hyU.1
    rw [show W y = v₀ y from piecewise_eq_of_notMem U w v₀ hyU]
    exact hseed y hyB
  have horder := continuous_weak_cylinder_order hn p ν Λ A F b d hbd W (fun y => h y - δ) hW
    ((hh.mono (closure_mono hVU)).sub continuousOn_const)
    (isWeakSolution_iff_super_and_sub.mp hWsol).1 (isWeakSolution_iff_super_and_sub.mp hshift).2
    hboundary z (subset_closure (show z ∈ V from ⟨hz.1, hz.2.1, hzd⟩))
  rw [hWEq hz] at horder
  have haz : a ≤ w z := (sub_sub_cancel (h z) a) ▸ horder
  exact (not_le_of_gt ha) ((EReal.coe_le_coe haz).trans hwu)

/-- In dimension at least one, take bounded structural subparabolic and superparabolic competitors
on a Perron domain containing the closed fitted cylinder. A continuous parabolic boundary datum
between the lower competitor and the shifted upper competitor yields a continuous weak solution
between the same bounds inside the cylinder. -/
public theorem exists_signed_cylinder_squeeze {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (Θ : PerronDomain n)
    (hc : closure (spaceTimeCylinder F.base b c) ⊆ Θ.carrier)
    (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (ε c₀ : ℝ) (hc₀ : c₀ < ε) (g : C((parabolicBoundary F.base b c), ℝ))
    (hg : ∀ z : (parabolicBoundary F.base b c),
      v z ≤ (g z : EReal) ∧ (g z : EReal) ≤ u z + (c₀ : EReal)) :
    ∃ h : (Space n × ℝ → ℝ), ContinuousOn h (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) h ∧
      (∀ z : (parabolicBoundary F.base b c), h z = g z) ∧
      ∀ z ∈ (spaceTimeCylinder F.base b c),
        v z ≤ (h z : EReal) ∧ (h z : EReal) ≤ u z + (c₀ : EReal) ∧
          u z + (c₀ : EReal) < u z + (ε : EReal) := by
  obtain ⟨h, hh, hsol, htrace⟩ := exists_continuous_fitted_dirichlet hn p ν Λ A F b c hbc g
  have hshift : PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c)
      (fun z => h z - c₀) := by
    simpa only [sub_eq_add_neg] using hsol.add_const (-c₀)
  have hupper := fitted_cylinder_superparabolic_comparison hn p ν Λ A F b c hbc Θ hc
    u (fun z => h z - c₀) hu hbu (hh.sub continuousOn_const) hshift (by
      intro z hz
      rw [EReal.coe_sub, htrace ⟨z, hz⟩]
      exact EReal.sub_le_of_le_add (hg ⟨z, hz⟩).2)
  have hbNeg : BoundedCompetitor Θ.carrier (-v) := by
    obtain ⟨M, hM⟩ := hbv
    refine ⟨M, fun z hz => ⟨?_, ?_⟩⟩
    · simpa only [Pi.neg_apply, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hM z hz).2
    · simpa only [Pi.neg_apply, EReal.coe_neg, neg_neg] using
        EReal.neg_le_neg_iff.mpr (hM z hz).1
  have hneg : PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) (-h) := by
    simpa only [neg_zero] using hsol.neg (ν := ν) (Λ := Λ)
  have hlower := fitted_cylinder_superparabolic_comparison hn p ν Λ A F b c hbc Θ hc
    (-v) (-h) hv hbNeg hh.neg hneg (by
      intro z hz
      rw [Pi.neg_apply, Pi.neg_apply, htrace ⟨z, hz⟩, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hg ⟨z, hz⟩).1)
  refine ⟨h, hh, hsol, htrace, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · exact EReal.neg_le_neg_iff.mp (by simpa only [Pi.neg_apply, EReal.coe_neg] using hlower z hz)
  · have hzupper := hupper z hz
    rw [EReal.coe_sub] at hzupper
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c₀))
      (.inl (EReal.coe_ne_top c₀))).mp hzupper
  · obtain ⟨M, hM⟩ := hbu
    have hbound := hM z (hc (subset_closure hz))
    have hreal := EReal.coe_toReal
      (hbound.2.trans_lt (EReal.coe_lt_top M)).ne
      ((EReal.bot_lt_coe (-M)).trans_le hbound.1).ne'
    rw [← hreal]
    exact EReal.add_lt_add_left_coe (EReal.coe_lt_coe_iff.mpr hc₀) _

/-- A signed squeeze at the first positive discrepancy gives full-frontier comparison. -/
private theorem bounded_comparison_of_frontier_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : PerronDomain n) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val)) :
    ∀ z : Θ.carrier, v z ≤ u z := by
  intro z₀
  apply le_of_not_gt
  intro hbad
  obtain ⟨F, b, c, ε, η, hbc, hη, hclosure, ⟨z, hz, hgap⟩, g, hg⟩ :=
    exists_first_bad_cylinder hn p ν Λ A Θ u v hu hv hbu hbv hfront z₀ hbad
  obtain ⟨h, _, _, _, hsqueeze⟩ :=
    exists_signed_cylinder_squeeze hn p ν Λ A F b c hbc Θ hclosure u v hu hv
      hbu hbv ε η hη g hg
  obtain ⟨hvh, hhu, hlt⟩ := hsqueeze z hz
  exact (not_lt_of_ge hgap) (hvh.trans_lt (hhu.trans_lt hlt))

set_option linter.unusedVariables false in
/-- Bounded full-frontier comparison in the lower exponent range. -/
public theorem bounded_comparison_first_bad_time {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : PerronDomain n) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (hp : p.val ≤ ((2 : ℝ) * n / (n + 2))) (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val)) :
    ∀ z : Θ.carrier, v z ≤ u z :=
  bounded_comparison_of_frontier_order hn p Θ ν Λ A u v hu hv hbu hbv hfront

set_option linter.unusedVariables false in
/-- The higher-range comparison and continuous auxiliaries for the same coefficient field. -/
public theorem kkp_higher_range_comparison_and_auxiliaries {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (hp : ((2 : ℝ) * n / (n + 2)) < p.val) :
    (∀ (Θ : PerronDomain n) (u v : Space n × ℝ → EReal)
      (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
      (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
      (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
      (hfront : ∀ ζ : frontier Θ.carrier,
        limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val)),
      ∀ z : Θ.carrier, v z ≤ u z) ∧
    (∀ (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (g : C((parabolicBoundary F.base b c), ℝ)),
      ∃ u : (Space n × ℝ → ℝ), ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
        PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) u ∧
        ∀ z : (parabolicBoundary F.base b c), u z = g z) ∧
    (∀ (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (ψ : (Space n × ℝ → ℝ)),
      ContinuousOn ψ (closure (spaceTimeCylinder F.base b c)) →
      ∃ u : (Space n × ℝ → ℝ), ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
        PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u ∧
        (∀ z ∈ (spaceTimeCylinder F.base b c), ψ z ≤ u z) ∧
        EqOn u ψ (parabolicBoundary F.base b c) ∧
        PParabolic.Coefficient.IsWeakSolution p A
          ((spaceTimeCylinder F.base b c) ∩ {z | ψ z < u z}) u) :=
  ⟨fun Θ => bounded_comparison_of_frontier_order hn p Θ ν Λ A,
    exists_continuous_fitted_dirichlet hn p ν Λ A, exists_continuous_lower_obstacle hn p ν Λ A⟩

/-- Bounded full-frontier comparison above the threshold `2n / (n + 2)`. -/
public theorem bounded_comparison_higher_range {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : PerronDomain n) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (hp : ((2 : ℝ) * n / (n + 2)) < p.val) (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val)) :
    ∀ z : Θ.carrier, v z ≤ u z :=
  (kkp_higher_range_comparison_and_auxiliaries hn p ν Λ A hp).1 Θ u v hu hv hbu hbv hfront

/-- Bounded full-frontier comparison across both exponent ranges in
`thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
public theorem bounded_comparison_range_split {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : PerronDomain n) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val)) :
    ∀ z : Θ.carrier, v z ≤ u z := by
  rcases lt_or_ge ((2 : ℝ) * n / (n + 2)) p.val with hp | hp
  · exact bounded_comparison_higher_range hn p Θ ν Λ A hp u v hu hv hbu hbv hfront
  · exact bounded_comparison_first_bad_time hn p Θ ν Λ A hp u v hu hv hbu hbv hfront

/-- Bounded subparabolic and superparabolic competitors are ordered in the domain
when their limits are ordered on the full frontier. -/
public theorem bounded_coefficient_comparison {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : PerronDomain n) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (u v : Space n × ℝ → EReal)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier v)
    (hbu : BoundedCompetitor Θ.carrier u) (hbv : BoundedCompetitor Θ.carrier v)
    (hfront : ∀ ζ : frontier Θ.carrier,
      limsup v (𝓝[Θ.carrier] ζ.val) ≤ liminf u (𝓝[Θ.carrier] ζ.val)) :
    ∀ z : Θ.carrier, v z ≤ u z :=
  bounded_comparison_range_split hn p Θ ν Λ A u v hu hv hbu hbv hfront

end PParabolic.Coefficient.Internal
