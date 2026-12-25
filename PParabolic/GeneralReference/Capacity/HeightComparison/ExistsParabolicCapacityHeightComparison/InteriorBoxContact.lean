/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.API.ExponentGuards
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Analysis.Geometry.Rectangles
import PParabolic.Boundary.Regular.BarrierCharacterization
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.BoxUnionLiftedSolutionFamilies
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CompactObstacle
import PParabolic.Supersolutions.Majorants
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.BalayageOrder
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Proof-specific finite-box contact and annular barrier estimates for the capacity comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem ramp_continuous (l h : ℝ) :
    Continuous (fun t : ℝ => max 0 (min 1 ((t-l)/(h-l)))) := by
  have h0 : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have h1 : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hlin : Continuous (fun t : ℝ => (t-l)/(h-l)) := by fun_prop
  exact h0.max (h1.min hlin)

private theorem ramp_zero_of_le {l h t : ℝ} (hlh : l < h) (ht : t ≤ l) :
    max 0 (min 1 ((t-l)/(h-l))) = 0 := by
  have hdiv : (t-l)/(h-l) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hlh.le)
  rw [min_eq_right (hdiv.trans (by norm_num)), max_eq_left hdiv]

private theorem ramp_one_of_ge {l h t : ℝ} (hlh : l < h) (ht : h ≤ t) :
    max 0 (min 1 ((t-l)/(h-l))) = 1 := by
  have hd : 0 < h-l := sub_pos.mpr hlh
  have hq : 1 ≤ (t-l)/(h-l) := (le_div_iff₀ hd).2 (by linarith)
  rw [min_eq_left hq]
  norm_num

private theorem ramp_bounds (l h t : ℝ) :
    0 ≤ max 0 (min 1 ((t-l)/(h-l))) ∧ max 0 (min 1 ((t-l)/(h-l))) ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Construct the local rectangular-annulus barrier -/

private theorem box_annular_barrier {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (s T τ : ℝ)
    (hs : d.bottom < s) (hsτ : s < τ) (hτT : τ < T)
    (lo hi : Space n)
    (hCInterior : (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)))).Nonempty)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆ d.compactSet) :
    ∃ (dlo dhi : Space n) (w : Space n × ℝ → ℝ),
      (∀ i, dlo i < dhi i) ∧
      (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
      closure (Analysis.Comparison.spatialBox dlo dhi) ⊆ d.domain.carrier ∧
      Analysis.HasLipschitzBoundary
        (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
          (fun i : Fin n => Icc (lo i) (hi i))) ∧
      let C := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
      let G := Analysis.Comparison.spatialBox dlo dhi \ C
      ContinuousOn w (closure G ×ˢ Icc s (T+1)) ∧
      IsWeakSolution p (G ×ˢ Ioo s (T+1)) w ∧
      (∀ x ∈ closure G, w (x,s) = 0) ∧
      (∀ x ∈ frontier G, x ∈ C → ∀ t ∈ Icc s (T+1),
        w (x,t) = d.height * max 0 (min 1 ((t-s)/(τ-s)))) ∧
      (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Icc s (T+1), w (x,t) = 0) := by
  classical
  obtain ⟨dlo, dhi, houter, hcontain, hdomain⟩ :=
    PParabolic.Analysis.exists_larger_rectangle_subset d s T (hsτ.trans hτT) lo hi hCInterior hbox
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  let D1 : Set (Space n) := Analysis.Comparison.spatialBox dlo dhi
  let G : Set (Space n) := D1 \ C
  have hside : ∀ i, lo i < hi i := PParabolic.Analysis.side_lengths_pos_of_interior_nonempty lo hi hCInterior
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hD1open : IsOpen D1 := Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hCeq : Dirichlet.Internal.Comparison.closedCoordinateBox lo hi = C := by
    ext x
    change (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ↔
      (∀ i ∈ Set.univ, x i ∈ Icc (lo i) (hi i))
    simp only [mem_univ, true_implies, mem_Icc]
  have hGeq : Dirichlet.Internal.Comparison.rectangularAnnulus dlo dhi lo hi = G := by
    change (D1 \ Dirichlet.Internal.Comparison.closedCoordinateBox lo hi) = G
    rw [hCeq]
  have hGlipRect := Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary
    hn dlo dhi lo hi houter hside hcontain
  have hGlip : Analysis.HasLipschitzBoundary G := by
    rw [← hGeq]
    exact hGlipRect
  have hD1Q : closure D1 ×ˢ Icc s (T+1) ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    exact ⟨hdomain hz.1, hs.trans_le hz.2.1⟩
  have hdir := Dirichlet.Internal.Comparison.rectangularAnnulus_dirichlet_source
    hn p (Or.inr hp) dlo dhi lo hi houter hside hcontain s (T+1) (by linarith)
  have hdir' := hdir
  dsimp only at hdir'
  rw [hGeq] at hdir'
  have hCsubsetD1 : C ⊆ D1 := by
    intro x hx
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    have hxi := hx i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hcontain i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hcontain i).2⟩
  obtain ⟨η, L, hηlip, hηcompact, hηsupport, hηbounds, hηnear⟩ :=
    Supersolutions.Internal.Comparison.compact_spatial_cutoff
      (isCompact_univ_pi (fun _ => isCompact_Icc)) hD1open hCsubsetD1
  have hηcont : Continuous η := hηlip.continuous
  have hηone (x : Space n) (hx : x ∈ C) : η x = 1 :=
    (hηnear x hx).self_of_nhds
  have hηzero (x : Space n) (hx : x ∉ D1) : η x = 0 := by
    by_contra hne
    have hxSupport : x ∈ Function.support η := hne
    have hxTsupport : x ∈ tsupport η := subset_closure hxSupport
    exact hx (hηsupport hxTsupport)
  let χ : ℝ → ℝ := fun t => max 0 (min 1 ((t-s)/(τ-s)))
  let data : Space n × ℝ → ℝ := fun z => d.height * χ z.2 * η z.1
  have hχcont : Continuous χ := by
    dsimp [χ]
    exact ramp_continuous s τ
  have hdataCont : Continuous data := by
    dsimp [data]
    exact continuous_const.mul (hχcont.comp continuous_snd) |>.mul (hηcont.comp continuous_fst)
  let K : Set (Space n × ℝ) := closure G ×ˢ Icc s (T+1)
  let P : Set (Space n × ℝ) := (closure G ×ˢ {s}) ∪ (frontier G ×ˢ Icc s (T+1))
  let f : C(P, ℝ) := ⟨fun z => data z.val, hdataCont.comp continuous_subtype_val⟩
  have hdirBoundary := hdir'.1 f
  obtain ⟨w, hwcont, hwWeak, hwtrace, _⟩ := hdirBoundary
  have hwBottom : ∀ x ∈ closure G, w (x,s) = 0 := by
    intro x hx
    have hP : (x,s) ∈ P := Or.inl ⟨hx, rfl⟩
    have h := hwtrace (x,s) hP
    change w (x,s) = d.height * χ s * η x at h
    have hχs : χ s = 0 := ramp_zero_of_le hsτ le_rfl
    rw [hχs] at h
    simpa [data] using h
  have hfront : ∀ x ∈ frontier G, x ∈ C ∨ x ∈ frontier D1 := by
    intro x hx
    have hGsub : G ⊆ D1 := fun _ h => h.1
    have hxclD : x ∈ closure D1 := closure_mono hGsub (frontier_subset_closure hx)
    rw [hGopen.frontier_eq] at hx
    by_cases hxC : x ∈ C
    · exact Or.inl hxC
    · have hxD : x ∉ D1 := by
        intro h
        exact hx.2 ⟨h, hxC⟩
      exact Or.inr (by rw [hD1open.frontier_eq]; exact ⟨hxclD, hxD⟩)
  have hWone (x : Space n) (hx : x ∈ C) : η x = 1 := hηone x hx
  have hWzero (x : Space n) (hx : x ∈ frontier D1) : η x = 0 := by
    have hxnotD : x ∉ D1 := by
      rw [hD1open.frontier_eq] at hx
      exact hx.2
    exact hηzero x hxnotD
  have hWinner : ∀ x ∈ frontier G, x ∈ C → ∀ t ∈ Icc s (T+1),
      w (x,t) = d.height * χ t := by
    intro x hx hxC t ht
    have hP : (x,t) ∈ P := Or.inr ⟨hx, ht⟩
    have h := hwtrace (x,t) hP
    change w (x,t) = data (x,t) at h
    have hval : data (x,t) = d.height * χ t := by simp [data, hWone x hxC]
    rw [hval] at h
    exact h
  have hWouter : ∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Icc s (T+1), w (x,t) = 0 := by
    intro x hx hxC t ht
    have hxD : x ∈ frontier D1 := (hfront x hx).resolve_left hxC
    have hP : (x,t) ∈ P := Or.inr ⟨hx, ht⟩
    have h := hwtrace (x,t) hP
    change w (x,t) = data (x,t) at h
    have hval : data (x,t) = 0 := by simp [data, hWzero x hxD]
    rw [hval] at h
    exact h
  refine ⟨dlo, dhi, w, houter, hcontain, hdomain, ?_⟩
  dsimp only [C, G]
  exact ⟨hGlip, hwcont, hwWeak, hwBottom, hWinner, hWouter⟩

private theorem annular_majorant_comparison {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (s T τ : ℝ)
    (_hs : d.bottom < s) (hsτ : s < τ) (hτT : τ < T)
    (lo hi dlo dhi : Space n)
    (_houter : ∀ i, dlo i < dhi i)
    (_hcontain : ∀ i, dlo i < lo i ∧ hi i < dhi i)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆ d.compactSet)
    (hD1Q : closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc s (T+1) ⊆
      GeneralReference.continuation d.domain d.bottom)
    (w : Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w
      (closure (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
        (fun i : Fin n => Icc (lo i) (hi i))) ×ˢ Icc s (T+1)))
    (hwWeak : IsWeakSolution p
      ((Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
        (fun i : Fin n => Icc (lo i) (hi i))) ×ˢ Ioo s (T+1)) w)
    (hWbottom : ∀ x ∈ closure (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i))), w (x,s) = 0)
    (hWinner : ∀ x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) →
      ∀ t ∈ Icc s (T+1), w (x,t) = d.height * max 0 (min 1 ((t-s)/(τ-s))))
    (hWouter : ∀ x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i))),
      x ∉ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) →
      ∀ t ∈ Icc s (T+1), w (x,t) = 0) :
    ∀ v : Space n × ℝ → EReal,
      v ∈ Supersolutions.Comparison.pointwiseMajorants p
        (GeneralReference.continuation d.domain d.bottom)
        (GeneralReference.compactObstacle d).function →
      ∀ z : Space n × ℝ,
        z ∈ (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
          (fun i : Fin n => Icc (lo i) (hi i))) ×ˢ Ioo s T →
        (w z : EReal) ≤ v z := by
  classical
  let Q := GeneralReference.continuation d.domain d.bottom
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  let D1 := Analysis.Comparison.spatialBox dlo dhi
  let G : Set (Space n) := D1 \ C
  let V : Set (Space n × ℝ) := G ×ˢ Ioo s (T+1)
  let K : Set (Space n × ℝ) := closure G ×ˢ Icc s (T+1)
  have hD1open : IsOpen D1 := Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hGsubsetD1 : G ⊆ D1 := fun _ hx => hx.1
  have hclosureG : closure G ⊆ closure D1 := closure_mono hGsubsetD1
  have hGcompact : IsCompact (closure G) :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).of_isClosed_subset
      isClosed_closure hclosureG
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hGcompact.prod isCompact_Icc
  have hVsubsetK : V ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx, ht⟩
    exact ⟨subset_closure hx, ht.1.le, ht.2.le⟩
  have hVopen : IsOpen V := by
    dsimp [V]
    exact hGopen.prod isOpen_Ioo
  have hVbounded : Bornology.IsBounded V := hKcompact.isBounded.subset hVsubsetK
  have hUQ : V ⊆ Q := by
    intro z hz
    have hzK : z ∈ K := hVsubsetK hz
    exact hD1Q ⟨hclosureG hzK.1, ⟨hzK.2.1, hzK.2.2⟩⟩
  have hKQ : K ⊆ Q := by
    intro z hz
    exact hD1Q ⟨hclosureG hz.1, hz.2⟩
  have hclosureV : closure V = K := by
    dsimp [V, K]
    rw [closure_prod_eq, closure_Ioo (by linarith : s < T+1).ne]
  have hwcontK : ContinuousOn w K := by
    dsimp [K, G, C]
    exact hwcont
  have hwusc : UpperSemicontinuousOn (fun z => (w z : EReal)) K :=
    (continuous_coe_real_ereal.comp_continuousOn hwcontK).upperSemicontinuousOn
  have hwcontV : ContinuousOn w V := hwcontK.mono hVsubsetK
  have hwWeakSub : IsWeakSubsolution p V w := by
    rcases hwWeak with ⟨hlocal, H, hH, heq⟩
    exact ⟨hlocal, H, hH, fun φ _ => (heq φ).le⟩
  have hwSub : IsSubparabolic p V (fun z => (w z : EReal)) :=
    Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic
      hn p V hVopen w hwcontV hwWeakSub
  intro v hv z hz
  have hzV : z ∈ V := by
    change z.1 ∈ G ∧ z.2 ∈ Ioo s (T+1)
    exact ⟨hz.1, ⟨hz.2.1, lt_trans hz.2.2 (by linarith)⟩⟩
  have hzT : z.2 < T := hz.2.2
  have hvV : IsSuperparabolic p V v :=
    PParabolic.IsSuperparabolic.restrict_open hv.1 hVopen hUQ
  have hbd : ∀ ζ ∈ frontier V, ζ.2 < T →
      ⊥ < Filter.liminf v (𝓝[V] ζ) ∧
      Filter.limsup (fun y => (w y : EReal)) (𝓝[V] ζ) < ⊤ ∧
      Filter.limsup (fun y => (w y : EReal)) (𝓝[V] ζ) ≤ Filter.liminf v (𝓝[V] ζ) := by
    intro ζ hζ hζT
    rcases ζ with ⟨x,t⟩
    rw [hVopen.frontier_eq] at hζ
    have hζK : (x,t) ∈ K := by rw [← hclosureV]; exact hζ.1
    have hζQ : (x,t) ∈ Q := hKQ hζK
    have htime := hζK.2
    have hvNonneg : 0 ≤ v (x,t) := (hv.2 (x,t) hζQ).1
    have hvLiminf : v (x,t) ≤ Filter.liminf v (𝓝[V] (x,t)) :=
      lowerSemicontinuousWithinAt_iff_le_liminf.mp
        ((hv.1.1 (x,t) hζQ).mono hUQ)
    have hpos : ⊥ < Filter.liminf v (𝓝[V] (x,t)) :=
      (EReal.bot_lt_coe 0).trans_le (hvNonneg.trans hvLiminf)
    have hwLimsup : Filter.limsup (fun y => (w y : EReal)) (𝓝[V] (x,t)) ≤
        (w (x,t) : EReal) :=
      upperSemicontinuousWithinAt_iff_limsup_le.mp
        ((hwusc (x,t) hζK).mono hVsubsetK)
    have hwFinite : Filter.limsup (fun y => (w y : EReal)) (𝓝[V] (x,t)) < ⊤ :=
      hwLimsup.trans_lt (EReal.coe_lt_top (w (x,t)))
    have hwBoundary : (w (x,t) : EReal) ≤ v (x,t) := by
      by_cases hbottom : t = s
      · subst t
        rw [hWbottom x hζK.1]
        exact hvNonneg
      · have hstime : s < t := lt_of_le_of_ne htime.1 (Ne.symm hbottom)
        have hnotVx : x ∉ G := by
          intro hx
          exact hζ.2 ⟨hx, ⟨hstime, lt_trans hζT (by linarith)⟩⟩
        have hxfront : x ∈ frontier G := by
          rw [hGopen.frontier_eq]
          exact ⟨hζK.1, hnotVx⟩
        by_cases hxC : x ∈ C
        · have hw := hWinner x hxfront hxC t ⟨htime.1, htime.2⟩
          have hcompact : (x,t) ∈ d.compactSet :=
            hbox ⟨hxC, ⟨htime.1, hζT.le⟩⟩
          have hmajor := (hv.2 (x,t) hζQ).2
          have hψ : (GeneralReference.compactObstacle d).function (x,t) = d.height := by
            simp [GeneralReference.compactObstacle, hcompact]
          rw [hψ] at hmajor
          have hχ := ramp_bounds s τ t
          have hmul : d.height * max 0 (min 1 ((t-s)/(τ-s))) ≤ d.height := by
            calc
              d.height * max 0 (min 1 ((t-s)/(τ-s))) ≤ d.height * 1 :=
                mul_le_mul_of_nonneg_left hχ.2 d.height_pos.le
              _ = d.height := mul_one _
          rw [hw]
          exact (EReal.coe_le_coe_iff.mpr hmul).trans hmajor
        · have hw := hWouter x hxfront hxC t ⟨htime.1, htime.2⟩
          rw [hw]
          exact hvNonneg
    exact ⟨hpos, hwFinite, (hwLimsup.trans hwBoundary).trans hvLiminf⟩
  have hcmp := Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
    hn p (Or.inr hp) V hVopen hVbounded v (fun y => (w y : EReal)) hvV hwSub T hbd
    z hzV hzT
  exact hcmp

private theorem box_boundary_contact {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (s T : ℝ)
    (hs : d.bottom < s) (_hsT : s < T)
    (lo hi : Space n)
    (hCInterior : (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)))).Nonempty)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆ d.compactSet)
    (x : Space n) (hxC : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)))
    (hxnotInt : x ∉ interior (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))))
    (t : ℝ) (ht : t ∈ Ioo s T) :
    GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
      ⟨(x,t), by
        change x ∈ d.domain.carrier ∧ d.bottom < t
        have hcompact : (x,t) ∈ d.compactSet := hbox ⟨hxC, ⟨ht.1.le, ht.2.le⟩⟩
        exact ⟨(d.subset hcompact).1, lt_trans hs ht.1⟩⟩ = (d.height : EReal) := by
  classical
  let τ : ℝ := (s+t)/2
  have hsτ : s < τ := by dsimp [τ]; linarith [ht.1]
  have hτt : τ < t := by dsimp [τ]; linarith [ht.1]
  have hτT : τ < T := hτt.trans ht.2
  have hamp : 0 < d.height := d.height_pos
  obtain ⟨dlo, dhi, w, houter, hcontain, hdomain, _hGlip, hwcont, hwWeak,
      hWbottom, hWinner, hWouter⟩ :=
    box_annular_barrier hn p hp d s T τ hs hsτ hτT lo hi hCInterior hbox
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  let D1 : Set (Space n) := Analysis.Comparison.spatialBox dlo dhi
  let G : Set (Space n) := D1 \ C
  let Q : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let K : Set (Space n × ℝ) := closure G ×ˢ Icc s (T+1)
  have hD1open : IsOpen D1 := Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hD1Q : closure D1 ×ˢ Icc s (T+1) ⊆ Q := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hdomain hz.1, lt_of_lt_of_le hs hz.2.1⟩
  have hGsubsetD1 : G ⊆ D1 := fun _ hz => hz.1
  have hclosureG : closure G ⊆ closure D1 := closure_mono hGsubsetD1
  have hKcompact : IsCompact K := by
    have hGcompact : IsCompact (closure G) :=
      (Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).of_isClosed_subset
        isClosed_closure hclosureG
    dsimp [K]
    exact hGcompact.prod isCompact_Icc
  have hWcontK : ContinuousOn w K := by
    dsimp [K, G, C]
    exact hwcont
  have hUC : UniformContinuousOn w K := hKcompact.uniformContinuousOn_of_continuous hWcontK
  have hfront : x ∈ frontier G :=
    PParabolic.Analysis.mem_frontier_of_mem_rectangle_boundary lo hi dlo dhi x houter hcontain hxC hxnotInt
  have htime : t ∈ Icc s (T+1) :=
    ⟨ht.1.le, (lt_trans ht.2 (by linarith)).le⟩
  have hzK : (x,t) ∈ K := ⟨frontier_subset_closure hfront, htime⟩
  have htrace : w (x,t) = d.height := by
    rw [hWinner x hfront hxC t htime, ramp_one_of_ge hsτ hτt.le]
    ring
  have hWnear : ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, 0 < r ∧
        Analysis.Internal.Comparison.spaceTimeBall (x,t) r ⊆ D1 ×ˢ Ioo s T ∧
        ∀ y ∈ Analysis.Internal.Comparison.spaceTimeBall (x,t) r,
          (d.height-ε : ℝ) ≤
            Supersolutions.Comparison.pointwiseReduction p Q
              (GeneralReference.compactObstacle d).function y := by
    intro ε hε
    obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    have hOopen : IsOpen (D1 ×ˢ Ioo s T) := hD1open.prod isOpen_Ioo
    have hOmem : (x,t) ∈ D1 ×ˢ Ioo s T := by
      have hxD1 : x ∈ D1 := by
        change ∀ i, dlo i < x i ∧ x i < dhi i
        intro i
        have hxi := hxC i (mem_univ i)
        exact ⟨lt_of_lt_of_le (hcontain i).1 hxi.1,
          lt_of_le_of_lt hxi.2 (hcontain i).2⟩
      exact ⟨hxD1, ht⟩
    have hnear : Metric.ball (x,t) δ ∩ (D1 ×ˢ Ioo s T) ∈ 𝓝 (x,t) :=
      Filter.inter_mem (Metric.ball_mem_nhds (x,t) hδ) (hOopen.mem_nhds hOmem)
    obtain ⟨r, hr, hball⟩ :=
      Analysis.Internal.Comparison.spaceTimeBall_small (x,t) hnear
    have hballQ : Analysis.Internal.Comparison.spaceTimeBall (x,t) r ⊆ Q := by
      intro y hy
      have hyO : y ∈ D1 ×ˢ Ioo s T := (hball hy).2
      exact hD1Q ⟨subset_closure hyO.1,
        ⟨hyO.2.1.le, (lt_trans hyO.2.2 (by linarith)).le⟩⟩
    refine ⟨r, hr, ?_, ?_⟩
    · intro y hy
      exact (hball hy).2
    intro y hy
    have hyO : y ∈ D1 ×ˢ Ioo s T := (hball hy).2
    have hyQ : y ∈ Q := hD1Q ⟨subset_closure hyO.1,
      ⟨hyO.2.1.le, (lt_trans hyO.2.2 (by linarith)).le⟩⟩
    by_cases hyC : y.1 ∈ C
    · have hcompact : y ∈ d.compactSet :=
        hbox ⟨hyC, ⟨hyO.2.1.le, hyO.2.2.le⟩⟩
      have hraw : (d.height : EReal) ≤
          Supersolutions.Comparison.pointwiseReduction p Q
            (GeneralReference.compactObstacle d).function y := by
        change (d.height : EReal) ≤
          ⨅ v : Supersolutions.Comparison.pointwiseMajorants p Q
            (GeneralReference.compactObstacle d).function, v.val y
        apply le_iInf
        intro v
        have hmajor := (v.property.2 y hyQ).2
        have hobs : (GeneralReference.compactObstacle d).function y = d.height := by
          simp [GeneralReference.compactObstacle, hcompact]
        rw [hobs] at hmajor
        exact hmajor
      exact (EReal.coe_le_coe_iff.mpr (by linarith : d.height-ε ≤ d.height)).trans hraw
    · have hyG : y.1 ∈ G := ⟨hyO.1, hyC⟩
      have hraw : (w y : EReal) ≤
          Supersolutions.Comparison.pointwiseReduction p Q
            (GeneralReference.compactObstacle d).function y := by
        change (w y : EReal) ≤
          ⨅ v : Supersolutions.Comparison.pointwiseMajorants p Q
            (GeneralReference.compactObstacle d).function, v.val y
        apply le_iInf
        intro v
        exact annular_majorant_comparison hn p hp d s T τ hs hsτ hτT lo hi dlo dhi
          houter hcontain hbox hD1Q w hwcont hwWeak hWbottom hWinner hWouter
          v.val v.property y ⟨hyG, hyO.2⟩
      have hyK : y ∈ K := ⟨subset_closure hyG, ⟨hyO.2.1.le,
        (lt_trans hyO.2.2 (by linarith)).le⟩⟩
      have hdist : dist (x,t) y < δ := by
        simpa only [Metric.mem_ball, dist_comm] using (hball hy).1
      have herr := hδw (x,t) hzK y hyK hdist
      have herr' : |w (x,t) - w y| < ε := by
        simpa only [Real.dist_eq] using herr
      have hreal : d.height-ε ≤ w y := by
        rw [htrace] at herr'
        have hleft := (abs_lt.mp herr').2
        linarith
      exact (EReal.coe_le_coe_iff.mpr hreal).trans hraw
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      (d.height-ε : EReal) ≤
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨(x,t), by
            change x ∈ d.domain.carrier ∧ d.bottom < t
            have hcompact : (x,t) ∈ d.compactSet :=
              hbox ⟨hxC, ⟨ht.1.le, ht.2.le⟩⟩
            exact ⟨(d.subset hcompact).1, lt_trans hs ht.1⟩⟩ := by
    obtain ⟨r, hr, hballO, hraw⟩ := hWnear ε hε
    have hballQ : Analysis.Internal.Comparison.spaceTimeBall (x,t) r ⊆ Q := by
      intro y hy
      have hyO := hballO hy
      exact hD1Q ⟨subset_closure hyO.1,
        ⟨hyO.2.1.le, (lt_trans hyO.2.2 (by linarith)).le⟩⟩
    have hinf : (d.height-ε : EReal) ≤
        Analysis.Internal.Comparison.ballInfimum
          (Supersolutions.Comparison.pointwiseReduction p Q
            (GeneralReference.compactObstacle d).function) (x,t) r := by
      change (d.height-ε : EReal) ≤
        ⨅ y : Analysis.Internal.Comparison.spaceTimeBall (x,t) r,
          Supersolutions.Comparison.pointwiseReduction p Q
            (GeneralReference.compactObstacle d).function y
      apply le_iInf
      intro y
      exact hraw y.val y.property
    change (d.height-ε : EReal) ≤
      Analysis.Comparison.lowerRegularization Q
        (Supersolutions.Comparison.pointwiseReduction p Q
          (GeneralReference.compactObstacle d).function) (x,t)
    exact le_iSup_of_le ⟨r, hr, hballQ⟩ hinf
  let P := GeneralReference.balayage p d.domain d.bottom
    (GeneralReference.compactObstacle d) ⟨(x,t), by
      change x ∈ d.domain.carrier ∧ d.bottom < t
      have hcompact : (x,t) ∈ d.compactSet := hbox ⟨hxC, ⟨ht.1.le, ht.2.le⟩⟩
      exact ⟨(d.subset hcompact).1, lt_trans hs ht.1⟩⟩
  have hhalf : ((d.height/2 : ℝ) : EReal) ≤ P := by
    have h := hApprox (d.height/2) (half_pos hamp)
    have hcast : d.height-d.height/2 = d.height/2 := by ring
    change (d.height : EReal) - ((d.height/2 : ℝ) : EReal) ≤ P at h
    rw [← EReal.coe_sub, hcast] at h
    exact h
  have hupper : P ≤ (d.height : EReal) := by
    dsimp [P]
    exact PParabolic.GeneralReference.balayage_le_height_of_compactObstacle hn p hp d
      ⟨(x,t), by
        change x ∈ d.domain.carrier ∧ d.bottom < t
        have hcompact : (x,t) ∈ d.compactSet := hbox ⟨hxC, ⟨ht.1.le, ht.2.le⟩⟩
        exact ⟨(d.subset hcompact).1, lt_trans hs ht.1⟩⟩
  have hPnebot : P ≠ ⊥ := by
    intro hbot
    have hpositive : (⊥ : EReal) < ((d.height/2 : ℝ) : EReal) :=
      EReal.bot_lt_coe _
    rw [hbot] at hhalf
    exact (not_le_of_gt hpositive) hhalf
  have hPnetop : P ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hupper
  have hPcoe : ((P.toReal : ℝ) : EReal) = P := EReal.coe_toReal hPnetop hPnebot
  have hreal : d.height ≤ P.toReal := by
    by_contra hnot
    have hgap : 0 < d.height-P.toReal := sub_pos.mpr (lt_of_not_ge hnot)
    let ε : ℝ := (d.height-P.toReal)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlow := hApprox ε hε
    have hrealLow : d.height-ε ≤ P.toReal := by
      change (d.height-ε : EReal) ≤ P at hlow
      rw [← hPcoe] at hlow
      exact EReal.coe_le_coe_iff.mp hlow
    dsimp [ε] at hrealLow
    linarith
  have hlower : (d.height : EReal) ≤ P := by
    rw [← hPcoe]
    exact EReal.coe_le_coe_iff.mpr hreal
  exact le_antisymm hupper hlower

private theorem fixed_annulus_pre_top_collar {n : ℕ}
    (p : Exponent) (d : GeneralReference.CapacityDatum n) (s T : ℝ)
    (hs : d.bottom < s) (hsT : s < T)
    (lo hi dlo dhi : Space n)
    (houter : ∀ i, dlo i < dhi i)
    (hcontain : ∀ i, dlo i < lo i ∧ hi i < dhi i)
    (_hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆ d.compactSet)
    (hdomain : closure (Analysis.Comparison.spatialBox dlo dhi) ⊆ d.domain.carrier)
    (w : Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w
      (closure (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
        (fun i : Fin n => Icc (lo i) (hi i))) ×ˢ Icc s (T+1)))
    (hWinner : ∀ x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) →
      ∀ t ∈ Icc s (T+1),
        w (x,t) = d.height * max 0 (min 1 ((t-s)/(((s+T)/2)-s))))
    (hWleP : ∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
        (fun i : Fin n => Icc (lo i) (hi i))) ×ˢ Ioo s T →
      (w z.val : EReal) ≤ GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) z)
    (hcontact : ∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Ioo s T →
      GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) z = (d.height : EReal)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : Set (Space n), ∃ σ : ℝ,
      IsOpen N ∧
      Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ⊆ N ∧
      closure N ⊆ Analysis.Comparison.spatialBox dlo dhi ∧
      0 < σ ∧ s < T-σ ∧
      ∀ z : GeneralReference.continuation d.domain d.bottom,
        z.val ∈ N ×ˢ Ico (T-σ) T →
        ((d.height-ε : ℝ) : EReal) ≤ GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z := by
  classical
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  let D1 : Set (Space n) := Analysis.Comparison.spatialBox dlo dhi
  let G : Set (Space n) := D1 \ C
  let Q : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let K : Set (Space n × ℝ) := closure G ×ˢ Icc s (T+1)
  let τ : ℝ := (s+T)/2
  have hsτ : s < τ := by dsimp [τ]; linarith
  have hτT : τ < T := by dsimp [τ]; linarith
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hD1open : IsOpen D1 := Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCsubsetD1 : C ⊆ D1 := by
    intro x hx
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    have hxi := hx i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hcontain i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hcontain i).2⟩
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hGsubsetD1 : G ⊆ D1 := fun _ hx => hx.1
  have hclosureG : closure G ⊆ closure D1 := closure_mono hGsubsetD1
  have hKcompact : IsCompact K := by
    have hGcompact : IsCompact (closure G) :=
      (Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).of_isClosed_subset
        isClosed_closure hclosureG
    dsimp [K]
    exact hGcompact.prod isCompact_Icc
  have hwcontK : ContinuousOn w K := by
    dsimp [K, G, C]
    exact hwcont
  have hUC : UniformContinuousOn w K := hKcompact.uniformContinuousOn_of_continuous hwcontK
  obtain ⟨δD, hδD, hcthickD1⟩ :=
    hCcompact.exists_cthickening_subset_open hD1open hCsubsetD1
  intro ε hε
  obtain ⟨δw, hδw, hδwmod⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  let ρ : ℝ := min (δD/2) (δw/2)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by linarith) (by linarith)
  have hρD : ρ ≤ δD := by
    dsimp [ρ]
    exact (min_le_left _ _).trans (by linarith)
  have hρw : ρ < δw := by
    dsimp [ρ]
    exact (min_le_right _ _).trans_lt (by linarith)
  let σ : ℝ := (T-τ)/2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hτtop : τ < T-σ := by dsimp [σ]; linarith
  have hsTop : s < T-σ := hsτ.trans hτtop
  let N : Set (Space n) := interior C ∪ ⋃ x ∈ frontier C, Metric.ball x ρ
  have hNopen : IsOpen N := by
    dsimp [N]
    exact isOpen_interior.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hCsubsetN : C ⊆ N := by
    intro x hxC
    by_cases hxI : x ∈ interior C
    · exact Or.inl hxI
    · have hxF : x ∈ frontier C := by
        rw [hCclosed.frontier_eq]
        exact ⟨by simpa [hCclosed.closure_eq] using hxC, hxI⟩
      exact Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr
        ⟨hxF, Metric.mem_ball_self hρ⟩⟩)
  have hNsubsetCthick : N ⊆ Metric.cthickening δD C := by
    intro y hy
    rcases hy with hyI | hyF
    · exact Metric.self_subset_cthickening C (interior_subset hyI)
    · obtain ⟨x, hxF⟩ := mem_iUnion.mp hyF
      obtain ⟨hxC, hxy⟩ := mem_iUnion.mp hxF
      have hxC' : x ∈ C := by
        have hxcl : x ∈ closure C := frontier_subset_closure hxC
        simpa [hCclosed.closure_eq] using hxcl
      have hdist : dist y x ≤ ρ := by
        simpa only [dist_comm] using (Metric.mem_ball.mp hxy).le
      exact Metric.mem_cthickening_of_dist_le y x δD C hxC' (hdist.trans hρD)
  have hclosureN : closure N ⊆ Metric.cthickening δD C :=
    closure_minimal hNsubsetCthick Metric.isClosed_cthickening
  have hclosureND1 : closure N ⊆ D1 := hclosureN.trans hcthickD1
  have hD1Q : closure D1 ×ˢ Icc s (T+1) ⊆ Q := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hdomain hz.1, lt_of_lt_of_le hs hz.2.1⟩
  have hfrontCtoG : ∀ x ∈ frontier C, x ∈ frontier G := by
    intro x hxF
    have hxC : x ∈ C := by
      have hxcl : x ∈ closure C := frontier_subset_closure hxF
      simpa [hCclosed.closure_eq] using hxcl
    have hxnotI : x ∉ interior C := by
      rw [hCclosed.frontier_eq] at hxF
      exact hxF.2
    exact PParabolic.Analysis.mem_frontier_of_mem_rectangle_boundary lo hi dlo dhi x houter hcontain hxC hxnotI
  have hcollarW : ∀ y ∈ N, y ∉ C → ∀ t ∈ Ico (T-σ) T,
      d.height-ε ≤ w (y,t) := by
    intro y hyN hyC t ht
    rcases hyN with hyI | hyF
    · exact (hyC (interior_subset hyI)).elim
    · obtain ⟨x, hxF⟩ := mem_iUnion.mp hyF
      obtain ⟨hxBoundary, hyBall⟩ := mem_iUnion.mp hxF
      have hxC : x ∈ C := by
        have hxcl : x ∈ closure C := frontier_subset_closure hxBoundary
        simpa [hCclosed.closure_eq] using hxcl
      have hxG : x ∈ frontier G := hfrontCtoG x hxBoundary
      have htLower : τ < t := lt_of_lt_of_le hτtop ht.1
      have htIcc : t ∈ Icc s (T+1) :=
        ⟨(hsτ.trans htLower).le, (lt_trans ht.2 (by linarith)).le⟩
      have htrace := hWinner x hxG hxC t htIcc
      rw [ramp_one_of_ge hsτ htLower.le] at htrace
      have hdist : dist y x < ρ := by
        simpa only [Metric.mem_ball, dist_comm] using hyBall
      have hdistST : dist (y,t) (x,t) < δw := by
        have hdist' : dist (y,t) (x,t) < ρ := by simpa using hdist
        exact hdist'.trans hρw
      have hyD1 : y ∈ D1 := hclosureND1 (subset_closure (Or.inr hyF))
      have hyG : y ∈ G := ⟨hyD1, hyC⟩
      have hyK : (y,t) ∈ K := ⟨subset_closure hyG, htIcc⟩
      have hxK : (x,t) ∈ K := ⟨frontier_subset_closure hxG, htIcc⟩
      have hclose := hδwmod (y,t) hyK (x,t) hxK hdistST
      have hclose' : |w (y,t)-w (x,t)| < ε := by
        simpa only [Real.dist_eq] using hclose
      rw [htrace] at hclose'
      have hlow := (abs_lt.mp hclose').1
      linarith
  have hVopen : IsOpen (G ×ˢ Ioo s T) := hGopen.prod isOpen_Ioo
  have hVQ : G ×ˢ Ioo s T ⊆ Q := by
    intro z hz
    exact hD1Q ⟨hclosureG (subset_closure hz.1), ⟨hz.2.1.le,
      (lt_trans hz.2.2 (by linarith)).le⟩⟩
  refine ⟨N, σ, hNopen, hCsubsetN, hclosureND1, hσ, hsTop, ?_⟩
  intro z hz
  have hyN : z.val.1 ∈ N := hz.1
  have ht : z.val.2 ∈ Ico (T-σ) T := hz.2
  have htIoo : z.val.2 ∈ Ioo s T := ⟨lt_of_lt_of_le hsTop ht.1, ht.2⟩
  by_cases hyC : z.val.1 ∈ C
  · have hcontact' := hcontact z ⟨hyC, htIoo⟩
    have hco : ((d.height-ε : ℝ) : EReal) ≤ (d.height : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact hco.trans (le_of_eq hcontact'.symm)
  · have hyD1 : z.val.1 ∈ D1 := hclosureND1 (subset_closure hyN)
    have hyG : z.val.1 ∈ G := ⟨hyD1, hyC⟩
    have hlowW := hcollarW z.val.1 hyN hyC z.val.2 ht
    have hlowE : ((d.height-ε : ℝ) : EReal) ≤ (w z.val : EReal) :=
      EReal.coe_le_coe_iff.mpr hlowW
    exact hlowE.trans (hWleP z ⟨hyG, htIoo⟩)

/-- The compact-indicator
balayage attains its height at every interior point of its compact set. -/

theorem box_pre_top_interior_contact {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (z : Space n × ℝ)
    (hz : z ∈ GeneralReference.continuation d.domain d.bottom)
    (hInterior : z ∈ interior d.compactSet) :
    GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) ⟨z, hz⟩ = (d.height : EReal) := by
  let U := GeneralReference.continuation d.domain d.bottom
  let ψ := GeneralReference.compactObstacle d
  have hU : IsOpen U := d.domain.geometry.1.prod isOpen_Ioi
  have hzNeighborhood : interior d.compactSet ∩ U ∈ 𝓝 z := by
    exact Filter.inter_mem (isOpen_interior.mem_nhds hInterior) (hU.mem_nhds hz)
  obtain ⟨ρ, hρ, hball⟩ :=
    Analysis.Internal.Comparison.spaceTimeBall_small z hzNeighborhood
  have hballU : Analysis.Internal.Comparison.spaceTimeBall z ρ ⊆ U :=
    fun y hy => (hball hy).2
  have hrawLower (y : Space n × ℝ)
      (hy : y ∈ Analysis.Internal.Comparison.spaceTimeBall z ρ) :
      (d.height : EReal) ≤
        Supersolutions.Comparison.pointwiseReduction p U ψ.function y := by
    have hyInterior : y ∈ interior d.compactSet := (hball hy).1
    have hyCompact : y ∈ d.compactSet := interior_subset hyInterior
    have hψy : ψ.function y = d.height := by
      simp [ψ, GeneralReference.compactObstacle, hyCompact]
    change (d.height : EReal) ≤
      ⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψ.function, v.val y
    apply le_iInf
    intro v
    rw [← hψy]
    exact (v.property.2 y (hball hy).2).2
  have hregularizedLower :
      (d.height : EReal) ≤
        Analysis.Comparison.lowerRegularization U
          (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z := by
    unfold Analysis.Comparison.lowerRegularization
    apply le_iSup_of_le ⟨ρ, hρ, hballU⟩
    change (d.height : EReal) ≤
      Analysis.Internal.Comparison.ballInfimum
        (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z ρ
    unfold Analysis.Internal.Comparison.ballInfimum
    apply le_iInf
    intro y
    exact hrawLower y.val y.property
  have hψBound : ∀ y, ψ.function y ≤ d.height := by
    intro y
    by_cases hy : y ∈ d.compactSet <;>
      simp [ψ, GeneralReference.compactObstacle, hy, d.height_pos.le]
  obtain ⟨u, huBal, _, _, _, huBound, _, _, _⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom ψ
  have hupper :
      GeneralReference.balayage p d.domain d.bottom ψ ⟨z, hz⟩ ≤
        (d.height : EReal) := by
    rw [← huBal ⟨z, hz⟩]
    exact EReal.coe_le_coe_iff.mpr (huBound d.height hψBound z hz)
  have hlower :
      (d.height : EReal) ≤ GeneralReference.balayage p d.domain d.bottom ψ ⟨z, hz⟩ :=
    hregularizedLower
  exact le_antisymm hupper hlower

/-- In dimension at least two and for p > 2, a closed box with nonempty spatial interior fitted in
the compact obstacle admits one annulus barrier giving comparison with all majorants, pre-top
contact, and a uniform collar. -/

theorem box_pre_top {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (s T : ℝ)
    (hs : d.bottom < s) (hsT : s < T)
    (lo hi : Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i)))).Nonempty)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆
      d.compactSet) :
    ∃ (dlo dhi : Space n) (w : Space n × ℝ → ℝ),
      let C := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
      let D1 := Analysis.Comparison.spatialBox dlo dhi
      let G := D1 \ C
      let τ : ℝ := (s+T)/2
      (∀ i, dlo i < dhi i) ∧
      (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
      closure D1 ⊆ d.domain.carrier ∧
      Analysis.HasLipschitzBoundary G ∧
      ContinuousOn w (closure G ×ˢ Icc s (T+1)) ∧
      IsWeakSolution p (G ×ˢ Ioo s (T+1)) w ∧
      (∀ x ∈ closure G, w (x,s) = 0) ∧
      (∀ x ∈ frontier G, x ∈ C → ∀ t ∈ Icc s (T+1),
        w (x,t) = d.height * max 0 (min 1 ((t-s)/(τ-s)))) ∧
      (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Icc s (T+1), w (x,t) = 0) ∧
      (∀ v : Space n × ℝ → EReal,
        v ∈ Supersolutions.Comparison.pointwiseMajorants p
          (GeneralReference.continuation d.domain d.bottom)
          (GeneralReference.compactObstacle d).function →
        ∀ y ∈ G ×ˢ Ioo s T, (w y : EReal) ≤ v y) ∧
      (∀ y : GeneralReference.continuation d.domain d.bottom,
        y.val ∈ G ×ˢ Ioo s T → (w y.val : EReal) ≤
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) y) ∧
      (∀ y : GeneralReference.continuation d.domain d.bottom,
        y.val ∈ C ×ˢ Ioo s T →
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) y = (d.height : EReal)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : Set (Space n), ∃ σ : ℝ,
        IsOpen N ∧ C ⊆ N ∧ closure N ⊆ D1 ∧ 0 < σ ∧ s < T-σ ∧
        ∀ y : GeneralReference.continuation d.domain d.bottom,
          y.val ∈ N ×ˢ Ico (T-σ) T →
          ((d.height-ε : ℝ) : EReal) ≤
            GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle d) y) := by
  classical
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  let τ : ℝ := (s+T)/2
  have hsτ : s < τ := by dsimp [τ]; linarith
  have hτT : τ < T := by dsimp [τ]; linarith
  obtain ⟨dlo, dhi, w, houter, hcontain, hdomain, hGlip, hwcont, hwWeak,
      hWbottom, hWinner, hWouter⟩ :=
    box_annular_barrier hn p hp d s T τ hs hsτ hτT lo hi hCInterior hbox
  let D1 : Set (Space n) := Analysis.Comparison.spatialBox dlo dhi
  let G : Set (Space n) := D1 \ C
  let Q : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let K : Set (Space n × ℝ) := closure G ×ˢ Icc s (T+1)
  have hD1Q : closure D1 ×ˢ Icc s (T+1) ⊆ Q := by
    intro y hy
    change y.1 ∈ d.domain.carrier ∧ d.bottom < y.2
    exact ⟨hdomain hy.1, lt_of_lt_of_le hs hy.2.1⟩
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hD1open : IsOpen D1 := Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hGsubsetD1 : G ⊆ D1 := fun _ hy => hy.1
  have hVsubsetK : G ×ˢ Ioo s T ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx, ⟨ht.1.le, ht.2.le.trans (by linarith)⟩⟩
  have hVQ : G ×ˢ Ioo s T ⊆ Q := by
    intro y hy
    exact hD1Q ⟨subset_closure (hGsubsetD1 hy.1),
      ⟨hy.2.1.le, (lt_trans hy.2.2 (by linarith)).le⟩⟩
  let raw := Supersolutions.Comparison.pointwiseReduction p Q
    (GeneralReference.compactObstacle d).function
  have hComparison : ∀ v : Space n × ℝ → EReal,
      v ∈ Supersolutions.Comparison.pointwiseMajorants p Q
        (GeneralReference.compactObstacle d).function →
      ∀ y ∈ G ×ˢ Ioo s T, (w y : EReal) ≤ v y := by
    intro v hv y hy
    exact annular_majorant_comparison hn p hp d s T τ hs hsτ hτT lo hi dlo dhi
      houter hcontain hbox hD1Q w hwcont hwWeak hWbottom hWinner hWouter v hv y hy
  have hBelowRaw : ∀ y ∈ G ×ˢ Ioo s T, (w y : EReal) ≤ raw y := by
    intro y hy
    change (w y : EReal) ≤
      ⨅ v : Supersolutions.Comparison.pointwiseMajorants p Q
        (GeneralReference.compactObstacle d).function, v.val y
    apply le_iInf
    intro v
    exact hComparison v.val v.property y hy
  have hwcontK : ContinuousOn w K := by
    dsimp [K, G, C]
    exact hwcont
  have hwcontV : ContinuousOn w (G ×ˢ Ioo s T) := hwcontK.mono hVsubsetK
  have hWleLowerRegularization := PParabolic.Analysis.Comparison.le_lowerRegularization_of_continuousOn
    Q (G ×ˢ Ioo s T) (hGopen.prod isOpen_Ioo) hVQ raw w hwcontV hBelowRaw
  have hWleP : ∀ y : GeneralReference.continuation d.domain d.bottom,
      y.val ∈ G ×ˢ Ioo s T → (w y.val : EReal) ≤
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) y := by
    intro y hy
    change (w y.val : EReal) ≤ Analysis.Comparison.lowerRegularization Q raw y.val
    exact hWleLowerRegularization y.val hy
  have hcontact : ∀ y : GeneralReference.continuation d.domain d.bottom,
      y.val ∈ C ×ˢ Ioo s T →
      GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) y = (d.height : EReal) := by
    intro y hy
    by_cases hxInterior : y.val.1 ∈ interior C
    · have hOopen : IsOpen (interior C ×ˢ Ioo s T) := isOpen_interior.prod isOpen_Ioo
      have hOmem : y.val ∈ interior C ×ˢ Ioo s T := ⟨hxInterior, hy.2⟩
      have hOsubset : interior C ×ˢ Ioo s T ⊆ d.compactSet := by
        intro x hx
        exact hbox ⟨interior_subset hx.1, ⟨hx.2.1.le, hx.2.2.le⟩⟩
      have hInterior : y.val ∈ interior d.compactSet :=
        mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (hOopen.mem_nhds hOmem) hOsubset)
      exact box_pre_top_interior_contact hn p hp d y.val y.property hInterior
    · have hboundary := box_boundary_contact hn p hp d s T hs hsT lo hi
        hCInterior hbox y.val.1 hy.1 hxInterior y.val.2 hy.2
      simpa using hboundary
  have hcollar := fixed_annulus_pre_top_collar p d s T hs hsT lo hi dlo dhi
    houter hcontain hbox hdomain w hwcont hWinner hWleP hcontact
  refine ⟨dlo, dhi, w, ?_⟩
  dsimp only [C, D1, G, τ]
  exact ⟨houter, hcontain, hdomain, hGlip, hwcont, hwWeak, hWbottom, hWinner,
    hWouter, hComparison, hWleP, hcontact, hcollar⟩
end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
