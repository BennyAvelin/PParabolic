/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.Dirichlet.Comparison.FiniteUnionComparison
import PParabolic.Supersolutions.CompactBadSet
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCoverComposition
import PParabolic.Supersolutions.TimeTopology.EarliestSliceSlab
import PParabolic.Supersolutions.BoundarySeparator
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionComponents
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.ExistsUnique
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Supersolutions.Comparison.MinimumSignSource
import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

namespace Wiener.Comparison

private theorem weakSolutionOn_cylinder_add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u)
    (c : ℝ) :
    PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b)
      (fun z => u z + c) := by
  open LocalEnergy.Weak in
  rcases hu with ⟨huB, G, hG, heq⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b u G := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]
      exact huB.1
    · rw [hμ]
      exact hG.1
    · intro V hV hcV hVD α β haα hαβ hβb
      have hclosure : closure (PParabolic.spaceTimeCylinder V α β) = closure V ×ˢ Icc α β := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hαβ.ne]
      have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder V α β)) := by
        rw [hclosure]
        exact hcV.prod isCompact_Icc
      have hsubset : closure (PParabolic.spaceTimeCylinder V α β) ⊆ PParabolic.spaceTimeCylinder D a b := by
        rw [hclosure]
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        exact ⟨hVD hx, ⟨haα.trans_le ht.1, (ht.2).trans_lt hβb⟩⟩
      exact hG.2 V hV α β hαβ hcompact hsubset
  let hlocalSolution : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G := {
    toHasLocalEnergy := hlocal
    equation := fun φ => by
      rw [hμ]
      exact heq φ
  }
  let hshift := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hlocalSolution) c)
  obtain ⟨hshiftB, hshiftG⟩ := hshift.toHasLocalEnergy.open_carriers
  refine ⟨hshiftB, G, hshiftG, ?_⟩
  intro φ
  rw [← hμ]
  exact hshift.equation φ

private theorem weakSolutionOn_neg {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSolution p U (fun z => -u z) := by
  rcases hu with ⟨huB, G, hG, heq⟩
  refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg huB, fun z => -G z,
    PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG, ?_⟩
  intro φ
  have hneg : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z)
      (fun z => -G z) φ = fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z := by
    funext z
    exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p u G φ z
  rw [hneg, integral_neg, heq φ, neg_zero]

/-- Local weak comparison extends to bounded open sets by a finite-union covering argument. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (v w : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSuperparabolic p U v)
    (hw : PParabolic.IsSubparabolic p U w) (T : ℝ)
    (hbd : ∀ ζ ∈ frontier U, ζ.2 < T →
      ⊥ < Filter.liminf v (𝓝[U] ζ) ∧ Filter.limsup w (𝓝[U] ζ) < ⊤ ∧
      Filter.limsup w (𝓝[U] ζ) ≤ Filter.liminf v (𝓝[U] ζ)) :
    ∀ z ∈ U, z.2 < T → w z ≤ v z := by
  classical
  intro z hz hzt
  by_contra hnot
  have hbad : v z < w z := lt_of_not_ge hnot
  obtain ⟨ε, hε, _hεgap, _hεtime, _hus, hF, _hFU, hzF,
      t, _htt0, htB, ⟨xstar, hxstarF⟩, hfirst, _hScompact,
      N, a, b, _δCover, _hN, _hδ, hab, hfaces, hScover, hboxU, _hrobust⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_original_comparison_earliest_robust_cover hn p U hU hbU v w hv hw T hbd
      z hz hzt hbad
  let F : Set (PParabolic.Space n × ℝ) :=
    {z | z ∈ U ∧ z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z}
  have hFcompact : IsCompact F := by
    change IsCompact {z | z ∈ U ∧ z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z}
    exact hF
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
  obtain ⟨M, C, hD, hCprops, hCcomp, hCsep⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components hn a b hab hfaces
  change D = ⋃ k, C k at hD
  have hxD : xstar ∈ D := by
    change xstar ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    exact hScover hxstarF
  have hxCUnion : xstar ∈ ⋃ k, C k := by
    rw [← hD]
    exact hxD
  obtain ⟨k, hxC⟩ := mem_iUnion.mp hxCUnion
  have hCopen : IsOpen (C k) := (hCprops k).2.1
  have hCbounded : Bornology.IsBounded (C k) := (hCprops k).2.2.1
  have hCconnected : IsConnected (C k) := (hCprops k).2.2.2.1
  have hClip : PParabolic.Analysis.HasLipschitzBoundary (C k) := (hCprops k).2.2.2.2
  have hCcompact : IsCompact (closure (C k)) := hCbounded.isCompact_closure
  let center (j : Fin N) : PParabolic.Space n := fun i => (a j i + b j i) / 2
  have hcenter (j : Fin N) : center j ∈ PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := by
    intro i
    exact ⟨left_lt_add_div_two.mpr (hab j i), add_div_two_lt_right.mpr (hab j i)⟩
  have hboxPre (j : Fin N) : IsPreconnected (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    have hh := isPreconnected_univ_pi
      (s := fun i : Fin n => Ioo (a j i) (b j i)) (fun _ => isPreconnected_Ioo)
    convert hh using 1
    ext x
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  have hboxSubD (j : Fin N) : PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ⊆ D :=
    subset_iUnion (fun i => PParabolic.Analysis.Comparison.spatialBox (a i) (b i)) j
  let J : Finset (Fin N) := Finset.univ.filter (fun j => center j ∈ C k)
  let e : Fin J.card ≃ J := J.equivFin.symm
  let lo : Fin J.card → PParabolic.Space n := fun j => a (e j).val
  let hi : Fin J.card → PParabolic.Space n := fun j => b (e j).val
  have hCeq : C k = ⋃ j : J, PParabolic.Analysis.Comparison.spatialBox (a j.val) (b j.val) := by
    ext x
    constructor
    · intro hx
      have hxD' : x ∈ D := by
        rw [hD]
        exact mem_iUnion.mpr ⟨k, hx⟩
      change x ∈ ⋃ j : Fin N, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) at hxD'
      obtain ⟨j, hxbox⟩ := mem_iUnion.mp hxD'
      have hboxComp : PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ⊆ connectedComponentIn D x :=
        (hboxPre j).subset_connectedComponentIn hxbox (hboxSubD j)
      have hcenterInComp : center j ∈ connectedComponentIn D x := hboxComp (hcenter j)
      have hcompx : connectedComponentIn D x = C k := hCcomp k x hx
      rw [hcompx] at hcenterInComp
      exact mem_iUnion.mpr ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcenterInComp⟩⟩,
        hxbox⟩
    · intro hx
      obtain ⟨j, hxbox⟩ := mem_iUnion.mp hx
      have hcenterInComp : center j.val ∈ C k := (Finset.mem_filter.mp j.property).2
      have hcompcenter : connectedComponentIn D (center j.val) = C k :=
        hCcomp k (center j.val) hcenterInComp
      have hboxComp : PParabolic.Analysis.Comparison.spatialBox (a j.val) (b j.val) ⊆
          connectedComponentIn D (center j.val) :=
        (hboxPre j.val).subset_connectedComponentIn (hcenter j.val) (hboxSubD j.val)
      rw [hcompcenter] at hboxComp
      exact hboxComp hxbox
  have hUnionEq : (⋃ j : Fin J.card, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = C k := by
    rw [hCeq]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hxbox⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e j, by simpa only [lo, hi] using hxbox⟩
    · intro hx
      obtain ⟨j, hxbox⟩ := mem_iUnion.mp hx
      have heq : e (e.symm j) = j := Equiv.apply_symm_apply e j
      rw [← heq] at hxbox
      exact mem_iUnion.mpr ⟨e.symm j, by simpa only [lo, hi] using hxbox⟩
  have hbox' : ∀ j i, lo j i < hi j i := fun j i => hab (e j).val i
  have hconn' : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
    rw [hUnionEq]
    exact hCconnected
  have hLip' : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
    rw [hUnionEq]
    exact hClip
  have hboxClosureTime : closure D ×ˢ {t} ⊆ U := by
    have hclosure : closure D = ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
      dsimp only [D]
      rw [closure_iUnion_of_finite]
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hclosure ▸ hz.1)
    exact hboxU j ⟨hj, hz.2⟩
  have hCsubsetD : C k ⊆ D := by
    intro x hx
    rw [hD]
    exact mem_iUnion.mpr ⟨k, hx⟩
  have hslice : closure (C k) ×ˢ {t} ⊆ U := by
    intro z hz
    exact hboxClosureTime ⟨closure_mono hCsubsetD hz.1, hz.2⟩
  have hfrontDisjoint : Disjoint (frontier (C k)) D := by
    apply Set.disjoint_left.mpr
    intro x hxfront hxD
    have hxCUnion : x ∈ ⋃ l, C l := by rw [← hD]; exact hxD
    obtain ⟨l, hxl⟩ := mem_iUnion.mp hxCUnion
    by_cases hlk : l = k
    · subst l
      rw [hCopen.frontier_eq] at hxfront
      exact hxfront.2 hxl
    · exact (Set.disjoint_left.mp (hCsep (Ne.symm hlk))
        (frontier_subset_closure hxfront) (subset_closure hxl))
  have hside : Disjoint F (frontier (C k) ×ˢ {t}) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x, s⟩ hzF ⟨hxfront, hst⟩
    have hs : s = t := Set.mem_singleton_iff.mp hst
    subst s
    have hxD' : x ∈ D := hScover hzF
    exact (Set.disjoint_left.mp hfrontDisjoint) hxfront hxD'
  obtain ⟨σ, τ, hσt, htτ, hτB, _hKcompact, hKsub, _hLatDisj, hPdisj⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_earliest_slice_slab U hU (C k) hCopen hCcompact F hFcompact t (T-ε) htB
      hslice hfirst hside
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure (C k) ×ˢ {σ}) ∪ (frontier (C k) ×ˢ Icc σ τ)
  have hfrontCompact : IsCompact (frontier (C k)) :=
    hCcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPcompact : IsCompact P := by
    dsimp only [P]
    exact (hCcompact.prod isCompact_singleton).union (hfrontCompact.prod isCompact_Icc)
  have hPtoK : P ⊆ closure (C k) ×ˢ Icc σ τ := by
    rintro z (hz | hz)
    · have ht : z.2 = σ := Set.mem_singleton_iff.mp hz.2
      refine ⟨hz.1, ?_⟩
      rw [ht]
      exact ⟨le_rfl, (lt_trans hσt htτ).le⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hPU : P ⊆ U := fun z hz => hKsub (hPtoK hz)
  have hptime : ∀ z ∈ P, z.2 ≤ T-ε := by
    intro z hz
    have hzτ := (hPtoK hz).2.2
    exact le_of_lt (lt_of_le_of_lt hzτ hτB)
  have hgap : ∀ z ∈ P, w z-v z < (ε : EReal) := by
    intro z hz
    have hzF : z ∉ F := by
      intro hzF
      exact (Set.disjoint_left.mp hPdisj hzF hz)
    by_contra hnot
    exact hzF ⟨hPU hz, hptime z hz, le_of_not_gt hnot⟩
  have hwuscU : UpperSemicontinuousOn w U := by
    have h := (continuous_neg : Continuous (fun a : EReal => -a)).comp_lowerSemicontinuousOn_antitone
      hw.1 EReal.neg_strictAnti.antitone
    have he : (fun a : EReal => -a) ∘ (fun z => -w z) = w := by
      funext z
      exact neg_neg (w z)
    rw [he] at h
    exact h
  have hvP : LowerSemicontinuousOn v P := hv.1.mono hPU
  have hwP : UpperSemicontinuousOn w P := hwuscU.mono hPU
  have hvb : ∀ z ∈ P, v z ≠ ⊥ := fun z hz => hv.2.1 z (hPU hz)
  have hwt : ∀ z ∈ P, w z ≠ ⊤ := by
    intro z hz
    simpa only [ne_eq, EReal.neg_eq_bot_iff] using hw.2.1 z (hPU hz)
  obtain ⟨δ, f, hδ, _hgapBound, hsep⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_compact_boundary_separator P hPcompact v w hvP hwP hvb hwt ε hgap
  let κ : ℝ := ε-δ/2
  have hthreshold : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
    nlinarith
  have hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with ⟨h, _⟩ | h
    · exact h
    · exact hthreshold.trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_, h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  let K : Set (PParabolic.Space n × ℝ) := closure (C k) ×ˢ Icc σ τ
  let P0 : Set (PParabolic.Space n × ℝ) :=
    (closure (C k) ×ˢ {σ}) ∪ (frontier (C k) ×ˢ Icc σ τ)
  obtain ⟨H, hHdata, _hunique⟩ :=
    PParabolic.existsUnique_continuous_dirichlet_lipschitzCylinder hn p hpLow hp2 (C k)
      hCopen hCconnected hCbounded hClip σ τ (lt_trans hσt htτ)
      (fun z : P => f z) f.continuous
  obtain ⟨hHbd, hHexist⟩ := hHdata
  obtain ⟨hsol, hweakSol, hHrep⟩ := hHexist
  have hcont : ContinuousOn hsol K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmap : (fun z : K => hsol z.val) = H := by
      funext z
      exact hHrep z
    change Continuous (fun z : K => hsol z.val)
    rw [hmap]
    exact H.continuous
  have hPtoP0 : P ⊆ P0 := by
    intro z hz
    simpa only [P, P0] using hz
  have hBoundaryVals : ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P),
      hsol z = f ⟨z, hPtoP0 hz⟩ := by
    intro z hz
    let zK : K := ⟨z, hPtoK hz⟩
    have hzP0 : zK.val ∈ P0 := by simpa only [P0, P] using hz
    calc
      hsol z = H zK := hHrep zK
      _ = f ⟨zK.val, hzP0⟩ := hHbd zK hzP0
  have hweakCyl : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (C k) σ τ) hsol := by
    simpa only [PParabolic.spaceTimeCylinder] using hweakSol
  let q : PParabolic.Space n × ℝ → ℝ := fun z => hsol z-κ
  have hqweakCyl : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (C k) σ τ) q := by
    have hshift := Wiener.Comparison.weakSolutionOn_cylinder_add_const hweakCyl (-κ)
    simpa only [q, sub_eq_add_neg] using hshift
  have hclosureUnion : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ) = K := by
    rw [hUnionEq, closure_prod_eq, closure_Ioo (lt_trans hσt htτ).ne]
  have hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ) ⊆ U := by
    rw [hclosureUnion]
    exact hKsub
  have hqcont : ContinuousOn q
      (closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ)) := by
    rw [hclosureUnion]
    exact hcont.sub continuousOn_const
  have hqweak : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ) q := by
    simpa only [hUnionEq, PParabolic.spaceTimeCylinder] using hqweakCyl
  have hqbd : ∀ z ∈ P, (q z : EReal) ≤ v z := by
    intro z hz
    have hupper : (hsol z : EReal) ≤ v z + (κ : EReal) := by
      have h := (hsep ⟨z,hz⟩).2
      rw [← hBoundaryVals z hz, show (ε-δ/2 : ℝ) = κ from rfl] at h
      exact h
    by_cases hvtop : v z = ⊤
    · rw [hvtop]
      exact le_top
    · have hvbot : v z ≠ ⊥ := hv.2.1 z (hPU hz)
      have hvco : ((v z).toReal : EReal) = v z := EReal.coe_toReal hvtop hvbot
      have hsum : ((v z).toReal + κ : ℝ) = (v z).toReal + κ := rfl
      have hcast : ((hsol z : ℝ) : EReal) ≤ ((v z).toReal + κ : ℝ) := by
        calc
          _ = (hsol z : EReal) := rfl
          _ ≤ v z + (κ : EReal) := hupper
          _ = ((v z).toReal + κ : ℝ) := by
            rw [EReal.coe_add, hvco]
      have hreal : q z ≤ (v z).toReal := by
        have hreal' := EReal.coe_le_coe_iff.mp hcast
        change hsol z - κ ≤ (v z).toReal
        linarith
      calc
        (q z : EReal) ≤ ((v z).toReal : EReal) := EReal.coe_le_coe_iff.mpr hreal
        _ = v z := hvco
  have hfiniteFirst : ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ,
      (q z : EReal) ≤ v z :=
    PParabolic.Dirichlet.Internal.Comparison.finite_union_superparabolic_comparison_source hn p hp lo hi hbox' hconn' hLip' σ τ
      (by linarith) U hU hKU v hv q hqcont hqweak
      (by
        intro z hz
        have hzP : z ∈ P := by
          simpa only [hUnionEq, P0, P] using hz
        exact hqbd z hzP)
  have hnegWeakCyl : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (C k) σ τ) (fun z => -hsol z) :=
    Wiener.Comparison.weakSolutionOn_neg hweakCyl
  have hnegWeak : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ) (fun z => -hsol z) := by
    simpa only [hUnionEq, PParabolic.spaceTimeCylinder] using hnegWeakCyl
  have hnegcont : ContinuousOn (fun z => -hsol z)
      (closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ)) := by
    rw [hclosureUnion]
    exact hcont.neg
  have hbdSecond : ∀ z ∈ P, ((-hsol z : ℝ) : EReal) ≤ -w z := by
    intro z hz
    have hlower : w z ≤ (hsol z : EReal) := by
      have h := (hsep ⟨z,hz⟩).1
      rw [hBoundaryVals z hz]
      exact h
    exact EReal.neg_le_neg_iff.mpr hlower
  have hnegW : PParabolic.IsSuperparabolic p U (fun z => -w z) :=
    ((PParabolic.Supersolutions.Internal.Comparison.minimum_sign_source p U hU).2.1 w).2.mpr hw
  have hfiniteSecond : ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ,
      ((-hsol z : ℝ) : EReal) ≤ -w z :=
    PParabolic.Dirichlet.Internal.Comparison.finite_union_superparabolic_comparison_source hn p hp lo hi hbox' hconn' hLip' σ τ
      (by linarith) U hU hKU (fun z => -w z) hnegW (fun z => -hsol z)
      hnegcont hnegWeak
      (by
        intro z hz
        have hzP : z ∈ P := by
          simpa only [hUnionEq, P0, P] using hz
        exact hbdSecond z hzP)
  have hzstarC : xstar ∈ C k := hxC
  have hzstarBox : (xstar, t) ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo σ τ := by
    refine ⟨?_, ⟨hσt, htτ⟩⟩
    rw [hUnionEq]
    exact hzstarC
  have hqstar := hfiniteFirst (xstar, t) hzstarBox
  have hnegstar := hfiniteSecond (xstar, t) hzstarBox
  have hwle : w (xstar,t) ≤ (hsol (xstar,t) : EReal) :=
    EReal.neg_le_neg_iff.mp hnegstar
  have hqeq : hsol (xstar,t) = q (xstar,t) + κ := by
    dsimp [q]
    ring
  have hqeqE : (hsol (xstar,t) : EReal) =
      (q (xstar,t) : EReal) + (κ : EReal) := by
    rw [← EReal.coe_add]
    exact congrArg (fun x : ℝ => (x : EReal)) hqeq
  have hwadd : w (xstar,t) ≤ v (xstar,t) + (κ : EReal) := by
    calc
      _ ≤ (hsol (xstar,t) : EReal) := hwle
      _ = (q (xstar,t) : EReal) + (κ : EReal) := hqeqE
      _ ≤ v (xstar,t) + (κ : EReal) := add_le_add_left hqstar _
  rcases hxstarF with ⟨hxU, hxTime, hstarGap⟩
  have hvbot : v (xstar,t) ≠ ⊥ := hv.2.1 (xstar,t) hxU
  have hwtop : w (xstar,t) ≠ ⊤ := by
    simpa only [ne_eq, EReal.neg_eq_bot_iff] using hw.2.1 (xstar,t) hxU
  have hstarPos : (0 : EReal) < w (xstar,t) - v (xstar,t) :=
    (EReal.coe_lt_coe_iff.mpr hε).trans_le hstarGap
  have hstarOrd : v (xstar,t) < w (xstar,t) := EReal.sub_pos.mp hstarPos
  have hvtop : v (xstar,t) ≠ ⊤ := by
    intro htop
    rw [htop] at hstarOrd
    exact (not_lt_of_ge le_top) hstarOrd
  have hvco : ((v (xstar,t)).toReal : EReal) = v (xstar,t) :=
    EReal.coe_toReal hvtop hvbot
  have hκε : κ < ε := by dsimp [κ]; linarith
  have hsumlt : v (xstar,t) + (κ : EReal) <
      v (xstar,t) + (ε : EReal) := by
    have hreal : (v (xstar,t)).toReal + κ < (v (xstar,t)).toReal + ε := by
      linarith
    have hcast : (((v (xstar,t)).toReal + κ : ℝ) : EReal) <
        (((v (xstar,t)).toReal + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hreal
    calc
      _ = (((v (xstar,t)).toReal + κ : ℝ) : EReal) := by
        rw [EReal.coe_add, hvco]
      _ < (((v (xstar,t)).toReal + ε : ℝ) : EReal) := hcast
      _ = v (xstar,t) + (ε : EReal) := by rw [EReal.coe_add, hvco]
  have hstrict : w (xstar,t) < v (xstar,t) + (ε : EReal) :=
    lt_of_le_of_lt hwadd hsumlt
  have hgaplt : w (xstar,t) - v (xstar,t) < (ε : EReal) :=
    (EReal.sub_lt_iff (a := (ε : EReal)) (b := v (xstar,t)) (c := w (xstar,t))
      (Or.inl hvbot) (Or.inr hwtop)).mpr (by rw [add_comm]; exact hstrict)
  exact (not_lt_of_ge hstarGap) hgaplt

end Wiener.Comparison
