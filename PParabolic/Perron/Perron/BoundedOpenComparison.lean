/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.CompactBadSet
import PParabolic.Supersolutions.BoundarySeparator
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover
import PParabolic.Supersolutions.Properties
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Dirichlet.Resolutivity.Perron.EarliestSliceCoverAndSeparator
import PParabolic.Obstacle.Resolutivity.Perron.ContinuousDirichletInterface
import PParabolic.Obstacle.Resolutivity.Dirichlet.ComparisonWithContinuousDirichletSolution
import PParabolic.Equation.Weak.Affine.AddConstant
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology

namespace Wiener.Resolutivity.Perron

private theorem d1_weakSolutionOn_add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder D a b) u) (c : ℝ) :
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
        exact ⟨hVD hx, ⟨haα.trans_le ht.1, ht.2.trans_lt hβb⟩⟩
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

private theorem d1_weakSolutionOn_neg {n : ℕ} {p : PParabolic.Exponent}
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

private theorem d1_subtract_real_ereal_upper
    {x κ : ℝ} {y : EReal} (hybot : y ≠ ⊥)
    (hxy : (x : EReal) ≤ y + (κ : EReal)) :
    ((x - κ : ℝ) : EReal) ≤ y := by
  by_cases hytop : y = ⊤
  · rw [hytop]
    exact le_top
  · have hyco : ((y.toReal : ℝ) : EReal) = y := EReal.coe_toReal hytop hybot
    have hupper : (x : EReal) ≤ ((y.toReal + κ : ℝ) : EReal) := by
      rw [EReal.coe_add, hyco]
      exact hxy
    have hreal := EReal.coe_le_coe_iff.mp hupper
    have hsub : x - κ ≤ y.toReal := by linarith
    calc
      ((x - κ : ℝ) : EReal) ≤ ((y.toReal : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr hsub
      _ = y := hyco

private theorem d1_add_real_ereal_upper
    {x κ : ℝ} {y : EReal} (hybot : y ≠ ⊥)
    (hxy : ((x - κ : ℝ) : EReal) ≤ y) :
    (x : EReal) ≤ y + (κ : EReal) := by
  by_cases hytop : y = ⊤
  · rw [hytop]
    exact le_top
  · have hyco : ((y.toReal : ℝ) : EReal) = y := EReal.coe_toReal hytop hybot
    have hxy' : ((x - κ : ℝ) : EReal) ≤ ((y.toReal : ℝ) : EReal) := by
      simpa only [hyco] using hxy
    have hsub : x - κ ≤ y.toReal := EReal.coe_le_coe_iff.mp hxy'
    have hreal : x ≤ y.toReal + κ := by linarith
    calc
      (x : EReal) ≤ ((y.toReal + κ : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr hreal
      _ = y + (κ : EReal) := by rw [EReal.coe_add, hyco]

/-- Compare on a bounded open set using the finite box union and the Dirichlet
functions constructed here. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.d1_comparison_on_bounded_open_set {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (Θ : Set (PParabolic.Space n × ℝ)) (hΘopen : IsOpen Θ)
    (_hΘnonempty : Θ.Nonempty) (hΘbounded : Bornology.IsBounded Θ)
    (u v : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p Θ u) (hv : PParabolic.IsSubparabolic p Θ v)
    (huLower : ∃ c : ℝ, ∀ z ∈ Θ, (c : EReal) ≤ u z)
    (hvUpper : ∃ c : ℝ, ∀ z ∈ Θ, v z ≤ (c : EReal))
    (hboundary : ∀ ζ ∈ frontier Θ,
      Filter.limsup v (𝓝[Θ] ζ) ≤ Filter.liminf u (𝓝[Θ] ζ))
    : ∀ z ∈ Θ, v z ≤ u z := by
  classical
  have hvSuper : PParabolic.IsSuperparabolic p Θ (fun z => -v z) := hv
  intro z0 hz0
  by_contra hnot
  have hbad : u z0 < v z0 := lt_of_not_ge hnot
  have hboundary' : ∀ ζ ∈ frontier Θ, ζ.2 < z0.2 + 1 →
      ⊥ < Filter.liminf u (𝓝[Θ] ζ) ∧
      Filter.limsup v (𝓝[Θ] ζ) < ⊤ ∧
      Filter.limsup v (𝓝[Θ] ζ) ≤ Filter.liminf u (𝓝[Θ] ζ) := by
    obtain ⟨m, hm⟩ := huLower
    obtain ⟨M, hM⟩ := hvUpper
    intro ζ hζ _hζt
    have hUevent : ∀ᶠ y in 𝓝[Θ] ζ, (m : EReal) ≤ u y :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => hm y hy)
    have hUlim : (m : EReal) ≤ Filter.liminf u (𝓝[Θ] ζ) :=
      Filter.le_liminf_of_le (by isBoundedDefault) hUevent
    have hVevent : ∀ᶠ y in 𝓝[Θ] ζ, v y ≤ (M : EReal) :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => hM y hy)
    have hVlim : Filter.limsup v (𝓝[Θ] ζ) ≤ (M : EReal) :=
      Filter.limsup_le_of_le (h := hVevent)
    exact ⟨(EReal.bot_lt_coe m).trans_le hUlim,
      hVlim.trans_lt (EReal.coe_lt_top M), hboundary ζ hζ⟩
  let T : ℝ := z0.2 + 1
  have hzT : z0.2 < T := by dsimp [T]; linarith
  obtain ⟨ε, hε, hεgap, hεtime, _hus, hFraw, hFUraw, hzFraw, _hztF, _hgapF⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_compact_bad_set p Θ hΘopen hΘbounded u v hu hv T
      hboundary' z0 hz0 hzT hbad
  let F : Set (PParabolic.Space n × ℝ) :=
    {z | z ∈ Θ ∧ z.2 ≤ T - ε ∧ (ε : EReal) ≤ v z - u z}
  have hF : IsCompact F := by simpa only [F] using hFraw
  have hFU : F ⊆ Θ := by simpa only [F] using hFUraw
  have hzF : z0 ∈ F := ⟨hzFraw, _hztF, _hgapF⟩
  have hzB : z0.2 < T - ε := by dsimp [T]; linarith
  obtain ⟨tstar, htstar, htB, htslice, hfirst, _hScompact⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_earliest_compact_slice F hF z0 hzF (T - ε) hzB
  have htslicePair : ∃ z ∈ F, z.2 = tstar := by
    obtain ⟨x, hx⟩ := htslice
    exact ⟨(x, tstar), hx, rfl⟩
  obtain ⟨N, lo, hi, σ, τ, D0, hN, hbox, hfaces, _hboxesBounded,
      _hboxesOpen, hD0, hcover, hσ, htstarτ, hτB, hslab, hPdisjoint,
      _hseparator⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Perron.exists_earliest_slice_cover_and_separator.{0}
      hn Θ F hΘopen hF hFU tstar (T - ε) htB htslicePair hfirst
  let D : Set (PParabolic.Space n) := ⋃ j : Fin N, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo σ τ
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc σ τ
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({σ} : Set ℝ)) ∪ (frontier D ×ˢ Icc σ τ)
  have hslabD : closure D ×ˢ Icc σ τ ⊆ Θ := by
    simpa only [D, hD0] using hslab
  have hPdisjointD : Disjoint F P := by
    simpa only [D, P, hD0] using hPdisjoint
  have hcoverD : {x : PParabolic.Space n | (x, tstar) ∈ F} ⊆ D := by
    simpa only [D, hD0] using hcover
  have hPtoK : P ⊆ K := by
    intro z hz
    rcases hz with hz | hz
    · have ht : z.2 = σ := Set.mem_singleton_iff.mp hz.2
      refine ⟨hz.1, ?_⟩
      rw [ht]
      exact ⟨le_rfl, (lt_trans hσ htstarτ).le⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hPsub : P ⊆ Θ := fun z hz => hslabD (hPtoK hz)
  have hPtime : ∀ z ∈ P, z.2 ≤ T - ε := by
    intro z hz
    have hztau := (hPtoK hz).2.2
    exact le_of_lt (lt_of_le_of_lt hztau hτB)
  have hgapP : ∀ z ∈ P, v z - u z < (ε : EReal) := by
    intro z hz
    have hznotF : z ∉ F := by
      intro hzF
      exact (Set.disjoint_left.mp hPdisjointD hzF hz)
    have hnotle : ¬ (ε : EReal) ≤ v z - u z := by
      intro hle
      exact hznotF ⟨hPsub hz, hPtime z hz, hle⟩
    exact lt_of_not_ge hnotle
  have hDopen : IsOpen D := by
    apply isOpen_iUnion
    intro j
    exact PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)
  have hboxesCompact : IsCompact
      (⋃ j : Fin N, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
    isCompact_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact
      (lo j) (hi j))
  have hDsubset : D ⊆ ⋃ j : Fin N, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
    intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j, subset_closure hxj⟩
  have hclosureDsubset : closure D ⊆
      ⋃ j : Fin N, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :=
    closure_minimal hDsubset hboxesCompact.isClosed
  have hDcompact : IsCompact (closure D) :=
    hboxesCompact.of_isClosed_subset isClosed_closure hclosureDsubset
  have hfrontCompact : IsCompact (frontier D) :=
    hDcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPcompact : IsCompact P := by
    dsimp only [P]
    exact (hDcompact.prod isCompact_singleton).union
      (hfrontCompact.prod isCompact_Icc)
  have huLowerP : LowerSemicontinuousOn u P := hu.1.mono hPsub
  have hvUpperTheta : UpperSemicontinuousOn v Θ := by
    have h := ((continuous_neg : Continuous (fun a : EReal => -a))
      ).comp_lowerSemicontinuousOn_antitone hvSuper.1 EReal.neg_strictAnti.antitone
    have he : (fun a : EReal => -a) ∘ (fun z => -v z) = v := by
      funext z
      exact neg_neg (v z)
    rw [he] at h
    exact h
  have hvUpperP : UpperSemicontinuousOn v P := hvUpperTheta.mono hPsub
  have huBotP : ∀ z ∈ P, u z ≠ ⊥ := fun z hz => hu.2.1 z (hPsub hz)
  have hvTopP : ∀ z ∈ P, v z ≠ ⊤ := by
    intro z hz
    simpa only [ne_eq, EReal.neg_eq_bot_iff] using hvSuper.2.1 z (hPsub hz)
  obtain ⟨δ, f, hδ, _hgapBound, hsep⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_compact_boundary_separator P hPcompact u v
      huLowerP hvUpperP huBotP hvTopP ε hgapP
  let fext : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ P then f ⟨z, hz⟩ else 0
  have hfcont : ContinuousOn fext P := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : P => fext z)
    simpa [fext] using f.continuous
  have hστ : σ < τ := lt_trans hσ htstarτ
  have hQclosure : closure Q = K := by
    dsimp only [Q, K]
    rw [closure_prod_eq, closure_Ioo hστ.ne]
  have hQsub : closure Q ⊆ Θ := by
    rw [hQclosure]
    exact hslabD
  have hdd6 :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.dd6_continuous_dirichlet_interface
      hn p lo hi hbox hfaces σ τ hστ
  dsimp only at hdd6
  obtain ⟨⟨H, hHC, hHweak, hHboundary, _hHunique⟩, _hHorder⟩ :=
    hdd6 fext hfcont
  let c : ℝ := ε - δ / 2
  have hsubtractedContinuous : ContinuousOn (fun z => H z - c) (closure Q) := by
    rw [hQclosure]
    change ContinuousOn (fun z => H z - c)
      (closure (⋃ j : Fin N, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc σ τ)
    exact hHC.sub continuousOn_const
  have hsubtractedProduct : ContinuousOn (fun z => H z - c)
      (closure D ×ˢ Icc σ τ) := by
    change ContinuousOn (fun z => H z - c) K
    rw [← hQclosure]
    exact hsubtractedContinuous
  have hsubtractedWeak : PParabolic.IsWeakSolution p Q
      (fun z => H z - c) := by
    have hHCyl : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder D σ τ) H := by
      simpa only [Q, PParabolic.spaceTimeCylinder] using hHweak
    have hshift := Wiener.Resolutivity.Perron.d1_weakSolutionOn_add_const hHCyl (-c)
    simpa only [Q, PParabolic.spaceTimeCylinder, sub_eq_add_neg] using hshift
  have hsubtractedBoundary : ∀ z ∈ P,
      ((H z - c : ℝ) : EReal) ≤ u z := by
    intro z hz
    have htrace := hHboundary z hz
    have hfz : fext z = f ⟨z, hz⟩ := by simp [fext, hz]
    rw [htrace, hfz]
    exact Wiener.Resolutivity.Perron.d1_subtract_real_ereal_upper (hu.2.1 z (hPsub hz)) (hsep ⟨z, hz⟩).2
  have hfirstcomparison : ∀ z ∈ Q, ((H z - c : ℝ) : EReal) ≤ u z := by
    have hKU : closure (D ×ˢ Ioo σ τ) ⊆ Θ := by
      simpa only [Q] using hQsub
    have hbd : ∀ z ∈ (closure D ×ˢ {σ}) ∪ (frontier D ×ˢ Icc σ τ),
        ((H z - c : ℝ) : EReal) ≤ u z := by
      simpa only [P] using hsubtractedBoundary
    have hsol : PParabolic.IsWeakSolution p (D ×ˢ Ioo σ τ)
        (fun z => H z - c) := by
      simpa only [Q] using hsubtractedWeak
    have hcmp := PParabolic.IsWeakSolution.le_of_isSuperparabolic
      hn p lo hi hbox hfaces D rfl σ τ hστ Θ hΘopen hKU u hu
      (fun z => H z - c) hsubtractedProduct hbd hsol
    simpa only [Q] using hcmp
  have htop : ∀ z ∈ Q, (H z : EReal) ≤ u z + (c : EReal) := by
    intro z hz
    have hzΘ := hQsub (subset_closure hz)
    exact Wiener.Resolutivity.Perron.d1_add_real_ereal_upper (hu.2.1 z hzΘ) (hfirstcomparison z hz)
  have hnegativeContinuous : ContinuousOn (fun z => -H z) (closure Q) := by
    rw [hQclosure]
    exact hHC.neg
  have hnegativeProduct : ContinuousOn (fun z => -H z)
      (closure D ×ˢ Icc σ τ) := by
    change ContinuousOn (fun z => -H z) K
    rw [← hQclosure]
    exact hnegativeContinuous
  have hnegativeWeak : PParabolic.IsWeakSolution p Q (fun z => -H z) :=
    Wiener.Resolutivity.Perron.d1_weakSolutionOn_neg hHweak
  have hvSuperOn : PParabolic.IsSuperparabolic p Θ (fun z => -v z) := hv
  have hnegativeBoundary : ∀ z ∈ P,
      ((-H z : ℝ) : EReal) ≤ -v z := by
    intro z hz
    have htrace := hHboundary z hz
    have hfz : fext z = f ⟨z, hz⟩ := by simp [fext, hz]
    rw [htrace, hfz]
    exact EReal.neg_le_neg_iff.mpr (hsep ⟨z, hz⟩).1
  have hsecondcomparison : ∀ z ∈ Q, ((-H z : ℝ) : EReal) ≤ -v z := by
    have hKU : closure (D ×ˢ Ioo σ τ) ⊆ Θ := by
      simpa only [Q] using hQsub
    have hbd : ∀ z ∈ (closure D ×ˢ {σ}) ∪ (frontier D ×ˢ Icc σ τ),
        ((-H z : ℝ) : EReal) ≤ -v z := by
      simpa only [P] using hnegativeBoundary
    have hsol : PParabolic.IsWeakSolution p (D ×ˢ Ioo σ τ)
        (fun z => -H z) := by
      simpa only [Q] using hnegativeWeak
    have hcmp := PParabolic.IsWeakSolution.le_of_isSuperparabolic
      hn p lo hi hbox hfaces D rfl σ τ hστ Θ hΘopen hKU
      (fun z => -v z) hvSuperOn (fun z => -H z) hnegativeProduct hbd hsol
    simpa only [Q] using hcmp
  have hlower : ∀ z ∈ Q, v z ≤ (H z : EReal) := by
    intro z hz
    exact EReal.neg_le_neg_iff.mp (by
      simpa only [EReal.coe_neg] using (hsecondcomparison z hz))
  obtain ⟨xstar, hxstarF⟩ := htslice
  let zstar : PParabolic.Space n × ℝ := (xstar, tstar)
  have hzstarF : zstar ∈ F := hxstarF
  have hxstarD : xstar ∈ D := hcoverD hxstarF
  have hzstarQ : zstar ∈ Q := ⟨hxstarD, hσ, htstarτ⟩
  have hFgap : (ε : EReal) ≤ v zstar - u zstar := hzstarF.2.2
  have htopgap : v zstar ≤ u zstar + (c : EReal) :=
    (hlower zstar hzstarQ).trans (htop zstar hzstarQ)
  have huBot : u zstar ≠ ⊥ := hu.2.1 zstar (hQsub (subset_closure hzstarQ))
  have huTop : u zstar ≠ ⊤ := by
    intro h
    rw [h] at hFgap
    simp at hFgap
  have hvTop : v zstar ≠ ⊤ := by
    have hnotbot : -v zstar ≠ ⊥ := hvSuper.2.1 zstar (hQsub (subset_closure hzstarQ))
    simpa only [ne_eq, EReal.neg_eq_bot_iff] using hnotbot
  have hucoe : ((u zstar).toReal : EReal) = u zstar :=
    EReal.coe_toReal huTop huBot
  have hsum : u zstar + (c : EReal) < u zstar + (ε : EReal) := by
    calc
      u zstar + (c : EReal) = (((u zstar).toReal + c : ℝ) : EReal) := by
        rw [EReal.coe_add, hucoe]
      _ < (((u zstar).toReal + ε : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by dsimp [c]; linarith)
      _ = u zstar + (ε : EReal) := by rw [EReal.coe_add, hucoe]
  have hstrict : v zstar < u zstar + (ε : EReal) := lt_of_le_of_lt htopgap hsum
  have hsubstrict : v zstar - u zstar < (ε : EReal) :=
    (EReal.sub_lt_iff (a := (ε : EReal)) (b := u zstar) (c := v zstar)
      (Or.inl huBot) (Or.inr hvTop)).mpr (by rw [add_comm]; exact hstrict)
  exact (not_le_of_gt hsubstrict) hFgap

end Wiener.Resolutivity.Perron
