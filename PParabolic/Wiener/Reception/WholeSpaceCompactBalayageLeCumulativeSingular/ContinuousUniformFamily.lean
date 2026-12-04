/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Supersolutions.Classes
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Finset.Lattice.Fold

import PParabolic.Obstacle.Penalty.ContinuationObstacle

/-! Uniform finite obstacle families and their continuous continuation reductions. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD

theorem singular_finite_max_obstacle_data {n : ℕ} (a : ℝ)
    (I : Finset ℕ) (hI : I.Nonempty)
    (E : ℕ → Set (Space n × ℝ)) (ψ : ℕ → Space n × ℝ → ℝ)
    (hψ : ∀ i ∈ I, Continuous (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ G : Set (Space n × ℝ), IsOpen G ∧ E i ⊆ G ∧ ∀ z ∈ G, ψ i z = a)) :
    let Ψ := I.sup' hI ψ
    let S := ⋃ i ∈ I, tsupport (ψ i)
    Continuous Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ S ∧
      (∀ z, 0 ≤ Ψ z ∧ Ψ z ≤ a) ∧
      ∃ G : Set (Space n × ℝ), IsOpen G ∧ (⋃ i ∈ I, E i) ⊆ G ∧
        ∀ z ∈ G, Ψ z = a := by
  classical
  let Ψ := I.sup' hI ψ
  let S : Set (Space n × ℝ) := ⋃ i ∈ I, tsupport (ψ i)
  have hΨcont : Continuous Ψ := by
    apply Continuous.finset_sup' hI
    intro i hi
    exact (hψ i hi).1
  have hsup_apply (z : Space n × ℝ) :
      Ψ z = I.sup' hI (fun i => ψ i z) := by
    change (I.sup' hI ψ) z = _
    exact Finset.apply_sup'_eq_sup'_comp hI (fun f : Space n × ℝ → ℝ => f z)
      (by intro x y; rfl)
  have hsupport : Function.support Ψ ⊆ S := by
    intro z hz
    change Ψ z ≠ 0 at hz
    by_contra hzS
    have hzero : ∀ i ∈ I, ψ i z = 0 := by
      intro i hi
      have hnot : z ∉ tsupport (ψ i) := by
        intro hmem
        apply hzS
        change z ∈ ⋃ i ∈ I, tsupport (ψ i)
        exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, hmem⟩⟩
      change z ∉ closure (Function.support (ψ i)) at hnot
      by_contra hne
      apply hnot
      apply subset_closure
      change ψ i z ≠ 0
      exact hne
    have hmax : Ψ z = 0 := by
      rw [hsup_apply z]
      exact Finset.sup'_eq_of_forall hI (fun i => ψ i z) (fun i hi => hzero i hi)
    exact hz hmax
  have hSclosed : IsClosed S := by
    apply isClosed_biUnion_finset
    intro i hi
    change IsClosed (closure (Function.support (ψ i)))
    exact isClosed_closure
  have hScompact : IsCompact S := by
    dsimp [S]
    apply I.isCompact_biUnion
    intro i hi
    exact (hψ i hi).2.1
  have hΨtsupport : tsupport Ψ ⊆ S := by
    change closure (Function.support Ψ) ⊆ S
    exact closure_minimal hsupport hSclosed
  have hΨcompact : HasCompactSupport Ψ := by
    change IsCompact (tsupport Ψ)
    exact hScompact.of_isClosed_subset (by
      change IsClosed (closure (Function.support Ψ))
      exact isClosed_closure) hΨtsupport
  have hΨbounds : ∀ z, 0 ≤ Ψ z ∧ Ψ z ≤ a := by
    intro z
    rw [hsup_apply z]
    constructor
    · rcases hI with ⟨i, hi⟩
      exact ((hψ i hi).2.2.1 z).1 |>.trans
        (Finset.le_sup' (f := fun j => ψ j z) hi)
    · apply Finset.sup'_le hI (fun i => ψ i z)
      intro i hi
      exact (hψ i hi).2.2.1 z |>.2
  let G : Set (Space n × ℝ) :=
    ⋃ j : {i // i ∈ I}, Classical.choose ((hψ j.1 j.2).2.2.2)
  have hGopen : IsOpen G := by
    change IsOpen (⋃ j : {i // i ∈ I}, Classical.choose ((hψ j.1 j.2).2.2.2))
    exact isOpen_iUnion fun j => (Classical.choose_spec ((hψ j.1 j.2).2.2.2)).1
  have hEsub : (⋃ i ∈ I, E i) ⊆ G := by
    intro z hz
    change z ∈ ⋃ j : {i // i ∈ I}, Classical.choose ((hψ j.1 j.2).2.2.2)
    simp only [Set.mem_iUnion] at hz ⊢
    rcases hz with ⟨i, hi, hzi⟩
    exact ⟨⟨i, hi⟩, (Classical.choose_spec ((hψ i hi).2.2.2)).2.1 hzi⟩
  have hGplateau : ∀ z ∈ G, Ψ z = a := by
    intro z hz
    change z ∈ ⋃ j : {i // i ∈ I}, Classical.choose ((hψ j.1 j.2).2.2.2) at hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨j, hzj⟩
    apply le_antisymm (hΨbounds z).2
    calc
      a = ψ j.1 z := ((Classical.choose_spec ((hψ j.1 j.2).2.2.2)).2.2 z hzj).symm
      _ ≤ I.sup' hI (fun i => ψ i z) := Finset.le_sup' (f := fun i => ψ i z) j.2
      _ = Ψ z := (hsup_apply z).symm
  change Continuous Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ S ∧
    (∀ z, 0 ≤ Ψ z ∧ Ψ z ≤ a) ∧
      ∃ G : Set (Space n × ℝ), IsOpen G ∧ (⋃ i ∈ I, E i) ⊆ G ∧
        ∀ z ∈ G, Ψ z = a
  exact ⟨hΨcont, hΨcompact, hΨtsupport, hΨbounds, ⟨G, hGopen, hEsub, hGplateau⟩⟩


theorem singular_continuation_exhausting_family {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (a M Rmin bmax c : ℝ)
    (ha : 0 ≤ a) (hRmin : 0 < Rmin) (hbmax : bmax < 0) (hc : 0 < c)
    (Ψ : Space n × ℝ → ℝ) (hΨcont : Continuous Ψ)
    (hΨcompact : HasCompactSupport Ψ) (hΨbounds : ∀ z, 0 ≤ Ψ z ∧ Ψ z ≤ a)
    (hfixed : ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
      tsupport Ψ ⊆ spaceTimeCylinder (euclideanBall R) b c ∧
      let Ω := Analysis.Comparison.continuationCylinder (n := n) R b
      ∃ U : Space n × ℝ → ℝ, U 0 ≤ M ∧
        ∀ z ∈ Ω, Supersolutions.Comparison.pointwiseReduction p Ω Ψ z = (U z : EReal)) :
    let R : ℕ → ℝ := fun k => Rmin + k
    let b : ℕ → ℝ := fun k => bmax - k
    let Ω : ℕ → Set (Space n × ℝ) := fun k => Analysis.Comparison.continuationCylinder (R k) (b k)
    (∀ k, IsOpen (Ω k)) ∧ Monotone Ω ∧ (∀ z, ∃ k, z ∈ Ω k) ∧
      (∀ k, (0 : Space n × ℝ) ∈ Ω k) ∧
      (∀ k, tsupport Ψ ⊆ spaceTimeCylinder (euclideanBall (R k)) (b k) c) ∧
      ∃ u : ℕ → Space n × ℝ → EReal,
        (∀ k, u k ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ) ∧
        (∀ k z, z ∈ Ω k → u k z ≤ (a : EReal)) ∧
        (∀ k v, v ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ →
          ∀ z ∈ Ω k, u k z ≤ v z) ∧
        (∀ k z, z ∈ Ω k → Supersolutions.Comparison.pointwiseReduction p (Ω k) Ψ z = u k z) ∧
        (∀ k, u k 0 ≤ (M : EReal)) := by
  classical
  have _ := hc
  dsimp only
  let R : ℕ → ℝ := fun k => Rmin + k
  let b : ℕ → ℝ := fun k => bmax - k
  let Ω : ℕ → Set (Space n × ℝ) := fun k =>
    Analysis.Comparison.continuationCylinder (R k) (b k)
  have hRpos (k : ℕ) : 0 < R k := by
    dsimp [R]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hRmin_le (k : ℕ) : Rmin ≤ R k := by
    dsimp [R]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hb_le (k : ℕ) : b k ≤ bmax := by
    dsimp [b]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hfixedK (k : ℕ) := hfixed (R k) (b k) (hRmin_le k) (hb_le k)
  have hdomainSupport (k : ℕ) : tsupport Ψ ⊆ Ω k := by
    intro z hz
    have hz' := hfixedK k |>.1 hz
    change z.1 ∈ euclideanBall (R k) ∧ b k < z.2 ∧ z.2 < c at hz'
    exact ⟨hz'.1, hz'.2.1⟩
  have hopen (k : ℕ) : IsOpen (Ω k) := by
    change IsOpen (euclideanBall (R k) ×ˢ Ioi (b k))
    exact (Analysis.isOpen_euclideanBall (R k)).prod isOpen_Ioi
  have hmono : Monotone Ω := by
    intro i j hij z hz
    change z.1 ∈ euclideanBall (R i) ∧ b i < z.2 at hz
    rcases hz with ⟨hzball, hzt⟩
    change spatialLength z.1 < R i at hzball
    change b i < z.2 at hzt
    change z.1 ∈ euclideanBall (R j) ∧ b j < z.2
    constructor
    · have hRij : R i ≤ R j := by
        dsimp [R]
        have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith
      change spatialLength z.1 < R j
      exact hzball.trans_le hRij
    · have hbij : b j ≤ b i := by
        dsimp [b]
        have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith
      exact hbij.trans_lt hzt
  have hcover (z : Space n × ℝ) : ∃ k, z ∈ Ω k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max (spatialLength z.1 - Rmin) (bmax - z.2))
    refine ⟨k, ?_⟩
    change spatialLength z.1 < Rmin + (k : ℝ) ∧ bmax - (k : ℝ) < z.2
    constructor
    · have hk' : spatialLength z.1 - Rmin < (k : ℝ) :=
        (le_max_left _ _).trans_lt hk
      linarith
    · have hk' : bmax - z.2 < (k : ℝ) := (le_max_right _ _).trans_lt hk
      linarith
  have horigin (k : ℕ) : (0 : Space n × ℝ) ∈ Ω k := by
    have hlen : spatialLength (0 : Space n) = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_zero
    change spatialLength (0 : Space n) < R k ∧ b k < 0
    constructor
    · rw [hlen]
      exact hRpos k
    · dsimp [b]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  have hfixedSupport (k : ℕ) :
      tsupport Ψ ⊆ spaceTimeCylinder (euclideanBall (R k)) (b k) c := (hfixedK k).1
  have hsource (k : ℕ) :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source
      hn p hp (R k) (b k) a (hRpos k) ha Ψ hΨcont hΨcompact
      (hdomainSupport k) hΨbounds
  let V : ℕ → Space n × ℝ → ℝ := fun k => Classical.choose (hfixedK k).2
  have hVdata (k : ℕ) := Classical.choose_spec (hfixedK k).2
  let U : ℕ → Space n × ℝ → ℝ := fun k => Classical.choose (hsource k)
  have hUdata (k : ℕ) := Classical.choose_spec (hsource k)
  have hUrange (k : ℕ) : ∀ z ∈ Ω k, 0 ≤ U k z ∧ U k z ≤ a ∧ Ψ z ≤ U k z := by
    rcases hUdata k with ⟨_, _, hrange, _, _, _, _, _, _, _, _, _, _⟩
    exact hrange
  have hUsuper (k : ℕ) : IsSuperparabolic p (Ω k) (fun z => (U k z : EReal)) := by
    rcases hUdata k with ⟨_, _, _, _, _, _, _, _, hsuper, _, _, _, _⟩
    exact hsuper
  have hUminimum (k : ℕ) :
      ∀ v ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ,
        ∀ z ∈ Ω k, (U k z : EReal) ≤ v z := by
    rcases hUdata k with ⟨_, _, _, _, _, _, _, _, _, hmin, _, _, _⟩
    exact hmin
  have hUreduction (k : ℕ) :
      ∀ z ∈ Ω k,
        Supersolutions.Comparison.pointwiseReduction p (Ω k) Ψ z = (U k z : EReal) := by
    rcases hUdata k with ⟨_, _, _, _, _, _, _, _, _, _, hred, _, _⟩
    intro z hz
    exact (hred z hz).1
  let u : ℕ → Space n × ℝ → EReal := fun k z => (U k z : EReal)
  change (∀ k, IsOpen (Ω k)) ∧ Monotone Ω ∧ (∀ z, ∃ k, z ∈ Ω k) ∧
    (∀ k, (0 : Space n × ℝ) ∈ Ω k) ∧
    (∀ k, tsupport Ψ ⊆ spaceTimeCylinder (euclideanBall (R k)) (b k) c) ∧
    ∃ u : ℕ → Space n × ℝ → EReal,
      (∀ k, u k ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ) ∧
      (∀ k z, z ∈ Ω k → u k z ≤ (a : EReal)) ∧
      (∀ k v, v ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ →
        ∀ z ∈ Ω k, u k z ≤ v z) ∧
      (∀ k z, z ∈ Ω k → Supersolutions.Comparison.pointwiseReduction p (Ω k) Ψ z = u k z) ∧
      (∀ k, u k 0 ≤ (M : EReal))
  refine ⟨hopen, hmono, hcover, horigin, hfixedSupport, ?_⟩
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change (fun z => (U k z : EReal)) ∈ Supersolutions.Comparison.pointwiseMajorants p (Ω k) Ψ
    refine ⟨hUsuper k, ?_⟩
    intro z hz
    rcases hUrange k z hz with ⟨hU0, _hUa, hUΨ⟩
    exact ⟨EReal.coe_le_coe_iff.mpr hU0, EReal.coe_le_coe_iff.mpr hUΨ⟩
  · intro k z hz
    change (U k z : EReal) ≤ (a : EReal)
    exact EReal.coe_le_coe_iff.mpr (hUrange k z hz).2.1
  · intro k v hv z hz
    exact hUminimum k v hv z hz
  · intro k z hz
    exact hUreduction k z hz
  · intro k
    have hVbound : V k 0 ≤ M := (hVdata k).1
    have hVred := (hVdata k).2 0 (horigin k)
    have hUred := hUreduction k 0 (horigin k)
    calc
      (U k 0 : EReal) = Supersolutions.Comparison.pointwiseReduction p (Ω k) Ψ 0 := hUred.symm
      _ = (V k 0 : EReal) := hVred
      _ ≤ (M : EReal) := EReal.coe_le_coe_iff.mpr hVbound

end PParabolic.Internal.TierD
