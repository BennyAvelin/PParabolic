/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization

import PParabolic.Analysis.SmoothCompactApproximation
import Mathlib.Topology.Piecewise
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageLateralLimit.Proof

/-! Proof-specific old-boundary pairing used in the added-time-slice argument. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

local instance instOldBoundaryPairingDecidableCarrierMem {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n) :
    DecidablePred (fun x : PParabolic.Space n => x ∈ D.carrier) :=
  fun x => Classical.propDecidable (x ∈ D.carrier)

/-- The selected old obstacle potential has a continuous spatial zero extension on
the closed future cylinder, and its terminal slice has nonnegative compactly
supported smooth approximants inside the domain. -/
theorem canonical_glue_old_boundary {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T c a : ℝ}
    (hbT : b < T) (hc : T < c) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hmatch : ∀ z : PParabolic.GeneralReference.continuation D b,
      v z.val = PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ z)
    (hcont : ContinuousOn v (PParabolic.GeneralReference.continuation D b))
    (hbounds : ∀ z ∈ PParabolic.GeneralReference.continuation D b,
      0 ≤ v z ∧ v z ≤ a) :
    let e : PParabolic.Space n × ℝ → ℝ := fun z =>
      if z.1 ∈ D.carrier then v z else 0
    ContinuousOn e (closure D.carrier ×ˢ Set.Icc T c) ∧
      (∀ x ∈ frontier D.carrier, ∀ t ∈ Set.Icc T c, e (x,t) = 0) ∧
      (∀ x, 0 ≤ e (x,T) ∧ e (x,T) ≤ a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ dε : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) dε ∧ HasCompactSupport dε ∧
        tsupport dε ⊆ D.carrier ∧
        (∀ x, 0 ≤ dε x ∧ dε x ≤ a + ε ∧
          |dε x - e (x,T)| ≤ ε) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.GeneralReference.continuation D b
  let S : Set (PParabolic.Space n × ℝ) := closure D.carrier ×ˢ Set.Icc T c
  let P : Set (PParabolic.Space n × ℝ) := {z | z.1 ∈ D.carrier}
  let e : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z.1 ∈ D.carrier then v z else 0

  have hselected : (fun z : PParabolic.GeneralReference.continuation D b => v z.val) =
      PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ := by
    funext z
    exact hmatch z
  have hchar :=
    (PParabolic.GeneralReference.obstaclePotential_characterization hn p hp D b ψ
      (fun z : PParabolic.GeneralReference.continuation D b => v z.val)).mpr hselected
  obtain ⟨u, huBal, huLat⟩ :=
    PParabolic.Internal.TierC.balayage_lateral_limit hn p hp D b ψ
  have huEq (z : PParabolic.GeneralReference.continuation D b) :
      u z.val = v z.val := by
    apply EReal.coe_injective
    calc
      (u z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := huBal z
      _ = (v z.val : EReal) := (hchar z).symm
  have hvLat (x : PParabolic.Space n) (hx : x ∈ frontier D.carrier)
      (t : ℝ) (ht : b < t) :
      Tendsto v (𝓝[Ω] (x,t)) (𝓝 0) := by
    have heq : (fun y => v y) =ᶠ[𝓝[Ω] (x,t)] (fun y => u y) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (huEq ⟨y, hy⟩).symm
    exact Filter.Tendsto.congr' heq.symm (huLat x hx t ht)

  have hinside : S ∩ P ⊆ Ω := by
    intro z hz
    change z.1 ∈ D.carrier ∧ b < z.2
    refine ⟨hz.2, ?_⟩
    exact lt_of_lt_of_le hbT hz.1.2.1
  have hePiece : ContinuousOn (fun z => if z ∈ P then v z else 0) S := by
    apply ContinuousOn.if'
    · intro z hz
      have hxfront : z.1 ∈ frontier D.carrier := by
        have hset : D.carrier ×ˢ (Set.univ : Set ℝ) = P := by
          ext y
          simp [P]
        have hzprod : z ∈ frontier (D.carrier ×ˢ (Set.univ : Set ℝ)) := by
          rw [hset]
          exact hz.2
        rw [frontier_prod_univ_eq] at hzprod
        exact hzprod.1
      have hxnot : z.1 ∉ D.carrier := by
        intro hx
        rw [D.geometry.1.frontier_eq] at hxfront
        exact hxfront.2 hx
      have htime : b < z.2 := by
        exact lt_of_lt_of_le hbT hz.1.2.1
      have hlim := tendsto_nhdsWithin_mono_left hinside
        (hvLat z.1 hxfront z.2 htime)
      simpa [P, hxnot] using hlim
    · intro z hz
      have hxfront : z.1 ∈ frontier D.carrier := by
        have hset : D.carrier ×ˢ (Set.univ : Set ℝ) = P := by
          ext y
          simp [P]
        have hzprod : z ∈ frontier (D.carrier ×ˢ (Set.univ : Set ℝ)) := by
          rw [hset]
          exact hz.2
        rw [frontier_prod_univ_eq] at hzprod
        exact hzprod.1
      have hxnot : z.1 ∉ D.carrier := by
        intro hx
        rw [D.geometry.1.frontier_eq] at hxfront
        exact hxfront.2 hx
      simpa [P, hxnot] using
        (tendsto_const_nhds : Tendsto (fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
          (𝓝[S ∩ {y | y ∉ P}] z) (𝓝 0))
    · apply hcont.mono
      intro z hz
      exact hinside hz
    · exact continuousOn_const
  have hePieceEq : (fun z => if z ∈ P then v z else 0) = e := by
    funext z
    simp [P, e]
  have heCont : ContinuousOn e S := hePieceEq ▸ hePiece

  have hfrontZero : ∀ x ∈ frontier D.carrier, ∀ t ∈ Set.Icc T c, e (x,t) = 0 := by
    intro x hx t ht
    have hxnot : x ∉ D.carrier := by
      intro hxD
      rw [D.geometry.1.frontier_eq] at hx
      exact hx.2 hxD
    simp [e, hxnot]

  have hcap : ∀ x, 0 ≤ e (x,T) ∧ e (x,T) ≤ a := by
    intro x
    by_cases hx : x ∈ D.carrier
    · have hz : (x,T) ∈ Ω := ⟨hx, hbT⟩
      simpa [e, hx] using hbounds (x,T) hz
    · simp [e, hx, ha]

  have heTcontOn : ContinuousOn (fun x : PParabolic.Space n => e (x,T))
      (closure D.carrier) := by
    apply heCont.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    exact ⟨hx, ⟨le_rfl, hc.le⟩⟩
  have heTfront : ∀ x ∈ frontier D.carrier, e (x,T) = 0 := by
    intro x hx
    exact hfrontZero x hx T ⟨le_rfl, hc.le⟩
  have heTglobal : Continuous (fun x : PParabolic.Space n => e (x,T)) := by
    have hpw : Continuous (D.carrier.piecewise (fun x => e (x,T)) (fun _ => 0)) :=
      continuous_piecewise heTfront heTcontOn continuousOn_const
    have heq : D.carrier.piecewise (fun x => e (x,T)) (fun _ => 0) =
        (fun x => e (x,T)) := by
      funext x
      by_cases hx : x ∈ D.carrier
      · simp [Set.piecewise, hx]
      · simp [Set.piecewise, hx, e]
    rw [heq] at hpw
    exact hpw

  let eT : PParabolic.Space n → ℝ := fun x => e (x,T)
  have heTbounded : ∀ x, 0 ≤ eT x ∧ eT x ≤ a := hcap
  have hDcompact : IsCompact (closure D.carrier) := D.geometry.2.2.1.isCompact_closure

  refine ⟨?_, hfrontZero, hcap, ?_⟩
  · simpa [S] using heCont
  · intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let f : PParabolic.Space n → ℝ := fun x => max (eT x - δ) 0
    have hfcont : Continuous f := by
      dsimp [f]
      exact (heTglobal.sub continuous_const).max continuous_const
    have hfbound (x : PParabolic.Space n) :
        0 ≤ f x ∧ f x ≤ eT x ∧ |f x - eT x| ≤ δ := by
      by_cases hδx : δ ≤ eT x
      · have hsub : 0 ≤ eT x - δ := sub_nonneg.mpr hδx
        have hfval : f x = eT x - δ := by
          dsimp [f]
          rw [max_eq_left hsub]
        rw [hfval]
        refine ⟨sub_nonneg.mpr hδx, ?_, ?_⟩
        · linarith
        · apply abs_le.mpr
          constructor <;> linarith
      · have hlt : eT x < δ := lt_of_not_ge hδx
        have hsub : eT x - δ ≤ 0 := by linarith
        have hfval : f x = 0 := by
          dsimp [f]
          rw [max_eq_right hsub]
        rw [hfval]
        refine ⟨le_rfl, heTbounded x |>.1, ?_⟩
        apply abs_le.mpr
        constructor <;> linarith [heTbounded x |>.1]
    have hfSupport : Function.support f ⊆ closure D.carrier := by
      intro x hx
      have hfx : f x ≠ 0 := Function.mem_support.mp hx
      by_contra hxcl
      have hxnot : x ∉ D.carrier := fun hxD => hxcl (subset_closure hxD)
      have heTx : eT x = 0 := by
        simp [eT, e, hxnot]
      have hfzero : f x = 0 := by
        dsimp [f]
        rw [heTx]
        exact max_eq_right (by linarith)
      exact hfx hfzero
    have hfcompact : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact hDcompact hfSupport

    let L : Set (PParabolic.Space n) := {x | δ / 2 ≤ eT x}
    have hLclosed : IsClosed L := by
      exact isClosed_Ici.preimage heTglobal
    have hLsubset : L ⊆ closure D.carrier := by
      intro x hx
      by_contra hxcl
      have hxnot : x ∉ D.carrier := fun hxD => hxcl (subset_closure hxD)
      have heTx : eT x = 0 := by simp [eT, e, hxnot]
      dsimp [L] at hx
      rw [heTx] at hx
      exact (not_le_of_gt (half_pos hδ)) hx
    have hLcompact : IsCompact L := hDcompact.of_isClosed_subset hLclosed hLsubset
    have hLinside : L ⊆ D.carrier := by
      intro x hx
      have hxcl := hLsubset hx
      by_contra hxD
      have hxfront : x ∈ frontier D.carrier := by
        rw [D.geometry.1.frontier_eq]
        exact ⟨hxcl, hxD⟩
      have heTx : eT x = 0 := heTfront x hxfront
      dsimp [L] at hx
      rw [heTx] at hx
      linarith
    have hpositiveOpen : IsOpen {x : PParabolic.Space n | δ / 2 < eT x} :=
      isOpen_Ioi.preimage heTglobal
    have hfBuffer : tsupport f ⊆ interior L := by
      have hlevelClosed : IsClosed {x : PParabolic.Space n | δ ≤ eT x} :=
        isClosed_Ici.preimage heTglobal
      have hsuppLevel : Function.support f ⊆ {x | δ ≤ eT x} := by
        intro x hx
        have hfx : f x ≠ 0 := Function.mem_support.mp hx
        by_contra hnot
        have hlt : eT x < δ := lt_of_not_ge hnot
        have hsub : eT x - δ ≤ 0 := by linarith
        have hfzero : f x = 0 := by
          dsimp [f]
          rw [max_eq_right hsub]
        exact hfx hfzero
      have htsuppLevel : tsupport f ⊆ {x | δ ≤ eT x} := by
        change closure (Function.support f) ⊆ {x | δ ≤ eT x}
        exact closure_minimal hsuppLevel hlevelClosed
      intro x hx
      have hxδ := htsuppLevel hx
      change δ ≤ eT x at hxδ
      have hxpos : δ / 2 < eT x := by linarith
      apply mem_interior_iff_mem_nhds.mpr
      exact Filter.mem_of_superset (hpositiveOpen.mem_nhds hxpos) (by
        intro y hy
        change δ / 2 < eT y at hy
        exact le_of_lt hy)

    obtain ⟨dε, hdεsmooth, hdεcompact, hdεsupport, hdεnonneg, hdεerr⟩ :=
      PParabolic.Analysis.Internal.exists_nonneg_smooth_approximation_in_compact
        hfcont hfcompact (fun x => (hfbound x).1) hLcompact hfBuffer hδ
    refine ⟨dε, hdεsmooth, hdεcompact, hdεsupport.trans hLinside, ?_⟩
    intro x
    refine ⟨hdεnonneg x, ?_, ?_⟩
    · have happrox := (abs_le.mp (hdεerr x)).2
      have hδle : δ ≤ ε := by dsimp [δ]; linarith
      linarith [happrox, (hfbound x).2.1, (heTbounded x).2, hδle]
    · calc
        |dε x - eT x| = |(dε x - f x) + (f x - eT x)| := by congr 1; ring
        _ ≤ |dε x - f x| + |f x - eT x| := abs_add_le _ _
        _ ≤ δ + δ := add_le_add (hdεerr x) (hfbound x).2.2
        _ = ε := by dsimp [δ]; ring

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
