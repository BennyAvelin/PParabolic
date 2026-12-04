/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.FiniteUnionCapacitySaturation
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.InnerSelection
import PParabolic.GeneralReference.OfBall
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialOfBall.Proof
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof
import PParabolic.GeneralReference.Continuation.ContinuationPotentialMonoReference.Proof

/-! Transfer the inner-ball selection to its containing reference cylinder. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

private theorem transfer_diverges_iff_not_summable (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
  classical
  unfold Analysis.Internal.Selection.DivergesNonnegativeSeries
  constructor
  · intro hdiv hsum
    apply hdiv
    refine ⟨∑' j, f j, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hsum.sum_le_tsum _ (fun i _ => hf i)
  · intro hsum hbounded
    obtain ⟨C, hC⟩ := hbounded
    apply hsum
    apply summable_of_sum_range_le hf (c := f 0 + C)
    intro N
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
    have hn : 0 ∉ Finset.Icc 1 N := by simp
    rw [Finset.sum_insert hn] at hle
    exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N, rfl⟩))

/-- (manuscript, `subsec:finite-reductions`): Carry the fixed finite selection from the inner ball
to the arbitrary containing reference cylinder, including its lower bound and
continuity on one origin-neighborhood. -/
theorem reference_transfer {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let F := tc_c79_selected_frame hn p hp
    let T : IntrinsicData n p :=
      ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero, F.hL, F.hCstar, F.hLsing⟩
    ∀ (a : ℝ) (ha : 0 < a) (H : ℝ) (hH : a < H),
      ∀ (Q : GeneralReference.ReferenceCylinder n),
        (0 : Space n × ℝ) ∈ GeneralReference.cylinder Q →
      ¬ Summable (intrinsicWienerTerm hn p hp T a ha) →
      ∀ J₀ : ℕ,
        ∃ (I : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
          I.Nonempty ∧
          (∀ j ∈ I, J₀ ≤ j ∧
            q j ∈ Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j) ∧
          let K := ⋃ j ∈ I, intrinsicTestSet T j (q j) (hq j)
          ∃ (hK : IsCompact K)
            (hKQ : K ⊆ GeneralReference.cylinder Q),
            K ⊆ Θᶜ ∧ K ⊆ {z : Space n × ℝ | z.2 < 0} ∧
            let d : GeneralReference.CapacityDatum n :=
              { toReferenceCylinder := Q, height := H, compactSet := K,
                height_pos := lt_trans ha hH, isCompact := hK, subset := hKQ }
            ∃ O : Set (Space n × ℝ),
              IsOpen O ∧ (0 : Space n × ℝ) ∈ O ∧
              O ⊆ GeneralReference.cylinder Q ∧ Disjoint O K ∧
              (∀ z : GeneralReference.cylinder Q, z.val ∈ O →
                H - a ≤ GeneralReference.capacitaryPotential hn p hp d z) ∧
              ContinuousOn (GeneralReference.capacitaryPotential hn p hp d)
                (Subtype.val ⁻¹' O) := by
  dsimp only
  intro a ha H hH Q h0Q hsum J₀
  let F := tc_c79_selected_frame hn p hp
  let T : IntrinsicData n p :=
    ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero, F.hL, F.hCstar, F.hLsing⟩
  change ¬ Summable
    (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) at hsum
  have hfω : ∀ j, 0 ≤ Capacity.Internal.Legacy.Sufficiency.omega_a
      hn p hp T a ha j := by
    intro j
    change 0 ≤ sSup
      (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
        hn p hp T a ha j ∪ {0})
    have hB : BddAbove
        (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
          hn p hp T a ha j ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  have hdiv : Analysis.Internal.Selection.DivergesNonnegativeSeries
      (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) :=
    (transfer_diverges_iff_not_summable _ hfω).2 hsum
  obtain ⟨d, τ, hd, hτ, hinnerQ, I, q, hq, hI, hselected,
      hKcompact, hKΘ, hKregion, dBall, hdBallRadius, hdBallBottom,
      hdBallTop, hdBallHeight, hdBallSet, _dReference, _hdReference,
      O, hOopen, hOzero, hOregion, hOK, hOlower, _hOcontinuous⟩ :=
    inner_selection hn p hp Θ hΘ hbΘ hzero a H ha hH Q h0Q hdiv J₀
  let K : Set (Space n × ℝ) :=
    ⋃ j ∈ I, intrinsicTestSet T j (q j) (hq j)
  have hKcompact' : IsCompact K := by
    simpa only [K, intrinsicTestSet, Capacity.Sufficiency.intrinsicCapacityData] using
      hKcompact
  have hKΘ' : K ⊆ Θᶜ := by
    simpa only [K, intrinsicTestSet, Capacity.Sufficiency.intrinsicCapacityData] using
      hKΘ
  have hKregion' : K ⊆
      (euclideanBall (n := n) d ×ˢ Ioo (-τ) τ) ∩
        {z : Space n × ℝ | z.2 < 0} := by
    simpa only [K, intrinsicTestSet, Capacity.Sufficiency.intrinsicCapacityData] using
      hKregion
  have hKQ' : K ⊆ GeneralReference.cylinder Q := by
    intro z hz
    exact hinnerQ (hKregion' hz).1
  have hKneg : K ⊆ {z : Space n × ℝ | z.2 < 0} := by
    intro z hz
    exact (hKregion' hz).2
  have hselected' : ∀ j ∈ I, J₀ ≤ j ∧
      q j ∈ Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j := by
    intro j hj
    obtain ⟨hJ, hqj⟩ := hselected j hj
    refine ⟨hJ, ?_⟩
    simpa only [Capacity.Sufficiency.intrinsicAdmissibleSet] using hqj
  have h0Q' : (0 : Space n) ∈ Q.domain.carrier ∧ Q.bottom < 0 ∧ 0 < Q.top := by
    simpa [GeneralReference.cylinder, spaceTimeCylinder] using h0Q
  have htime0 : (0 : ℝ) ∈ Ioo (-τ) τ := by
    constructor <;> linarith
  have h0ball : (0 : Space n) ∈ euclideanBall (n := n) d := by
    change spatialLength (0 : Space n) < d
    simp [PParabolic.spatialLength]
    exact hd
  have hballSubset : euclideanBall (n := n) d ⊆ Q.domain.carrier := by
    intro x hx
    have hz : (x, 0) ∈ euclideanBall (n := n) d ×ˢ Ioo (-τ) τ :=
      Set.mem_prod.mpr ⟨hx, htime0⟩
    have hzQ := hinnerQ hz
    have hzQ' : (x, 0) ∈ GeneralReference.cylinder Q := hzQ
    have hzQ'' : x ∈ Q.domain.carrier ∧ Q.bottom < 0 ∧ 0 < Q.top := by
      simpa [GeneralReference.cylinder, spaceTimeCylinder] using hzQ'
    exact hzQ''.1
  have hbottom : Q.bottom ≤ -τ := by
    by_contra hnot
    have hlt : -τ < Q.bottom := lt_of_not_ge hnot
    let t : ℝ := (-τ + Q.bottom) / 2
    have htlo : -τ < t := by dsimp [t]; linarith
    have hthi : t < τ := by dsimp [t]; nlinarith [h0Q'.2.1, hτ]
    have hz : ((0 : Space n), t) ∈
        euclideanBall (n := n) d ×ˢ Ioo (-τ) τ :=
      Set.mem_prod.mpr ⟨h0ball, ⟨htlo, hthi⟩⟩
    have hzQ := hinnerQ hz
    have hqbtm : Q.bottom < t := by
      have hzQ' : ((0 : Space n), t) ∈ GeneralReference.cylinder Q := hzQ
      have hzQ'' : (0 : Space n) ∈ Q.domain.carrier ∧
          Q.bottom < t ∧ t < Q.top := by
        simpa [GeneralReference.cylinder, spaceTimeCylinder] using hzQ'
      exact hzQ''.2.1
    dsimp [t] at hqbtm
    linarith
  let dInner : GeneralReference.CapacityDatum n :=
    GeneralReference.ofBall dBall
  let dQ : GeneralReference.CapacityDatum n :=
    { toReferenceCylinder := Q, height := H, compactSet := K,
      height_pos := lt_trans ha hH, isCompact := hKcompact', subset := hKQ' }
  have hsameK : dInner.compactSet = dQ.compactSet := by
    change dBall.compactSet = K
    rw [hdBallSet]
    rfl
  have hsameHeight : dInner.height = dQ.height := by
    change dBall.height = H
    exact hdBallHeight
  have hdBallCompact : dBall.compactSet = K := by
    rw [hdBallSet]
    rfl
  have hU : GeneralReference.continuation dInner.domain dInner.bottom ⊆
      GeneralReference.continuation dQ.domain dQ.bottom := by
    intro z hz
    change z.1 ∈ euclideanBall (n := n) dBall.radius ∧
      dBall.bottom < z.2 at hz
    change z.1 ∈ Q.domain.carrier ∧ Q.bottom < z.2
    refine ⟨?_, ?_⟩
    · have hx : z.1 ∈ euclideanBall (n := n) d := by
        simpa only [hdBallRadius] using hz.1
      exact hballSubset hx
    · exact lt_of_le_of_lt hbottom (by simpa only [hdBallBottom] using hz.2)
  have hmono := continuationPotential_mono_reference hn p hp dInner dQ
    hsameK hsameHeight hU
  have hrestrictionQ :=
    capacitaryPotential_restriction_and_continuation hn p hp dQ
  obtain ⟨u, hu, _hzeroValues, _hbounds, hparabolic, _hfuture⟩ :=
    hrestrictionQ.2
  have hOsubQ : O ⊆ GeneralReference.cylinder Q := by
    intro z hz
    exact hinnerQ (hOregion hz)
  have hOdisjoint : Disjoint O K := hOK
  have hrestrictionInner :=
    capacitaryPotential_restriction_and_continuation hn p hp dInner
  have hOlower' : ∀ z : GeneralReference.cylinder Q, z.val ∈ O →
      H - a ≤ GeneralReference.capacitaryPotential hn p hp dQ z := by
    intro z hzO
    rcases hOregion hzO with ⟨hzball, hzt⟩
    have hzInnerCylinder : z.val ∈
        GeneralReference.cylinder dInner.toReferenceCylinder := by
      change z.val.1 ∈ euclideanBall (n := n) dBall.radius ∧
        dBall.bottom < z.val.2 ∧ z.val.2 < dBall.top
      exact ⟨by simpa only [hdBallRadius] using hzball,
        by simpa only [hdBallBottom] using hzt.1,
        by simpa only [hdBallTop] using hzt.2⟩
    have hzInnerCont : z.val ∈
        GeneralReference.continuation dInner.domain dInner.bottom := by
      change z.val.1 ∈ euclideanBall (n := n) dBall.radius ∧
        dBall.bottom < z.val.2
      exact ⟨by simpa only [hdBallRadius] using hzball,
        by simpa only [hdBallBottom] using hzt.1⟩
    have hzOldCylinder : z.val ∈ PParabolic.Capacity.cylinder dBall := by
      simpa [PParabolic.Capacity.cylinder, GeneralReference.cylinder,
        dInner, GeneralReference.ofBall] using hzInnerCylinder
    have hballCompatibility := capacitaryPotential_ofBall hn p hp dBall
      ⟨z.val, hzInnerCylinder⟩
    have hrawOld : PParabolic.capacitaryPotential p dBall
        ⟨z.val, hzOldCylinder⟩ =
          balayage p d (-τ) (K.indicator (fun _ => H)) z.val := by
      simp [PParabolic.capacitaryPotential, PParabolic.Capacity.obstacle,
        hdBallRadius, hdBallBottom, hdBallHeight, hdBallCompact]
    have hsource : (H - a : EReal) ≤
        (GeneralReference.capacitaryPotential hn p hp dInner
          ⟨z.val, hzInnerCylinder⟩ : EReal) := by
      rw [hballCompatibility, hrawOld]
      exact hOlower z.val hzO
    have hinnerEq := hrestrictionInner.1 ⟨z.val, hzInnerCylinder⟩
    have hsourceCont : H - a ≤ GeneralReference.continuationPotential hn p hp dInner
        ⟨z.val, hzInnerCont⟩ := by
      have hsourceE : ((H - a : ℝ) : EReal) ≤
          (GeneralReference.continuationPotential hn p hp dInner
            ⟨z.val, hzInnerCont⟩ : EReal) := by
        rw [EReal.coe_sub]
        simpa only [hinnerEq] using hsource
      exact EReal.coe_le_coe_iff.mp hsourceE
    have hzQCont : z.val ∈
        GeneralReference.continuation dQ.domain dQ.bottom := by
      change z.val.1 ∈ Q.domain.carrier ∧ Q.bottom < z.val.2
      exact ⟨z.property.1, z.property.2.1⟩
    have houterEq := hrestrictionQ.1 z
    have htarget : H - a ≤ GeneralReference.capacitaryPotential hn p hp dQ z := by
      rw [houterEq]
      have hm := hmono ⟨z.val, hzInnerCont⟩
      have hsubtypeEq :
          (⟨z.val, hU hzInnerCont⟩ :
            GeneralReference.continuation dQ.domain dQ.bottom) =
          (⟨z.val, hzQCont⟩ :
            GeneralReference.continuation dQ.domain dQ.bottom) := by
        apply Subtype.ext
        rfl
      rw [hsubtypeEq] at hm
      exact hsourceCont.trans hm
    exact htarget
  have hOinOffK : O ⊆
      (GeneralReference.continuation dQ.domain dQ.bottom \ dQ.compactSet) := by
    intro z hz
    have hzQ := hOsubQ hz
    have hzK : z ∉ K := Set.disjoint_left.mp hOdisjoint hz
    have hcont : z ∈ GeneralReference.continuation dQ.domain dQ.bottom := by
      change z.1 ∈ Q.domain.carrier ∧ Q.bottom < z.2
      have hzQ' : z.1 ∈ Q.domain.carrier ∧ Q.bottom < z.2 ∧ z.2 < Q.top := by
        simpa [GeneralReference.cylinder, spaceTimeCylinder] using hzQ
      exact ⟨hzQ'.1, hzQ'.2.1⟩
    have hzK' : z ∉ dQ.compactSet := by simpa [dQ] using hzK
    change z ∈ GeneralReference.continuation dQ.domain dQ.bottom ∧ z ∉ dQ.compactSet
    exact ⟨hcont, hzK'⟩
  have hcontO : ContinuousOn u
      (GeneralReference.continuation dQ.domain dQ.bottom \ dQ.compactSet) := hparabolic.1
  have hmapO : MapsTo (Subtype.val : GeneralReference.cylinder dQ.toReferenceCylinder →
      Space n × ℝ) (Subtype.val ⁻¹' O)
      (GeneralReference.continuation dQ.domain dQ.bottom \ dQ.compactSet) := by
    intro z hz
    change z.val ∈ O at hz
    exact hOinOffK hz
  have huContinuous : ContinuousOn (fun z : GeneralReference.cylinder dQ.toReferenceCylinder =>
      u z.val) (Subtype.val ⁻¹' O) :=
    hcontO.comp continuous_subtype_val.continuousOn hmapO
  have hrealEquality : ∀ z : GeneralReference.cylinder dQ.toReferenceCylinder,
      z.val ∈ O → u z.val = GeneralReference.capacitaryPotential hn p hp dQ z := by
    intro z hzO
    have hcont : z.val ∈ GeneralReference.continuation dQ.domain dQ.bottom := by
      change z.val.1 ∈ Q.domain.carrier ∧ Q.bottom < z.val.2
      exact ⟨z.property.1, z.property.2.1⟩
    have hu' := hu ⟨z.val, hcont⟩
    have hEq := hrestrictionQ.1 z
    exact hu'.trans hEq.symm
  have hpotentialContinuous :
      ContinuousOn (GeneralReference.capacitaryPotential hn p hp dQ)
        (Subtype.val ⁻¹' O) :=
    huContinuous.congr (fun z hz => (hrealEquality z hz).symm)
  refine ⟨I, q, hq, hI, hselected', ?_⟩
  refine ⟨hKcompact', hKQ', hKΘ', hKneg, ?_⟩
  exact ⟨O, hOopen, hOzero, hOsubQ, hOdisjoint, hOlower', hpotentialContinuous⟩

end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

end
