/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Boundary.Necessity.UpperMainCumulative
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.GeneralReference.OfBall

import PParabolic.Boundary.Necessity.PotentialDomainOrder
import PParabolic.Capacity.WholeSpace.WholeSpaceFamilyExistence
import PParabolic.GeneralReference.Geometry.IsReferenceDomainEuclideanBall
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialOfBall.Proof
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof
import PParabolic.GeneralReference.Continuation.ContinuationPotentialMonoReference.Proof
import PParabolic.GeneralReference.Reference.ExistsEqOfBall.Proof
import Mathlib.Tactic

/-! Waiting branch transfer to finite general-reference data for cumulative reception saturation. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology BigOperators

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

private theorem compact_potential_le_whole_space_same_start {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (d : PParabolic.CapacityDatum n)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p
      d.compactSet d.height d.isCompact d.height_pos)
    (hb : d.bottom = F.sourceStart) (H : ℝ)
    (z : PParabolic.Capacity.cylinder d) (hzH : z.val.2 ≤ H) :
    PParabolic.capacitaryPotential p.val d z ≤ (F.potential H z.val : EReal) := by
  let T := max H d.top + 1
  have hKT : ∀ y ∈ d.compactSet, y.2 < T := by
    intro y hy
    have hh := (d.subset hy).2.2
    dsimp [T]
    linarith [le_max_right H d.top]
  obtain ⟨R₀, hR₀⟩ := F.finite_horizon_stabilization T hKT
  let R := max R₀ d.radius + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right R₀ d.radius, d.radius_pos]
  have hRR : d.radius ≤ R := by dsimp [R]; linarith [le_max_right R₀ d.radius]
  have hR₀R : R₀ ≤ R := by dsimp [R]; linarith [le_max_left R₀ d.radius]
  have hbT : d.bottom < T + 1 := by
    dsimp [T]
    linarith [d.bottom_lt_top, le_max_right H d.top]
  let e : PParabolic.CapacityDatum n :=
    ⟨R, d.bottom, T + 1, d.height, d.compactSet, hR, hbT, d.height_pos, d.isCompact,
      by
        intro y hy
        have hh := d.subset hy
        exact ⟨lt_of_lt_of_le hh.1 hRR, hh.2.1,
          by dsimp [T]; linarith [hh.2.2, le_max_right H d.top]⟩⟩
  have hz : z.val ∈ PParabolic.Capacity.cylinder e := by
    exact ⟨lt_of_lt_of_le z.property.1 hRR, z.property.2.1,
      by dsimp [e, T]; linarith [z.property.2.2, le_max_right H d.top]⟩
  have he := PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal
    p.val d e Subset.rfl le_rfl le_rfl hRR z hz
  have hzT : z.val.2 ≤ T := by dsimp [T]; linarith [hzH, le_max_left H d.top]
  have hHT : H ≤ T := by dsimp [T]; linarith [le_max_left H d.top]
  have heq := ((hR₀ e rfl rfl hb hR₀R (by dsimp [e]; linarith)).1 z.val hzT).2
    (by simpa [hb] using z.property.2.1) (lt_of_lt_of_le z.property.1 hRR)
  have hcompat := F.horizon_compatibility H T hHT z.val hzH
  have hdbound :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p.val d).2.2.2.2 z
  have hcoeD : (((PParabolic.capacitaryPotential p.val d z).toReal : ℝ) : EReal) =
      PParabolic.capacitaryPotential p.val d z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hdbound.2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le hdbound.1)
  change F.potential T z.val =
    (PParabolic.capacitaryPotential p.val e ⟨z.val, hz⟩).toReal at heq
  calc
    PParabolic.capacitaryPotential p.val d z =
        ((PParabolic.capacitaryPotential p.val d z).toReal : EReal) := hcoeD.symm
    _ ≤ ((PParabolic.capacitaryPotential p.val e ⟨z.val, hz⟩).toReal : EReal) :=
      EReal.coe_le_coe_iff.mpr he
    _ = (F.potential T z.val : EReal) := by exact congrArg (fun x : ℝ => (x : EReal)) heq.symm
    _ = (F.potential H z.val : EReal) := by
      exact congrArg (fun x : ℝ => (x : EReal)) hcompat.symm

private theorem compact_potential_le_some_whole_space {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (d : PParabolic.CapacityDatum n) :
    ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p
        d.compactSet d.height d.isCompact d.height_pos,
      F.sourceStart = d.bottom ∧
        ∀ H (z : PParabolic.Capacity.cylinder d), z.val.2 ≤ H →
          PParabolic.capacitaryPotential p.val d z ≤ (F.potential H z.val : EReal) := by
  have htime : ∃ t₁ : ℝ, d.bottom < t₁ ∧ t₁ ≤ d.top ∧
      ∀ y ∈ d.compactSet, t₁ ≤ y.2 := by
    by_cases hne : d.compactSet.Nonempty
    · obtain ⟨x, hx, hmin⟩ := d.isCompact.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨x.2, (d.subset hx).2.1, (d.subset hx).2.2.le, fun y hy => hmin hy⟩
    · refine ⟨d.top, d.bottom_lt_top, le_rfl, ?_⟩
      intro y hy
      exact (hne ⟨y, hy⟩).elim
  obtain ⟨t₁, ht₁, htop, hK⟩ := htime
  have hKbox : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Icc t₁ d.top := by
    intro y hy
    exact ⟨(d.subset hy).1, hK y hy, (d.subset hy).2.2.le⟩
  obtain ⟨F, hF⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source hn p
      d.radius d.height d.bottom t₁ d.top d.radius_pos d.height_pos ht₁ htop
      d.compactSet d.isCompact hKbox
  refine ⟨F, hF, ?_⟩
  intro H z hzH
  exact compact_potential_le_whole_space_same_start hn p d F hF.symm H z hzH

/-- (manuscript, `thm:upper-main`, `subsec:upper-proof`):
retain the waiting-selected frame and transfer the whole-space cumulative
estimate to every finite general-reference datum. -/
theorem degenerate_reference {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : 2 < p.val) :
    let F := tc_c79_selected_frame hn p hp
    ∃ (A : ℝ) (_hA : 1 < A) (C : ℝ) (_hC : 0 < C),
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p :=
        ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero, F.hL, F.hCstar, F.hLsing⟩;
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ (d : PParabolic.GeneralReference.CapacityDatum n),
        d.height = a/A →
        d.compactSet = (⋃ j ∈ Finset.Icc N m,
          Θᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
            Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))) →
        ∀ hz : (0 : PParabolic.Space n × ℝ) ∈
          PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
          PParabolic.GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min (a/A) (C * ∑ j ∈ Finset.Icc N m,
              PParabolic.intrinsicWienerTerm hn p hp T a ha j) := by
  let F := tc_c79_selected_frame hn p hp
  have hUpper := PParabolic.wholeSpacePotential_le_cumulative hn ⟨p, hp₂⟩
  dsimp only at hUpper
  obtain ⟨A, hA, C, hC, hbound⟩ := hUpper
  refine ⟨A, hA, C, hC, ?_⟩
  intro Θ hΘ hbΘ hzero
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero, F.hL, F.hCstar, F.hLsing⟩
  dsimp only
  intro a R₀ ha hR₀ N m hN hm d hheight hset hz
  have haA : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
  have hframe := F.waitingMatch hp₂
  have hTscale : T.scale =
      PParabolic.Boundary.Necessity.upperMainGrowthScale hn ⟨p, hp₂⟩
        (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn ⟨p, hp₂⟩) := by
    exact hframe.1
  have hTthreshold : T.threshold =
      PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn ⟨p, hp₂⟩
        (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn ⟨p, hp₂⟩) := by
    exact hframe.2
  have hzeroData :
      (0 : PParabolic.Space n) ∈ d.domain.carrier ∧
        (0 : ℝ) ∈ Set.Ioo d.bottom d.top := by
    change (0 : PParabolic.Space n) ∈ d.domain.carrier ∧
      (0 : ℝ) ∈ Set.Ioo d.bottom d.top at hz
    exact hz
  obtain ⟨hK, _hFamilyNonempty, hboundF⟩ :=
    hbound T hTscale hTthreshold a R₀ ha hR₀ N m hN hm
  have hDvec : Bornology.IsBounded
      (d.domain.carrier.image (PParabolic.HilbertVec.ofVecL n)) := by
    exact d.domain.geometry.2.2.1.image (PParabolic.HilbertVec.ofVecL n)
  obtain ⟨B, hB⟩ := hDvec.subset_closedBall (0 : PParabolic.HilbertVec n)
  let R := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hcarrier : d.domain.carrier ⊆ PParabolic.euclideanBall R := by
    intro x hx
    have hv := hB ⟨x, hx, rfl⟩
    have hl : PParabolic.spatialLength x ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right,
        PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hv
    change PParabolic.spatialLength x < R
    dsimp [R]
    linarith [le_max_left B 0]
  let ballOld : PParabolic.CapacityDatum n := {
    radius := R
    bottom := d.bottom
    top := d.top
    height := a/A
    compactSet := ⋃ j ∈ Finset.Icc N m,
      Θᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))
    radius_pos := hR
    bottom_lt_top := d.bottom_lt_top
    height_pos := haA
    isCompact := hK
    subset := by
      intro z hzK
      have hzK' : z ∈ d.compactSet := by simpa only [hset] using hzK
      have hzD := d.subset hzK'
      change z.1 ∈ d.domain.carrier ∧
        z.2 ∈ Set.Ioo d.bottom d.top at hzD
      change z.1 ∈ PParabolic.euclideanBall R ∧
        z.2 ∈ Set.Ioo d.bottom d.top
      exact ⟨hcarrier hzD.1, hzD.2⟩
  }
  let ballRef : PParabolic.GeneralReference.CapacityDatum n :=
    PParabolic.GeneralReference.ofBall ballOld
  have hsameK : d.compactSet = ballRef.compactSet := by
    change d.compactSet = ⋃ j ∈ Finset.Icc N m,
      Θᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))
    exact hset
  have hcontinue :
      PParabolic.GeneralReference.continuation d.domain d.bottom ⊆
        PParabolic.GeneralReference.continuation ballRef.domain ballRef.bottom := by
    intro z hzD
    exact ⟨hcarrier hzD.1, hzD.2⟩
  have hmono := PParabolic.Internal.TierC.continuationPotential_mono_reference
    hn p hp d ballRef hsameK hheight hcontinue
  have hzBall : (0 : PParabolic.Space n × ℝ) ∈
      PParabolic.GeneralReference.cylinder ballRef.toReferenceCylinder := by
    change (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall R ∧
      d.bottom < 0 ∧ 0 < d.top
    have htime : d.bottom < 0 ∧ 0 < d.top := by
      simpa only [Set.mem_Ioo] using hzeroData.2
    refine ⟨?_, htime.1, htime.2⟩
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R
    have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
      simp [PParabolic.spatialLength]
    rw [hlen0]
    exact hR
  let zD : PParabolic.GeneralReference.continuation d.domain d.bottom :=
    ⟨0, by
      change (0 : PParabolic.Space n) ∈ d.domain.carrier ∧
        (0 : ℝ) ∈ Set.Ioi d.bottom
      exact ⟨hzeroData.1, hzeroData.2.1⟩⟩
  let zBall : PParabolic.GeneralReference.continuation ballRef.domain ballRef.bottom :=
    ⟨0, by
      change (0 : PParabolic.Space n) ∈ ballRef.domain.carrier ∧
        (0 : ℝ) ∈ Set.Ioi ballRef.bottom
      exact ⟨hzBall.1, hzBall.2.1⟩⟩
  have hrestrictD :=
    (PParabolic.Internal.TierC.capacitaryPotential_restriction_and_continuation
      hn p hp d).1
  have hrestrictBall :=
    (PParabolic.Internal.TierC.capacitaryPotential_restriction_and_continuation
      hn p hp ballRef).1
  have hzOfBall : (0 : PParabolic.Space n × ℝ) ∈
      PParabolic.GeneralReference.cylinder
        (PParabolic.GeneralReference.ofBall ballOld).toReferenceCylinder := by
    change (0 : PParabolic.Space n × ℝ) ∈
      PParabolic.GeneralReference.cylinder ballRef.toReferenceCylinder
    exact hzBall
  let zOfBall : PParabolic.GeneralReference.cylinder
      (PParabolic.GeneralReference.ofBall ballOld).toReferenceCylinder :=
    ⟨0, hzOfBall⟩
  have heq := PParabolic.Internal.TierC.capacitaryPotential_ofBall hn p hp ballOld zOfBall
  have hzOld : (0 : PParabolic.Space n × ℝ) ∈ PParabolic.Capacity.cylinder ballOld := by
    simpa only [PParabolic.GeneralReference.cylinder, PParabolic.GeneralReference.ofBall,
      PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder] using hzOfBall
  let zOld : PParabolic.Capacity.cylinder ballOld := ⟨0, hzOld⟩
  have hEqPotential :
      (PParabolic.GeneralReference.capacitaryPotential hn p hp ballRef
        ⟨0, hzBall⟩ : EReal) = PParabolic.capacitaryPotential p ballOld zOld := by
    change (PParabolic.GeneralReference.capacitaryPotential hn p hp
      (PParabolic.GeneralReference.ofBall ballOld) zOfBall : EReal) =
      PParabolic.capacitaryPotential p ballOld zOld
    simpa only [zOfBall, zOld] using heq
  obtain ⟨Fwhole, _hstart, hmajorant⟩ :=
    compact_potential_le_some_whole_space hn ⟨p, hp₂⟩ ballOld
  have hupperF := hboundF Fwhole
  have hballBound :
      PParabolic.GeneralReference.capacitaryPotential hn p hp ballRef
        ⟨0, hzBall⟩ ≤ Fwhole.potential 0 (0, 0) := by
    apply EReal.coe_le_coe_iff.mp
    rw [hEqPotential]
    exact hmajorant 0 zOld (by norm_num)
  have hcapD :
      PParabolic.GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
        PParabolic.GeneralReference.capacitaryPotential hn p hp ballRef ⟨0, hzBall⟩ := by
    calc
      PParabolic.GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ =
          PParabolic.GeneralReference.continuationPotential hn p hp d zD := hrestrictD ⟨0, hz⟩
      _ ≤ PParabolic.GeneralReference.continuationPotential hn p hp ballRef zBall := hmono zD
      _ = PParabolic.GeneralReference.capacitaryPotential hn p hp ballRef
          ⟨0, hzBall⟩ := (hrestrictBall ⟨0, hzBall⟩).symm
  have htarget :
      PParabolic.GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
        Fwhole.potential 0 (0, 0) := hcapD.trans hballBound
  simpa only [PParabolic.intrinsicWienerTerm, T, F] using htarget.trans hupperF

end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

end
