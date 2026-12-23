/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame

import PParabolic.Analysis.Euclidean
import PParabolic.GeneralReference.Continuation
import PParabolic.GeneralReference.ContinuationPotential
import PParabolic.GeneralReference.OfBall
import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SingularBallExposure
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialOfBall.Proof
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof
import PParabolic.GeneralReference.Continuation.ContinuationPotentialMonoReference.Proof

/-! Singular reference-domain receiver estimate for finite cumulative saturation. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped BigOperators

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

/-- (forthcoming revision of arXiv:2610.26466, `thm:upper-main`, `subsec:singular-upper-proof`):
Transfer the fixed-frame finite singular estimate from balls to every general reference. -/
theorem singular_reference {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hp₂ : p.val < 2) :
    let F := tc_c79_selected_frame hn p hp
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : IntrinsicData n p), T.scale = F.L → T.threshold = F.Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      ∀ (d : GeneralReference.CapacityDatum n), d.height = a →
        d.compactSet = (⋃ j ∈ Finset.Icc N m,
          T.thetaᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ GeneralReference.cylinder d.toReferenceCylinder,
          GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) := by
  dsimp only
  let F := tc_c79_selected_frame hn p hp
  obtain ⟨C, hC, hball⟩ :=
    PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative.singular_ball_exposure_selected hn p hp hp₂
  refine ⟨C, hC, ?_⟩
  intro T hTL hTC a R₀ ha hR₀ N m hN hm d hda hset hz
  have hboundedImage : Bornology.IsBounded
      (HilbertVec.ofVecL n '' d.domain.carrier) :=
    (HilbertVec.ofVecL n).lipschitz.isBounded_image d.domain.geometry.2.2.1
  obtain ⟨R, hR, hRcarrierImage⟩ :=
    hboundedImage.subset_ball_lt 0 (0 : HilbertVec n)
  have hcarrierBall : d.domain.carrier ⊆ euclideanBall R := by
    intro x hx
    have hxImage : HilbertVec.ofVec x ∈ Metric.ball (0 : HilbertVec n) R := by
      apply hRcarrierImage
      exact ⟨x, hx, by simp [HilbertVec.ofVecL_apply]⟩
    have hxNorm : ‖HilbertVec.ofVec x‖ < R := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hxImage
    change spatialLength x < R
    rw [Analysis.spatialLength_eq_norm]
    exact hxNorm
  let b : ℝ := d.bottom - 1
  let D : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b
      top := d.top
      height := d.height
      compactSet := d.compactSet
      radius_pos := hR
      bottom_lt_top := by
        dsimp [b]
        linarith [d.bottom_lt_top]
      height_pos := d.height_pos
      isCompact := d.isCompact
      subset := by
        intro z hzK
        have hzQ := d.subset hzK
        change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
        change z.1 ∈ euclideanBall R ∧ z.2 ∈ Ioo b d.top
        exact ⟨hcarrierBall hzQ.1,
          ⟨lt_of_le_of_lt (by dsimp [b]; linarith) hzQ.2.1, hzQ.2.2⟩⟩ }
  have hzParts : (0 : Space n) ∈ d.domain.carrier ∧ (0 : ℝ) ∈ Ioo d.bottom d.top := by
    change (0 : Space n × ℝ) ∈ d.domain.carrier ×ˢ Ioo d.bottom d.top at hz
    exact hz
  have hzD : (0 : Space n × ℝ) ∈ PParabolic.Capacity.cylinder D := by
    change (0 : Space n) ∈ euclideanBall R ∧ (0 : ℝ) ∈ Ioo b d.top
    exact ⟨hcarrierBall hzParts.1,
      ⟨lt_of_le_of_lt (by dsimp [b]; linarith) hzParts.2.1, hzParts.2.2⟩⟩
  have hsetD : D.compactSet = (⋃ j ∈ Finset.Icc N m,
      T.thetaᶜ ∩ (closure (euclideanBall R₀) ×ˢ
        Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) := by
    simpa only [D] using hset
  have hDa : D.height = a := by simpa only [D] using hda
  have hballEstimate := hball T hTL hTC a R₀ ha hR₀ N m hN hm D hDa hsetD hzD
  have hcontDom : GeneralReference.continuation d.domain d.bottom ⊆
      GeneralReference.continuation (GeneralReference.ofBall D).domain
        (GeneralReference.ofBall D).bottom := by
    intro z hz'
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioi d.bottom at hz'
    change z.1 ∈ euclideanBall R ∧ z.2 ∈ Ioi b
    exact ⟨hcarrierBall hz'.1,
      lt_of_le_of_lt (by change d.bottom - 1 ≤ d.bottom; linarith) hz'.2⟩
  have hzContD : (0 : Space n × ℝ) ∈ GeneralReference.continuation d.domain d.bottom := by
    change (0 : Space n) ∈ d.domain.carrier ∧ (0 : ℝ) ∈ Ioi d.bottom
    exact ⟨hzParts.1, hzParts.2.1⟩
  let zD : GeneralReference.continuation d.domain d.bottom := ⟨0, hzContD⟩
  let e : GeneralReference.CapacityDatum n := GeneralReference.ofBall D
  have hmono := continuationPotential_mono_reference hn p hp d e rfl rfl hcontDom zD
  have hzContE : (0 : Space n × ℝ) ∈ GeneralReference.continuation e.domain e.bottom := by
    change (0 : Space n) ∈ euclideanBall R ∧ (0 : ℝ) ∈ Ioi b
    exact ⟨hcarrierBall hzParts.1,
      lt_of_le_of_lt (by dsimp [b]; linarith) hzParts.2.1⟩
  let zE : GeneralReference.continuation e.domain e.bottom := ⟨0, hzContE⟩
  have hmonoE :
      GeneralReference.continuationPotential hn p hp d zD ≤
        GeneralReference.continuationPotential hn p hp e zE := by
    have heq : (⟨(0 : Space n × ℝ), hcontDom zD.property⟩ :
        GeneralReference.continuation e.domain e.bottom) = zE := by
      apply Subtype.ext
      rfl
    simpa only [heq] using hmono
  have hrestrictD := capacitaryPotential_restriction_and_continuation hn p hp d
  have hcapD : GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ =
      GeneralReference.continuationPotential hn p hp d zD := by
    simpa only [zD] using hrestrictD.1 ⟨0, hz⟩
  have hzE : (0 : Space n × ℝ) ∈
      GeneralReference.cylinder e.toReferenceCylinder := by
    change (0 : Space n) ∈ euclideanBall R ∧ (0 : ℝ) ∈ Ioo b d.top
    exact ⟨hcarrierBall hzParts.1,
      ⟨lt_of_le_of_lt (by dsimp [b]; linarith) hzParts.2.1, hzParts.2.2⟩⟩
  let zEcyl : GeneralReference.cylinder e.toReferenceCylinder := ⟨0, hzE⟩
  have hrestrictE := capacitaryPotential_restriction_and_continuation hn p hp e
  have hcapE : GeneralReference.capacitaryPotential hn p hp e zEcyl =
      GeneralReference.continuationPotential hn p hp e zE := by
    have h := hrestrictE.1 zEcyl
    have heq : (⟨zEcyl.val, zEcyl.property.1, zEcyl.property.2.1⟩ :
        GeneralReference.continuation e.domain e.bottom) = zE := by
      apply Subtype.ext
      rfl
    simpa only [heq] using h
  have hrealE : GeneralReference.capacitaryPotential hn p hp e zEcyl =
      (PParabolic.capacitaryPotential p D ⟨0, hzD⟩).toReal := by
    have h := capacitaryPotential_ofBall hn p hp D zEcyl
    have h' := congrArg EReal.toReal h
    simpa only [EReal.toReal_coe] using h'
  calc
    GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ =
        GeneralReference.continuationPotential hn p hp d zD := hcapD
    _ ≤ GeneralReference.continuationPotential hn p hp e zE := hmonoE
    _ = (PParabolic.capacitaryPotential p D ⟨0, hzD⟩).toReal := hcapE.symm.trans hrealE
    _ ≤ min a (C * ∑ j ∈ Finset.Icc N m,
        intrinsicWienerTerm hn p hp T a ha j) := hballEstimate


end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

end
