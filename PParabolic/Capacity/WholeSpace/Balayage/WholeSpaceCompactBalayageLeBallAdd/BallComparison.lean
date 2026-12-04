/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.ContinuationPotential
import PParabolic.Obstacle.Reduction.BallError
import PParabolic.Supersolutions.Majorants

/-! Provider-specific comparison of whole-space balayage with its ball approximation. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD.WholeSpaceCompactBalayageLeBallAdd

/-- The literal whole-space compact balayage is bounded by the capacitary potential of every sufficiently large matching ball plus the prescribed positive error. The radius threshold comes from the raw ball estimate. -/
theorem whole_space_balayage_le_ball_add {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (b₀ : ℝ)
    (hb₀ : ∀ y ∈ K, b₀ < y.2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ (d : PParabolic.CapacityDatum n), Rδ ≤ d.radius → d.bottom ≤ b₀ →
        d.compactSet = K → d.height = a →
        ∀ z : PParabolic.GeneralReference.cylinder
            (PParabolic.GeneralReference.ofBall d).toReferenceCylinder,
          PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂
              K hK a ha z.val ≤
            ((PParabolic.GeneralReference.capacitaryPotential hn p hp
                (PParabolic.GeneralReference.ofBall d) z + δ : ℝ) : EReal) := by
  classical
  obtain ⟨Rδ, hRδ, hRawBall⟩ :=
    PParabolic.Supersolutions.Comparison.raw_reduction_le_finite_reference_add_error hn p hp hp₂ K hK a ha b₀ hb₀ δ hδ
  refine ⟨Rδ, hRδ, ?_⟩
  intro d hR hbottom hcompact hheight z
  let d' : PParabolic.GeneralReference.CapacityDatum n :=
    PParabolic.GeneralReference.ofBall d
  let G : Set (PParabolic.Space n × ℝ) :=
    PParabolic.euclideanBall d.radius ×ˢ Set.Ioi d.bottom
  let rawWhole : (PParabolic.Space n × ℝ) → EReal :=
    PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
      (K.indicator fun _ => a)
  let rawBall : (PParabolic.Space n × ℝ) → EReal :=
    PParabolic.Supersolutions.Comparison.pointwiseReduction p G
      (K.indicator fun _ => a)
  have hGopen : IsOpen G :=
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hG_eq : G = PParabolic.GeneralReference.continuation d'.domain d'.bottom := by
    rfl
  have hzG : z.val ∈ G := by
    have hz' : z.val ∈ PParabolic.GeneralReference.continuation d'.domain d'.bottom :=
      ⟨z.property.1, z.property.2.1⟩
    simpa only [← hG_eq] using hz'
  have hKG : K ⊆ G := by
    rw [← hcompact]
    intro y hy
    have hyc : y ∈ PParabolic.GeneralReference.cylinder d'.toReferenceCylinder :=
      d.subset hy
    have hyc' : y ∈ PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall d.radius) d.bottom d.top := by
      simpa [d', PParabolic.GeneralReference.ofBall,
        PParabolic.GeneralReference.cylinder] using hyc
    exact ⟨hyc'.1, hyc'.2.1⟩
  have hObstacle : K.indicator (fun _ : PParabolic.Space n × ℝ => a) =
      fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y := by
    funext y
    by_cases hy : y ∈ K <;> simp [hy]
  have hRawBounds := PParabolic.Supersolutions.Comparison.pointwiseReduction_indicator_bounds p G hGopen K hK hKG a ha
  have hRawAt (y : G) :
      (0 : EReal) ≤ rawBall y.val ∧ rawBall y.val ≤ (a : EReal) := by
    simpa only [rawBall, hObstacle] using hRawBounds.2 y.val y.property
  have hRawBallCoe (y : G) :
      ((rawBall y.val).toReal : EReal) = rawBall y.val :=
    EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) (hRawAt y).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hRawAt y).1))
  have hRawPoint (y : G) : rawWhole y.val ≤ rawBall y.val + (δ : EReal) := by
    have h := hRawBall d.radius d.bottom hR hbottom hKG y
    change rawWhole y.val ≤ ((rawBall y.val).toReal + δ : ℝ) at h
    calc
      rawWhole y.val ≤ ((rawBall y.val).toReal + δ : ℝ) := h
      _ = rawBall y.val + (δ : EReal) := by
        rw [EReal.coe_add, hRawBallCoe y]
  have hsmall := PParabolic.Analysis.Internal.Comparison.lowerRegularization_eq_of_open_subset hGopen
    (Set.subset_univ G) rawWhole hzG
  have hreg :
      PParabolic.Analysis.Comparison.lowerRegularization Set.univ rawWhole z.val ≤
        PParabolic.Analysis.Comparison.lowerRegularization G rawBall z.val + (δ : EReal) := by
    rw [hsmall]
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    refine iSup_le fun r => ?_
    have hball :
        PParabolic.Analysis.Internal.Comparison.ballInfimum rawWhole z.val r.val ≤
          PParabolic.Analysis.Internal.Comparison.ballInfimum rawBall z.val r.val +
            (δ : EReal) := by
      apply (EReal.sub_le_iff_le_add
        (Or.inl (EReal.coe_ne_bot δ)) (Or.inl (EReal.coe_ne_top δ))).1
      apply le_iInf
      intro y
      have hyG : y.val ∈ G := r.property.2 y.property
      let yG : G := ⟨y.val, hyG⟩
      have hpoint : rawWhole y.val ≤ rawBall y.val + (δ : EReal) := hRawPoint yG
      have hle :
          PParabolic.Analysis.Internal.Comparison.ballInfimum rawWhole z.val r.val ≤
            rawBall y.val + (δ : EReal) :=
        (iInf_le (fun w : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z.val r.val =>
          rawWhole w.val) y).trans hpoint
      exact (EReal.sub_le_iff_le_add
        (Or.inl (EReal.coe_ne_bot δ)) (Or.inl (EReal.coe_ne_top δ))).2 hle
    calc
      PParabolic.Analysis.Internal.Comparison.ballInfimum rawWhole z.val r.val ≤
          PParabolic.Analysis.Internal.Comparison.ballInfimum rawBall z.val r.val +
            (δ : EReal) := hball
      _ ≤ PParabolic.Analysis.Comparison.lowerRegularization G rawBall z.val +
            (δ : EReal) :=
        by
          have hs : PParabolic.Analysis.Internal.Comparison.ballInfimum
              rawBall z.val r.val ≤
                (⨆ ρ : {s : ℝ // 0 < s ∧
                    PParabolic.Analysis.Internal.Comparison.spaceTimeBall z.val s ⊆ G},
                  PParabolic.Analysis.Internal.Comparison.ballInfimum rawBall z.val ρ) :=
            le_iSup_of_le r le_rfl
          calc
            _ = (δ : EReal) +
                PParabolic.Analysis.Internal.Comparison.ballInfimum rawBall z.val r.val :=
              add_comm _ _
            _ ≤ (δ : EReal) +
                (⨆ ρ : {s : ℝ // 0 < s ∧
                    PParabolic.Analysis.Internal.Comparison.spaceTimeBall z.val s ⊆ G},
                  PParabolic.Analysis.Internal.Comparison.ballInfimum rawBall z.val ρ) :=
              add_le_add_right hs (δ : EReal)
            _ = PParabolic.Analysis.Comparison.lowerRegularization G rawBall z.val +
                  (δ : EReal) := by
              change (δ : EReal) +
                (⨆ ρ : {s : ℝ // 0 < s ∧
                    PParabolic.Analysis.Internal.Comparison.spaceTimeBall z.val s ⊆ G},
                  PParabolic.Analysis.Internal.Comparison.ballInfimum rawBall z.val ρ) =
                (⨆ ρ : {s : ℝ // 0 < s ∧
                    PParabolic.Analysis.Internal.Comparison.spaceTimeBall z.val s ⊆ G},
                  PParabolic.Analysis.Internal.Comparison.ballInfimum rawBall z.val ρ) +
                    (δ : EReal)
              exact add_comm _ _
  let zG : PParabolic.GeneralReference.continuation d'.domain d'.bottom :=
    ⟨z.val, z.property.1, z.property.2.1⟩
  have hchar :=
    (PParabolic.GeneralReference.continuationPotential_characterization
      hn p hp d' (PParabolic.GeneralReference.continuationPotential hn p hp d')).mpr rfl
  have hcharAt :
      (PParabolic.GeneralReference.continuationPotential hn p hp d' zG : EReal) =
        PParabolic.Analysis.Comparison.lowerRegularization G rawBall z.val := by
    simpa [PParabolic.GeneralReference.balayage,
      PParabolic.GeneralReference.compactObstacle, PParabolic.GeneralReference.continuation,
      PParabolic.GeneralReference.ofBall, rawBall, d', G, zG, hcompact, hheight] using hchar zG
  have hfinite :=
    (PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation
      hn p hp d').1 z
  have hregPotential :
      PParabolic.Analysis.Comparison.lowerRegularization G rawBall z.val =
        (PParabolic.GeneralReference.capacitaryPotential hn p hp d' z : EReal) := by
    calc
      _ = (PParabolic.GeneralReference.continuationPotential hn p hp d' zG : EReal) :=
        hcharAt.symm
      _ = (PParabolic.GeneralReference.capacitaryPotential hn p hp d' z : EReal) :=
        by simpa [zG] using congrArg (fun x : ℝ => (x : EReal)) hfinite.symm
  change PParabolic.Analysis.Comparison.lowerRegularization Set.univ rawWhole z.val ≤
    ((PParabolic.GeneralReference.capacitaryPotential hn p hp d' z + δ : ℝ) : EReal)
  calc
    PParabolic.Analysis.Comparison.lowerRegularization Set.univ rawWhole z.val ≤
        PParabolic.Analysis.Comparison.lowerRegularization G rawBall z.val + (δ : EReal) := hreg
    _ = ((PParabolic.GeneralReference.capacitaryPotential hn p hp d' z : ℝ) : EReal) +
          (δ : EReal) := by rw [hregPotential]
    _ = ((PParabolic.GeneralReference.capacitaryPotential hn p hp d' z + δ : ℝ) : EReal) :=
      (EReal.coe_add _ _).symm


end PParabolic.Internal.TierD.WholeSpaceCompactBalayageLeBallAdd
