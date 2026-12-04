-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.MaxObstacle
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder

public import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open scoped BigOperators
namespace PParabolic.GeneralReference

/-- Compact and continuous obstacle removal on general finite spatial references.
The slice estimates hold for almost every time in the entire continuation. -/
theorem exists_potential_union_sub_le
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    -- C8 compact obstacles, continued beyond the displayed finite top.
    (∀ (d : CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      let dF : CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : CapacityDatum n :=
        {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF,
                subset := union_subset d.subset hFQ}
      let P := continuationPotential hn p (Or.inr hp) d
      let V := continuationPotential hn p (Or.inr hp) dU
      (∀ z : continuation d.domain d.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ d.height) ∧
      (∀ z : continuation d.domain d.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min d.height
          (C*(parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi d.bottom → ℝ)),
        let w := fun x : d.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : d.domain.carrier → Space n))) ≤
          (parabolicCapacity hn p (Or.inr hp) dF).toReal)) ∧
    -- C8 continuous obstacles. The retained support need not lie below Q.top or tstar.
    (∀ (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
      (ψ φ : ObstacleDatum Q.domain Q.bottom),
      Continuous ψ.function → Continuous φ.function →
      (∀ z, ψ.function z ≤ h) → (∀ z, φ.function z ≤ h) →
      ∀ (F : Set (Space n × ℝ)) (hF : IsCompact F)
        (hFQ : F ⊆ cylinder Q), tsupport φ.function ⊆ F →
      ∀ tstar : ℝ, (∀ z ∈ tsupport φ.function, z.2 ≤ tstar) →
      let dF : CapacityDatum n :=
        { toReferenceCylinder := Q, height := h, height_pos := hh,
          compactSet := F, isCompact := hF, subset := hFQ }
      let P := obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ
      let V := obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom (maxObstacle ψ φ)
      (∀ z : continuation Q.domain Q.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ h) ∧
      (∀ z : continuation Q.domain Q.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min h
          (C*(parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi Q.bottom → ℝ)),
        let w := fun x : Q.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : Q.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : Q.domain.carrier → Space n))) ≤
          (parabolicCapacity hn p (Or.inr hp) dF).toReal)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.exists_potential_union_sub_le (hp := hp) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
