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
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.Geometry.IsReferenceDomainEuclideanBall
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.Reduction
public import PParabolic.GeneralReference.ReferenceCylinder

public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

open scoped BigOperators
namespace PParabolic.GeneralReference

/-- Reception, saturation, and finite-reference cumulative bounds use one choice
of test constants. All constants precede the domain and obstacle data. -/
theorem exists_reception_saturation_finite_cumulative
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧ 0 < C ∧
      -- The shared constants produce reception; it is not an input premise.
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ spaceTimeCylinder (euclideanBall (8*L*R)) (-5*s) s,
        let d : CapacityDatum n :=
          { domain := ⟨euclideanBall (8*L*R),
              isReferenceDomain_euclideanBall (8*L*R) (by positivity)⟩
            bottom := -5*s, top := s,
            bottom_lt_top := by
              have hs : 0 < s := by dsimp [s]; positivity
              linarith
            height := a, height_pos := ha, compactSet := K,
            isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (parabolicCapacity hn p hp d).toReal →
        (2 < p.val → ∀ x ∈ euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
            q ≤ capacitaryPotential hn p hp d ⟨(x,t), hz⟩) ∧
        (p.val < 2 → ∀ x ∈ euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
            c₀*q ≤ capacitaryPotential hn p hp d ⟨(x,t), hz⟩)) ∧
      -- C7: every reference cylinder containing zero, both Wiener ranges.
      (∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a : ℝ) (ha : 0 < a) (H : ℝ) (hH : a < H),
        ∀ (Q : ReferenceCylinder n), (0 : Space n × ℝ) ∈ cylinder Q →
        ¬ Summable (intrinsicWienerTerm hn p hp T a ha) →
        ∀ J₀ : ℕ, ∃ (I : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
          I.Nonempty ∧
          (∀ j ∈ I, J₀ ≤ j ∧
            q j ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j) ∧
          let K := ⋃ j ∈ I, intrinsicTestSet T j (q j) (hq j)
          ∃ (hK : IsCompact K) (hKQ : K ⊆ cylinder Q),
            K ⊆ Θᶜ ∧ K ⊆ {z : Space n × ℝ | z.2 < 0} ∧
            let d : CapacityDatum n :=
              { toReferenceCylinder := Q, height := H, compactSet := K,
                height_pos := lt_trans ha hH, isCompact := hK, subset := hKQ }
            ∃ O : Set (Space n × ℝ),
              IsOpen O ∧ (0 : Space n × ℝ) ∈ O ∧ O ⊆ cylinder Q ∧ Disjoint O K ∧
              (∀ z : cylinder Q, z.val ∈ O → H-a ≤ capacitaryPotential hn p hp d z) ∧
              ContinuousOn (capacitaryPotential hn p hp d) (Subtype.val ⁻¹' O)) ∧
      -- C9 singular clause: finite references only, no height reduction.
      (p.val < 2 →
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        ∀ (d : CapacityDatum n), d.height = a →
          d.compactSet = (⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
          capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j)) ∧
      -- Finite-reference consequence of C9's degenerate bound.
      (2 < p.val → ∃ A : ℝ, 1 < A ∧
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        ∀ (d : CapacityDatum n), d.height = a/A →
          d.compactSet = (⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
          capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min (a/A) (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.exists_reception_saturation_finite_cumulative ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
