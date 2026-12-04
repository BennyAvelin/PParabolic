/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Perron.Capacity.SuperparabolicPointwiseCanonical

/-! Capacity and superparabolicity statements with named exponent guards. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- A locally bounded superparabolic function equals both essential lower limits. -/
theorem PParabolic.IsSuperparabolic.eq_essLiminf :
    ∀ {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ U, |u y| ≤ M),
    ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ U),
      (u z : EReal) = PParabolic.pastEssLiminf U u ⟨z,hz⟩ ∧
      (u z : EReal) = PParabolic.essLiminf U u ⟨z,hz⟩ :=
  @PParabolic.Perron.Internal.Legacy.Capacity.bounded_superparabolic_pointwise_canonical_source

/-- A superparabolic function vanishing almost everywhere on the box vanishes pointwise through its terminal time. -/
theorem PParabolic.IsSuperparabolic.eq_zero_of_ae :
    ∀ {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (lo hi : PParabolic.Space n) (a T b : ℝ) (_haT : a < T) (hTb : T < b)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b, v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a T)), v z = 0),
    ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a T, v z = 0 :=
  @PParabolic.Perron.Internal.Legacy.Capacity.superparabolic_null_rigidity_source

