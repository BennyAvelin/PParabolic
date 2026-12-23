/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.OfBall

import PParabolic.GeneralReference.Geometry.LargeBallReference


/-! Proof-specific assembly of the cofinal finite reference balls. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Internal.TierD.ExistsCofinalCompactBallReferences

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`sec:discussion`, `subsec:singular-source`, `subsec:whole-space-potentials`,
`subsec:singular-upper-proof`): assemble the fixed-bottom comparison balls into one nested cofinal
family. -/
theorem exists_cofinal_compact_ball_references {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (a : ℝ) (ha : 0 < a) (z : PParabolic.Space n × ℝ) (b₀ : ℝ)
    (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2) :
    ∃ D : ℕ → PParabolic.CapacityDatum n,
      (∀ k, (D k).compactSet = K) ∧ (∀ k, (D k).height = a) ∧
      (∀ k, (D k).bottom = b₀) ∧
      (∀ k, z ∈ PParabolic.GeneralReference.cylinder
        (PParabolic.GeneralReference.ofBall (D k)).toReferenceCylinder) ∧
      (∀ i j : ℕ, i ≤ j →
        PParabolic.GeneralReference.continuation
            (PParabolic.GeneralReference.ofBall (D i)).domain (D i).bottom ⊆
          PParabolic.GeneralReference.continuation
            (PParabolic.GeneralReference.ofBall (D j)).domain (D j).bottom) ∧
      (∀ R : ℝ, 0 < R → ∃ k,
        (PParabolic.euclideanBall R ×ˢ Ioi b₀ : Set (PParabolic.Space n × ℝ)) ⊆
          PParabolic.GeneralReference.continuation
            (PParabolic.GeneralReference.ofBall (D k)).domain (D k).bottom) := by
  obtain ⟨r₀, tStar, hr₀, hbTop, hball⟩ :=
    PParabolic.GeneralReference.exists_capacityDatum_ball_of_large_radius
      K hK a ha z b₀ hb₀ hbz
  let radius : ℕ → ℝ := fun k => r₀ + 1 + (k : ℝ)
  have hradius : ∀ k, r₀ < radius k := by
    intro k
    dsimp [radius]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  let D : ℕ → PParabolic.CapacityDatum n := fun k =>
    Classical.choose (hball (radius k) (hradius k))
  have hspec (k : ℕ) :
      (D k).radius = radius k ∧ (D k).bottom = b₀ ∧
        (D k).top = tStar ∧ (D k).height = a ∧ (D k).compactSet = K ∧
        z ∈ PParabolic.GeneralReference.cylinder
          (PParabolic.GeneralReference.ofBall (D k)).toReferenceCylinder ∧
        PParabolic.GeneralReference.continuation
            (PParabolic.GeneralReference.ofBall (D k)).domain (D k).bottom =
          PParabolic.euclideanBall (radius k) ×ˢ Ioi b₀ := by
    dsimp [D]
    exact Classical.choose_spec (hball (radius k) (hradius k))
  have hcont (k : ℕ) :
      PParabolic.GeneralReference.continuation
          (PParabolic.GeneralReference.ofBall (D k)).domain (D k).bottom =
        PParabolic.euclideanBall (radius k) ×ˢ Ioi b₀ :=
    (hspec k).2.2.2.2.2.2
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (hspec k).2.2.2.2.1
  · intro k
    exact (hspec k).2.2.2.1
  · intro k
    exact (hspec k).2.1
  · intro k
    exact (hspec k).2.2.2.2.2.1
  · intro i j hij
    rw [hcont i, hcont j]
    have hradij : radius i ≤ radius j := by
      dsimp [radius]
      exact add_le_add_right (Nat.cast_le.mpr hij) (r₀ + 1)
    intro y hy
    change y.1 ∈ PParabolic.euclideanBall (radius i) ∧ y.2 ∈ Ioi b₀ at hy
    rcases hy with ⟨hyx, hyt⟩
    change PParabolic.spatialLength y.1 < radius i at hyx
    change y.1 ∈ PParabolic.euclideanBall (radius j) ∧ y.2 ∈ Ioi b₀
    exact ⟨by change PParabolic.spatialLength y.1 < radius j; exact lt_of_lt_of_le hyx hradij,
      hyt⟩
  · intro R _hR
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hRle : R ≤ radius k := by
      dsimp [radius]
      linarith [hr₀, hk]
    refine ⟨k, ?_⟩
    rw [hcont k]
    intro y hy
    change y.1 ∈ PParabolic.euclideanBall R ∧ y.2 ∈ Ioi b₀ at hy
    rcases hy with ⟨hyx, hyt⟩
    change PParabolic.spatialLength y.1 < R at hyx
    change y.1 ∈ PParabolic.euclideanBall (radius k) ∧ y.2 ∈ Ioi b₀
    exact ⟨by change PParabolic.spatialLength y.1 < radius k; exact lt_of_lt_of_le hyx hRle,
      hyt⟩

end PParabolic.Internal.TierD.ExistsCofinalCompactBallReferences
