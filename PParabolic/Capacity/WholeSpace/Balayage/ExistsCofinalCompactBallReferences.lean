-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.Continuation

public import PParabolic.Capacity.WholeSpace.Balayage.ExistsCofinalCompactBallReferences.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- Centered ball references with one fixed bottom suffice for the exhaustion. -/
theorem exists_cofinal_compact_ball_references {n : ℕ}
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2) :
    ∃ D : ℕ → PParabolic.CapacityDatum n,
      (∀ k, (D k).compactSet = K) ∧ (∀ k, (D k).height = a) ∧
      (∀ k, (D k).bottom = b₀) ∧
      (∀ k, z ∈ cylinder (ofBall (D k)).toReferenceCylinder) ∧
      (∀ i j : ℕ, i ≤ j →
        continuation (ofBall (D i)).domain (D i).bottom ⊆
          continuation (ofBall (D j)).domain (D j).bottom) ∧
      (∀ R : ℝ, 0 < R → ∃ k,
        (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
          continuation (ofBall (D k)).domain (D k).bottom) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierD.exists_cofinal_compact_ball_references (hbz := hbz) (hb₀ := hb₀) (ha := ha) (hK := hK) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
