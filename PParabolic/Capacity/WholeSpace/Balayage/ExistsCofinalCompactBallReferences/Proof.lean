/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.Continuation
public import PParabolic.Capacity.WholeSpace.Balayage.ExistsCofinalCompactBallReferences.BallReferences

/-! Proof of `PParabolic.GeneralReference.exists_cofinal_compact_ball_references` (forthcoming
revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`, `sec:discussion`,
`subsec:singular-source`, `subsec:whole-space-potentials`, `subsec:singular-upper-proof`). -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`sec:discussion`, `subsec:singular-source`, `subsec:whole-space-potentials`,
`subsec:singular-upper-proof`): provide one fixed-bottom nested ball family cofinal in every spatial
ball. -/
theorem exists_cofinal_compact_ball_references {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : PParabolic.Space n × ℝ) (b₀ : ℝ)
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
  exact PParabolic.Internal.TierD.ExistsCofinalCompactBallReferences.exists_cofinal_compact_ball_references K hK a ha z b₀ hb₀ hbz

end PParabolic.Internal.TierD
