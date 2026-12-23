/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.OfBall
public import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageLeBallAdd.BallComparison

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`subsec:whole-space-potentials`, `subsec:singular-upper-proof`): Sufficiently large matching balls
bound the whole-space compact balayage by their capacitary potentials with any prescribed positive
error. -/
theorem wholeSpaceCompactBalayage_le_ball_add {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (b₀ : ℝ)
    (hb₀ : ∀ y ∈ K, b₀ < y.2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ (d : PParabolic.CapacityDatum n), Rδ ≤ d.radius → d.bottom ≤ b₀ →
        d.compactSet = K → d.height = a →
        ∀ z : PParabolic.GeneralReference.cylinder
            (PParabolic.GeneralReference.ofBall d).toReferenceCylinder,
          PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z.val ≤
            ((PParabolic.GeneralReference.capacitaryPotential hn p hp
                (PParabolic.GeneralReference.ofBall d) z + δ : ℝ) : EReal) := by
  exact PParabolic.Internal.TierD.WholeSpaceCompactBalayageLeBallAdd.whole_space_balayage_le_ball_add hn p hp hp₂ K hK a ha b₀ hb₀ δ hδ

end PParabolic.Internal.TierD
