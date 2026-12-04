/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Capacity.CompactCapacity.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Wiener.Necessity
end Wiener.Necessity

@[expose] public section

open Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic

/-- Capacity above the stated threshold gives the degenerate and singular reception bounds. -/
def CapacitaryReception {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (L Cstar c₀ η : ℝ) (hL : 4 < L) : Prop :=
  ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
    let s := q ^ (2-p.val) * R ^ p.val
    ∀ (K : Set (Space n × ℝ)) (hK : IsCompact K),
      K ⊆ closure (euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
    ∀ (a : ℝ) (ha : 0 < a),
    ∃ hKQ : K ⊆ spaceTimeCylinder (euclideanBall (8*L*R)) (-5*s) s,
    let cd : CapacityDatum n :=
      { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
        radius_pos := by
          have _hLpos : 0 < L := by linarith
          positivity
        bottom_lt_top := by
          have hspos : 0 < s := by dsimp [s]; positivity
          linarith
        height_pos := ha, isCompact := hK, subset := hKQ }
    Cstar * (q*R^n) < (Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
    (2 < p.val → ∀ x ∈ euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
      ∃ hz : (x,t) ∈ Capacity.cylinder cd,
        (q : EReal) ≤ capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
    (p.val < 2 → ∀ x ∈ euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
      ∃ hz : (x,t) ∈ Capacity.cylinder cd,
        (c₀*q : EReal) ≤ capacitaryPotential p cd ⟨(x,t),hz⟩)

end PParabolic
