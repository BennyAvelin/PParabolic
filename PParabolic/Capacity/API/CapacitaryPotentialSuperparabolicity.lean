/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.CompactReductionWeak

/-! Capacity and superparabolicity statements with named exponent guards. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- The capacitary potential is superparabolic and admits its canonical weak representative. -/
theorem PParabolic.capacitaryPotential_isSuperparabolic :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n),
    PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d)
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)) ∧
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.Capacity.continuation d, (u z.val : EReal) = PParabolic.Capacity.reducedContinuation p d z) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) u ∧
      (∀ z : PParabolic.Capacity.continuation d,
        PParabolic.essLiminf (PParabolic.Capacity.continuation d) u z =
          PParabolic.Capacity.reducedContinuation p d z) :=
  @PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak

