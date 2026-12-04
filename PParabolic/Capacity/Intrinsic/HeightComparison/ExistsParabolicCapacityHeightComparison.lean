-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonBallParent
public import PParabolic.Capacity.WholeSpace.WholeSpaceHeightComparisonParent
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.Intrinsic.HeightComparison.ExistsParabolicCapacityHeightComparison.Proof

public section
open Set MeasureTheory
noncomputable section

/-- Same-set height comparison on every centred-ball reference. -/
theorem PParabolic.exists_parabolicCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (h : ℝ) (hh : 0 < h), h ≤ d.height →
      let dh : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
      (PParabolic.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*((h/d.height)^(p.val-1)+(h/d.height)^(1/(p.val-1))) *
          (PParabolic.parabolicCapacity hn p (Or.inr hp) d).toReal ∧
      (PParabolic.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*(h/d.height)^(1/(p.val-1)) *
          (PParabolic.parabolicCapacity hn p (Or.inr hp) d).toReal :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_parabolicCapacity_height_comparison (hp := hp) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
