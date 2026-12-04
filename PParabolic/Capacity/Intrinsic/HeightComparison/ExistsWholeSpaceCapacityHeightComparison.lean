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
public import PParabolic.Capacity.Intrinsic.HeightComparison.ExistsWholeSpaceCapacityHeightComparison.Proof

public section
open Set MeasureTheory
noncomputable section

/-- Same-set height comparison for compact whole-space sources. -/
theorem PParabolic.exists_wholeSpaceCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (a h : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K h hK hh).toReal ≤
        C*((h/a)^(p.val-1)+(h/a)^(1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K h hK hh).toReal ≤
        C*(h/a)^(1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_wholeSpaceCapacity_height_comparison ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
