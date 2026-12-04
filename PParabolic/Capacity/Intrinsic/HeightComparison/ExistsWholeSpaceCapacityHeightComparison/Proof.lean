/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonBallParent
public import PParabolic.Capacity.WholeSpace.WholeSpaceHeightComparisonParent
public import PParabolic.Capacity.API.ParabolicCapacity

/-! Proof of the theorem `PParabolic.exists_wholeSpaceCapacity_height_comparison` (manuscript, `lem:height-capacity`).


 -/

public section
open Set MeasureTheory
noncomputable section

namespace PParabolic.Internal.TierA

/-- Same-set height comparison for compact whole-space sources. -/
theorem exists_wholeSpaceCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (a h : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
      (PParabolic.wholeSpaceCapacity hn ⟨p, hp⟩ K h hK hh).toReal ≤
        C*((h/a)^(p.val-1)+(h/a)^(1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p, hp⟩ K a hK ha).toReal ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p, hp⟩ K h hK hh).toReal ≤
        C*(h/a)^(1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p, hp⟩ K a hK ha).toReal := by
  obtain ⟨C, hC, hcomparison⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_height_comparison_parent_source hn p hp
  refine ⟨C, hC, ?_⟩
  intro K hK a h ha hh hle
  have hbounds := hcomparison K hK a h ha hh hle
  exact ⟨hbounds.1, hbounds.2.1⟩

end PParabolic.Internal.TierA
