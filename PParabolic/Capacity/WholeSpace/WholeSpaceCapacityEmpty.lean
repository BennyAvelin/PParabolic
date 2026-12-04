/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener
open scoped ENNReal
namespace Wiener.Necessity

/-- The whole-space capacity of the empty compact set is zero. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_empty {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a) :
    PParabolic.wholeSpaceCapacity hn p ∅ a isCompact_empty ha = 0 := by
  obtain ⟨F, hF⟩ := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p ∅ a isCompact_empty ha).1
  simpa only [measure_empty] using hF

end Wiener.Necessity
end
