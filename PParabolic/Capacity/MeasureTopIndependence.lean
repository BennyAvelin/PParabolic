/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CapacityMeasureLocality
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal
namespace Wiener.Capacity

/-- The mapped Riesz measure is unchanged when only the artificial top of
the compact reference cylinder changes. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_riesz_measure_independent_of_top {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (c : ℝ) (hbc : d.bottom < c)
    (hK : d.compactSet ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) d.bottom c) :
    let d' : PParabolic.CapacityDatum n := { d with top := c, bottom_lt_top := hbc, subset := hK }
    Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d) =
      Measure.map (Subtype.val : PParabolic.Capacity.cylinder d' → PParabolic.Space n × ℝ)
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d') := by
  let O := PParabolic.Capacity.continuation d
  have hO : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  apply PParabolic.Capacity.Internal.Capacity.compact_capacity_measure_locality hn p hp d
    { d with top := c, bottom_lt_top := hbc, subset := hK } rfl O hO Subset.rfl Subset.rfl
  · intro z hz
    have h := d.subset hz
    exact ⟨h.1,h.2.1⟩
  · filter_upwards [] with z
    rfl

end Wiener.Capacity
