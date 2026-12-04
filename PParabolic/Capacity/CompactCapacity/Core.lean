/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicCapacity

public section
noncomputable section
open Set MeasureTheory Wiener
open scoped ENNReal
namespace Wiener.Capacity

/-- Finite-reference capacity at the height stored in compact data. It is the
mass on the compact set of the canonical finite-cylinder Riesz measure for
the continuation compact potential. -/
@[expose] noncomputable def _root_.PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) : ℝ≥0∞ :=
  (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
    (Subtype.val ⁻¹' d.compactSet)

end Wiener.Capacity
